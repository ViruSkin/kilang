#!/bin/sh
# Programs with no operating system, made by kic for the machine virt of qemu (arm64-virt, riscv64-virt): the two
# UART drivers in Ki, the timer (clock), the interrupts of the UART (echo), user mode, memory locked and several harts (riscv64), then the kic tests that need no arguments and no files, each must end qemu with its expected
# code. Needs qemu-system-aarch64 and qemu-system-riscv64; run sh examples/build-kic.sh first.
#   sh examples/virt/test.sh [quick]     quick: the drivers and a few tests only
cd "$(dirname "$0")/../.."
out=target/virt && rm -rf "$out" && mkdir -p "$out"
bad=0; n=0
run() { # run TARGET FILE: the output on the UART into $out/uart, the exit code of qemu
  if [ "$1" = riscv64 ]; then
    timeout 300 qemu-system-riscv64 -M virt -bios none -m 2G -nographic -kernel "$2" </dev/null >"$out/uart" 2>&1
  else
    timeout 300 qemu-system-aarch64 -M virt -cpu cortex-a72 -m 2G -nographic -semihosting -kernel "$2" </dev/null >"$out/uart" 2>&1
  fi
}
for t in riscv64 arm64; do
  n=$((n + 1))
  target/kic/kic1 $t-virt examples/virt/hello-$t.ki "$out/hello-$t" >/dev/null && run $t "$out/hello-$t"; code=$?
  if [ $code != 0 ] || ! grep -q "hello from a Ki driver, no OS" "$out/uart"; then echo "FAIL $t-virt: hello ($code)"; cat "$out/uart"; bad=$((bad + 1)); fi
  n=$((n + 1))
  target/kic/kic1 $t-virt examples/virt/clock.ki "$out/clock-$t" >/dev/null && run $t "$out/clock-$t"; code=$?
  if [ $code != 0 ] || ! grep -q "tick 5 at 1000 ms" "$out/uart"; then echo "FAIL $t-virt: clock ($code)"; cat "$out/uart"; bad=$((bad + 1)); fi
  n=$((n + 1))
  # the bytes come in after a second, when the program sleeps waiting for an interrupt of the UART
  if target/kic/kic1 $t-virt examples/virt/echo-$t.ki "$out/echo-$t" >/dev/null; then
    if [ $t = riscv64 ]; then
      (sleep 1; printf 'hello q') | timeout 60 qemu-system-riscv64 -M virt -bios none -m 2G -nographic -kernel "$out/echo-$t" >"$out/uart" 2>&1
    else
      (sleep 1; printf 'hello q') | timeout 60 qemu-system-aarch64 -M virt -cpu cortex-a72 -m 2G -nographic -semihosting -kernel "$out/echo-$t" >"$out/uart" 2>&1
    fi; code=$?
  else code=fail; fi
  if [ $code != 7 ] || ! grep -q "hello q" "$out/uart"; then echo "FAIL $t-virt: echo ($code)"; cat "$out/uart"; bad=$((bad + 1)); fi
  if [ $t = riscv64 ]; then
    # user mode: a user program run with hw-user, with no translation and through a page table (Sv39)
    n=$((n + 1))
    target/kic/kic1 $t-virt examples/virt/user-$t.ki "$out/user-$t" >/dev/null && run $t "$out/user-$t"; code=$?
    if [ $code != 42 ]; then echo "FAIL $t-virt: user ($code)"; cat "$out/uart"; bad=$((bad + 1)); fi
    # memory locked with hw-pmp: a locked entry holds for machine mode too and cannot be unlocked; a store into it faults (99)
    n=$((n + 1))
    target/kic/kic1 $t-virt examples/virt/pmp-$t.ki "$out/pmp-$t" >/dev/null && run $t "$out/pmp-$t"; code=$?
    if [ $code != 99 ] || ! grep -q "locked, still locked" "$out/uart"; then echo "FAIL $t-virt: pmp ($code)"; cat "$out/uart"; bad=$((bad + 1)); fi
    # harts: the others run user programs given by hw-start (qemu -smp 4), three at once about as fast as one
    n=$((n + 1))
    if target/kic/kic1 $t-virt examples/virt/harts-$t.ki "$out/harts-$t" >/dev/null; then
      timeout 300 qemu-system-riscv64 -M virt -bios none -m 2G -smp 4 -nographic -kernel "$out/harts-$t" </dev/null >"$out/uart" 2>&1; code=$?
    else code=fail; fi
    if [ $code != 42 ] || ! grep -q "three on harts 1-3 at once" "$out/uart"; then echo "FAIL $t-virt: harts ($code)"; cat "$out/uart"; bad=$((bad + 1)); fi
  fi
  while read want name; do
    # these read the command line or files, which a machine with no operating system has not
    # device-run uses an address in the memory of a program on Linux; flt-prims reads the clock of Linux (os-clock); map-file maps a file of Linux; par, par-deep, par-tree and split and split-big (with par) make threads with clone; spawn starts programs, dents reads a directory and os-bounds does both
    case $name in arg|fs-*|lib-vec|device-run|flt-prims|map-file|par|par-deep|par-tree|split|split-big|spawn|dents|os-bounds) continue;; esac
    if [ "$1" = quick ]; then case $name in gen|ovf-i8|oob-str|lib-map-grow|grow-copy|device-run|closure*|float*) ;; *) continue;; esac; fi
    n=$((n + 1))
    if ! target/kic/kic1 $t-virt examples/kic-tests/$name.ki "$out/p" >/dev/null 2>&1; then echo "FAIL $t-virt: $name does not build"; bad=$((bad + 1)); continue; fi
    run $t "$out/p"; got=$?
    if [ "$got" != "$want" ]; then echo "FAIL $t-virt: $name: $got, want $want"; bad=$((bad + 1)); fi
  done < examples/kic-tests/expected.txt
done
# the processor's timer is not there for a program on Linux
n=$((n + 1))
if target/kic/kic1 arm64 examples/virt/clock.ki "$out/p" 2>&1 | grep -q "for a program with no operating system"; then :; else echo "FAIL: clock is built for Linux"; bad=$((bad + 1)); fi
echo "virt: $((n - bad)) of $n as expected"
[ "$bad" = 0 ]
