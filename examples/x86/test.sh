#!/bin/sh
# hello.ki in qemu (KVM, OVMF), started over the network: no disk at all
cd "$(dirname "$0")" && mkdir -p ../../target/x86/net && KIC=${KIC:-../../target/kic/kic1} sh build.sh hello.ki ../../target/x86/net/ki.efi || exit 1
cd ../../target/x86
timeout 60 qemu-system-x86_64 -M q35 -enable-kvm -cpu host -m 4G -smp 4 -bios /usr/share/edk2/x64/OVMF.4m.fd \
  -netdev user,id=n0,tftp=net,bootfile=ki.efi -device virtio-net-pci,netdev=n0,bootindex=0 -display none -serial stdio -no-reboot > net.log 2>&1
tr -d '\033\r' < net.log | grep -a 'NBP\|^ki:\|^Ki\|PXE' 
grep -aq 'sum of 1000000 squares is 333332833333500000' net.log && echo "ok   x86-64 with no operating system, started over the network" || { echo "FAIL x86-64 over the network"; exit 1; }
# user.ki: user mode, the timer and 1, 4 processors: the exit code is how many there are
KIC=${KIC:-../kic/kic1} sh ../../examples/x86/build.sh ../../examples/x86/user.ki net/ki.efi || exit 1
for n in 1 4; do
  timeout 60 qemu-system-x86_64 -M q35 -enable-kvm -cpu host -m 4G -smp $n -bios /usr/share/edk2/x64/OVMF.4m.fd \
    -netdev user,id=n0,tftp=net,bootfile=ki.efi -device virtio-net-pci,netdev=n0,bootindex=0 -display none -serial stdio -no-reboot > net.log 2>&1
  grep -aq "ended with 000000000000000$n" net.log && echo "ok   x86-64 user mode, $n processors" || { echo "FAIL x86-64 user mode, $n processors"; exit 1; }
done
# lock.ki: what is locked is not written, wherever it is written from; the five at the same time
one() { mkdir -p lock$1; sed "s/WHICH/$1/" ../../examples/x86/lock.ki > lock$1/lock.ki
  KIC=${KIC:-../kic/kic1} sh ../../examples/x86/build.sh lock$1/lock.ki lock$1/ki.efi || return 1
  timeout 60 qemu-system-x86_64 -M q35 -enable-kvm -cpu host -m 4G -smp 2 -bios /usr/share/edk2/x64/OVMF.4m.fd -kernel lock$1/ki.efi -net none -display none -serial stdio -no-reboot > lock$1/log 2>&1
  tr -d '\r' < lock$1/log | grep -a '^locked$' > /dev/null && tr -d '\r' < lock$1/log | grep -aq 'ki: fault (vector, error, rip, cr2) *0*e *0*3 ' && ! grep -aq written lock$1/log; }
pids=; for i in 0 1 2 3 4; do one $i & pids="$pids $!"; done
bad=0; for p in $pids; do wait $p || bad=$((bad + 1)); done
[ $bad = 0 ] && echo "ok   x86-64 locked memory, 5 ways to write it" || { echo "FAIL x86-64 locked memory: $bad of 5"; exit 1; }
