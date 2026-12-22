#!/bin/sh
# Build the compiler written in Ki into a standalone program, test it for both targets, then
# check the self-compilation of the same compiler written in its own small language.
#   sh examples/build-kc.sh
# Each line of examples/kc-tests.txt is: expected exit code, a tab, a program.
# kc itself runs on this machine; the programs it produces are AArch64 and RISC-V executables,
# run here through qemu-user (binfmt_misc) when this machine is neither.
set -e
cd "$(dirname "$0")/.."
out=target/kc
rm -rf "$out" && mkdir -p "$out"
cargo build --quiet --manifest-path old/rust/Cargo.toml --target-dir target
{ cat examples/kc.ki; echo "(build compile \"$out/kc.o\")"; } | target/debug/ki -s "$out/store" | tail -1
cc -O2 -Wall -o "$out/kc" examples/kc-main.c runtime/ki_rt.c "$out/kc.o"
ok=0; bad=0
for target in arm64 riscv64; do
  while IFS="$(printf '\t')" read -r want expr; do
    [ -n "$want" ] || continue
    printf '%s' "$expr" > "$out/t.k0"
    if [ "$want" = error ]; then
      if "$out/kc" $target "$out/t.k0" "$out/t" 2>/dev/null; then got=compiled; else got=error; fi
    else
      "$out/kc" $target "$out/t.k0" "$out/t"
      set +e; "$out/t" > /dev/null; got=$?; set -e
    fi
    if [ "$got" = "$want" ]; then ok=$((ok + 1)); else bad=$((bad + 1)); echo "FAIL ($target): $expr => $got, expected $want"; fi
  done < examples/kc-tests.txt
done
echo "kc: $ok passed, $bad failed"
[ "$bad" = 0 ]

# Self-compilation. s1 = kc.k0 compiled by kc (the compiler written in Ki); s2 = kc.k0 compiled by s1;
# s3 = kc.k0 compiled by s2. All three must be the same bytes. A compiler built for one target must
# also produce the same bytes for the other target as the native one does.
b="$out/boot"; mkdir -p "$b"
for target in arm64 riscv64; do
  "$out/kc" $target examples/kc.k0 "$b/s1-$target"
  "$b/s1-$target" $target examples/kc.k0 "$b/s2-$target"
  "$b/s2-$target" $target examples/kc.k0 "$b/s3-$target"
  cmp "$b/s1-$target" "$b/s2-$target"
  cmp "$b/s2-$target" "$b/s3-$target"
done
"$b/s2-arm64" riscv64 examples/kc.k0 "$b/x-riscv64"; cmp "$b/x-riscv64" "$b/s1-riscv64"
"$b/s2-riscv64" arm64 examples/kc.k0 "$b/x-arm64"; cmp "$b/x-arm64" "$b/s1-arm64"
echo "self-compilation: stages 1, 2, 3 identical for arm64 ($(wc -c < "$b/s1-arm64") bytes) and riscv64 ($(wc -c < "$b/s1-riscv64") bytes)"

# The self-built compiler must agree with kc on every test: same bytes, or an error where kc gives one.
same=0; diff=0
for target in arm64 riscv64; do
  while IFS="$(printf '\t')" read -r want expr; do
    [ -n "$want" ] || continue
    printf '%s' "$expr" > "$out/t.k0"
    rm -f "$out/ta" "$out/tb"
    "$out/kc" $target "$out/t.k0" "$out/ta" 2>/dev/null || true
    "$b/s2-$target" $target "$out/t.k0" "$out/tb" 2>/dev/null || true
    if [ -e "$out/ta" ] && [ -e "$out/tb" ] && cmp -s "$out/ta" "$out/tb"; then same=$((same + 1))
    elif [ ! -e "$out/ta" ] && [ ! -e "$out/tb" ]; then same=$((same + 1))
    else diff=$((diff + 1)); echo "DIFFERENT ($target): $expr"; fi
  done < examples/kc-tests.txt
done
echo "self-built compiler against kc: $same agree, $diff differ"
[ "$diff" = 0 ]
