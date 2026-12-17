#!/bin/sh
# kj (examples/kj.ki), a small jq in Ki: build it with kic and with the Rust implementation, run the cases in
# examples/kj-tests against what is expected. Run sh examples/build-kic.sh first (it builds target/kic/kic1).
#   sh examples/kj-test.sh
set -e
cd "$(dirname "$0")/.."
out=target/kj && mkdir -p "$out"
case "$(uname -m)" in x86_64) t=x86_64;; aarch64) t=arm64;; riscv64) t=riscv64;; *) t=x86_64;; esac
target/kic/kic1 $t examples/kj.ki "$out/kj-kic"
target/debug/ki build examples/kj.ki -o "$out/kj-rust"
bad=0; n=0
for kj in kj-kic kj-rust; do
  while read -r name args; do
    case "$name" in ''|'#'*) continue;; esac
    n=$((n + 1))
    got=$(cd examples/kj-tests && { "../../$out/$kj" $args "$name.json" 2>&1 && echo "exit 0" || echo "exit $?"; })
    if [ "$got" != "$(cat "examples/kj-tests/$name.expected")" ]; then echo "FAIL ($kj): $name"; bad=$((bad + 1)); fi
  done < examples/kj-tests/cases.txt
done
echo "kj: $((n - bad)) of $n as expected"
[ "$bad" = 0 ]
