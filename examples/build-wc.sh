#!/bin/sh
# Compile the examples to an object file, link it with a C main, run it.
#   sh examples/build-wc.sh [files to count lines in]
set -e
cd "$(dirname "$0")/.."
out=target/wc-example
rm -rf "$out" && mkdir -p "$out"
cargo build --quiet --manifest-path old/rust/Cargo.toml --target-dir target
{ sed '/^(names)/,$d' conformance/01-examples.ki; echo "(build count-lines clamp \"$out/ki.o\")"; } \
  | target/debug/ki -s "$out/store" | tail -1
cc -O2 -Wall -o "$out/wc" examples/wc.c runtime/ki_rt.c "$out/ki.o"
"$out/wc" "${@:-conformance/native/lines.txt}"
