#!/bin/sh
# Builds kic and kis into target/build, with no tests: the seed (bin/kic-seed-x86_64.xz) compiles compiler/kic.ki, the result compiles
# it again, until
# the result is the same bytes as the compiler that made it. Then, if there is a ki-check (docs/trust.md; KI_CHECK names another), it
# compares the machine code of both with their sources, function by function: no test runs, and none is needed for what it confirms.
set -e
cd "$(dirname "$0")/.."
out=target/build
mkdir -p "$out"
xz -dc bin/kic-seed-x86_64.xz > "$out/seed"; chmod +x "$out/seed"
"$out/seed" x86_64 compiler/kic.ki "$out/kic1"
# into files of their own first: kic and kis may be running
"$out/kic1" x86_64 compiler/kic.ki "$out/kic.new"; mv -f "$out/kic.new" "$out/kic"
cmp -s "$out/kic1" "$out/kic" || { "$out/kic" x86_64 compiler/kic.ki "$out/kic2"; cmp "$out/kic" "$out/kic2"; }
"$out/kic" x86_64 compiler/kis.ki "$out/kis.new"; mv -f "$out/kis.new" "$out/kis"
echo "built: $out/kic, $out/kis"
check=${KI_CHECK:-proof/.lake/build/bin/ki-check}
[ -x "$check" ] || check=$(command -v ki-check || true)
if ! { [ -n "$check" ] && "$check" code 2>&1 | grep -q 'FILE TEXT LIST'; }; then
  echo "the machine code: NOT COMPARED with the source, there is no ki-check of 0.23 or later (cd proof && lake build, or the release)"; exit 0
fi
for p in kic kis; do
  # the same file with the names of its functions after it (the header of 64 bytes says where they are)
  "$out/kic" x86_64 compiler/$p.ki "$out/$p.names" names
  cmp -i 64 -n $(($(stat -c %s "$out/$p") - 64)) "$out/$p" "$out/$p.names"
  "$out/kic" x86_64 compiler/$p.ki "$out/$p.txt" why 2> "$out/$p.why"
  "$check" code "$out/$p.names" "$out/$p.txt" "$out/$p.why" > "$out/$p.code" || { tail -20 "$out/$p.code"; echo "the machine code of $p is not confirmed"; exit 1; }
  echo "$p: $(tail -1 "$out/$p.code")"
done
