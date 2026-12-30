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
# confirm TARGET PROGRAM NAME: writes the program for TARGET to target/build/NAME.names and compares it with its source
confirm() {
  "$out/kic" $1 compiler/$2.ki "$out/$3.names" names
  "$out/kic" $1 compiler/$2.ki "$out/$3.txt" why 2> "$out/$3.why"
  "$check" code "$out/$3.names" "$out/$3.txt" "$out/$3.why" > "$out/$3.code" || { tail -20 "$out/$3.code"; echo "the machine code of $3 is not confirmed"; exit 1; }
  echo "$3: $(tail -1 "$out/$3.code")"
  # how many of them one theorem speaks of, from the text to the processor (0.76 or later)
  grep '^from the text' "$out/$3.code" | sed "s/^/$3: /" || true
  # that text is the program as it is written, its macros expanded and its closures compared a second time (0.73 or later)
  if [ $1 = x86_64 ] && grep -q 'macros expanded again' "$check"; then
    "$check" source compiler/$2.ki "$out/$3.txt" lib > "$out/$3.source" || { tail -20 "$out/$3.source"; echo "the text of $3 is not the source"; exit 1; }
    echo "$3: $(tail -1 "$out/$3.source")"
  fi
  # its types, regions, owners and effects, by a checker that is proved (0.67 or later: the types)
  if "$check" 2>&1 | grep -q 'types TEXT'; then
    "$check" types "$out/$3.txt" > "$out/$3.types" || { tail -20 "$out/$3.types"; echo "the types of $3 are not confirmed"; exit 1; }
    echo "$3: $(tail -1 "$out/$3.types")"
  fi
}
for p in kic kis; do
  confirm x86_64 $p $p
  # it is the same file, with the names of its functions after it (the header of 64 bytes says where they are)
  cmp -i 64 -n $(($(stat -c %s "$out/$p") - 64)) "$out/$p" "$out/$p.names"
done
for t in arm64 riscv64; do confirm $t kis kis-$t; done
# the compiler itself for the other two machines: a minute more, for a release
[ -z "$ALL" ] || for t in arm64 riscv64; do confirm $t kic kic-$t; done
