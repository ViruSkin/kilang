#!/bin/sh
# kic is a compiler for a subset of Ki, written in that subset (examples/kic.ki).
#   sh examples/build-kic.sh
# 1. The Rust implementation checks kic.ki and builds the first compiler, kic1 (it runs on this machine).
# 2. kic1 compiles the small programs in examples/kic-tests for the three targets (arm64, riscv64, x86_64); each must exit with
#    the code listed in expected.txt.
# 3. Self-compilation: kic1 compiles kic.ki (stage 2), stage 2 compiles kic.ki (stage 3), stage 3
#    compiles it again (stage 4). Stages 2, 3 and 4 must be the same bytes, for every target, and a
#    compiler built for one target must produce the same bytes for another as the native one.
# 4. The self-built compiler must compile every test to the same bytes as kic1 does.
# 5. Checking: every program in examples/kic-tests/bad has one mistake in its types, its effects or its borrows. The
#    Rust implementation, kic1 and the self-built compilers must each refuse it, the compilers with
#    "type error", "effect error", "borrow error" or plain "error" (a name that is not known).
# 6. Proofs: kic leaves out a check (array bounds, overflow of + and -, division by zero, cast) when the
#    conditions on the way to it show that it cannot fail. Each program in examples/kic-tests/proof has
#    a known number of checks and of checks left out (proof/expected.txt); kic1 and the self-built
#    compilers must find exactly those: no fewer (a proof lost) and no more (a check wrongly dropped).
#    What is written in the program counts too: :pre of a function (the function is compiled twice, and the
#    copy that trusts :pre is called only where :pre is shown; such a call is counted as a check) and :inv of
#    a loop (relied on only if it holds for the first values and every recur is shown to keep it), and :post
#    (shown wherever the function gives its result; then known of a variable that a let binds to a call).
# 7. The hashes of the definitions: kic hash against ki hash (see the end).
# 8. Programs built from a store (see the end).
# 9. Units, and 10. the names of the functions in the file (see the end).
# Random programs against the Rust implementation, and known ways to spoil the prover that the tests must
# notice: node examples/kic-fuzz.mjs (not run here: it takes minutes).
# Programs for a target that is not this machine run here through qemu-user (binfmt_misc).
# The steps that do not depend on each other run side by side, as many at once as the machine has processors.
set -e
# programs that are meant to fail must not leave core files (qemu writes one per crash)
ulimit -c 0
cd "$(dirname "$0")/.."
out=target/kic
jobs=$(nproc 2>/dev/null || echo 4)
rm -rf "$out" && mkdir -p "$out/t" "$out/st"
# par N CMD: runs the shell text CMD once for each N words read from stdin (as $1..$N), up to $jobs at once
par() { n=$1; shift; xargs -r -n "$n" -P "$jobs" sh -c "$1" sh; }
export out
cargo build --quiet
{ cat examples/kic.ki; echo "(build kic-main \"$out/kic.o\")"; } | target/debug/ki -s "$out/store" > "$out/check.txt"
if grep -q -E 'rejected|:status draft|severity error' "$out/check.txt"; then echo "kic.ki does not check; see $out/check.txt"; exit 1; fi
tail -1 "$out/check.txt"
cc -O2 -Wall -o "$out/kic1" examples/kic-main.c runtime/ki_rt.c "$out/kic.o"

# every test must be a program the Rust implementation accepts without a word
objected=$(ls examples/kic-tests/*.ki | par 1 's=$out/st/$(basename "$1"); if if grep -q "^(import" "$1"; then { target/debug/ki check "$1" 2>&1 || echo ":code (exit)"; }; else target/debug/ki -s "$s" < "$1"; fi | grep -q ":code "; then echo "the Rust implementation objects to $1"; fi; rm -rf "$s"')
if [ -n "$objected" ]; then echo "$objected"; exit 1; fi

# the self-compilation (below) runs while the tests are run: kic1 for every target, then each stage 2 compiles stage 3,
# then each stage 3 compiles stage 4 and another target's stage 2
selfc() {
  for target in arm64 riscv64 x86_64; do "$out/kic1" $target examples/kic.ki "$out/s2-$target"; done
  for target in arm64 riscv64 x86_64; do "$out/s2-$target" $target examples/kic.ki "$out/s3-$target" & done; wait
  for target in arm64 riscv64 x86_64; do "$out/s3-$target" $target examples/kic.ki "$out/s4-$target" & done
  "$out/s3-arm64" riscv64 examples/kic.ki "$out/x-riscv64" &
  "$out/s3-riscv64" x86_64 examples/kic.ki "$out/x-x86_64" &
  "$out/s3-x86_64" arm64 examples/kic.ki "$out/x-arm64" &
  wait
  for target in arm64 riscv64 x86_64; do
    cmp "$out/s2-$target" "$out/s3-$target" && cmp "$out/s3-$target" "$out/s4-$target" || return 1
    cmp "$out/x-$target" "$out/s2-$target" || return 1
  done
}
selfc > "$out/selfc.txt" 2>&1 &
selfpid=$!

res=$(for target in arm64 riscv64 x86_64; do awk -v t=$target 'NF == 2 { print t, $1, $2 }' examples/kic-tests/expected.txt; done |
  par 3 'b=$out/t/$3-$1; "$out/kic1" $1 examples/kic-tests/$3.ki "$b"; "$b" >/dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo ok; else echo "FAIL ($1): $3 => $got, expected $2"; fi')
ok=$(echo "$res" | grep -c '^ok$' || true); bad=$(echo "$res" | grep -c '^FAIL (' || true)
echo "$res" | grep -v '^ok$' || true
echo "kic tests: $ok passed, $bad failed"
if [ "$bad" != 0 ]; then wait $selfpid || true; exit 1; fi

if ! wait $selfpid; then cat "$out/selfc.txt"; echo "self-compilation failed"; exit 1; fi
echo "self-compilation: stages 2, 3, 4 identical for arm64 ($(wc -c < "$out/s2-arm64") bytes), riscv64 ($(wc -c < "$out/s2-riscv64") bytes) and x86_64 ($(wc -c < "$out/s2-x86_64") bytes)"

# a source longer than 1 MiB (kic reads up to 2 MiB): padding, then a test with macros, for kic1 and the self-built compilers
{ awk 'BEGIN { for (i = 0; i < 20000; i++) print "; padding so that what follows lies past the first mebibyte of the source ......." }'; cat examples/kic-tests/mac-calc.ki; } > "$out/big.ki"
for c in kic1:arm64 s3-arm64:arm64 s3-riscv64:riscv64 s3-x86_64:x86_64; do
  b="$out/t/big-${c%%:*}"; "$out/${c%%:*}" ${c#*:} "$out/big.ki" "$b"
  set +e; "$b" 2>/dev/null; got=$?; set -e
  if [ "$got" != 248 ]; then echo "BIG SOURCE (${c%%:*}): $got, expected 248"; exit 1; fi
done
echo "a source of $(wc -c < "$out/big.ki") bytes: compiled and run by all four"

res=$(for target in arm64 riscv64 x86_64; do awk -v t=$target 'NF == 2 { print t, $2 }' examples/kic-tests/expected.txt; done |
  par 2 '"$out/s3-$1" $1 examples/kic-tests/$2.ki "$out/t/self-$2-$1"; if cmp -s "$out/t/$2-$1" "$out/t/self-$2-$1"; then echo same; else echo "DIFFERENT ($1): $2"; fi')
same=$(echo "$res" | grep -c '^same$' || true); diff=$(echo "$res" | grep -c '^DIFFERENT (' || true)
echo "$res" | grep -v '^same$' || true
echo "self-built compiler against kic1: $same agree, $diff differ"
[ "$diff" = 0 ]

# each checking run below writes its program (if it makes one) to a file of its own
compilers="kic1:arm64 s3-arm64:arm64 s3-riscv64:riscv64 s3-x86_64:x86_64"
res=$(for f in examples/kic-tests/bad/*.ki; do echo "rust:- $f"; for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; b=$out/t/bad-$c-$(basename "$2")
    if [ "$c" = rust ]; then if if grep -q "^(import" "$2"; then { target/debug/ki check "$2" 2>&1 || echo ":severity error"; }; else target/debug/ki -s "$b.st" < "$2"; fi | grep -q ":severity error"; then :; else echo "ACCEPTED by the Rust implementation: $2"; fi; rm -rf "$b.st"; exit 0; fi
    msg=$("$out/$c" $t "$2" "$b" 2>&1); got=$?
    case "$got:$msg" in 1:*":severity error"*) echo refused;; *) echo "NOT REFUSED ($out/$c $t): $2 => $got $msg";; esac')
refused=$(echo "$res" | grep -c '^refused$' || true); taken=$(echo "$res" | grep -cE '^(NOT REFUSED|ACCEPTED by)' || true)
echo "$res" | grep -v '^refused$' || true
echo "wrong programs: $refused refusals, $taken accepted"
[ "$taken" = 0 ]

# what a refusal says: the code, the line and the column, the types
res=$(for f in examples/kic-tests/diag/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; msg=$("$out/$c" $t "$2" "$out/t/diag-$c-$(basename "$2")" 2>&1); got=$?
    if [ "$got" = 1 ] && [ "$msg" = "$(cat "${2%.ki}.expected")" ]; then echo said; else echo "REPORT ($out/$c $t): $2 => $got $msg"; fi')
said=$(echo "$res" | grep -c '^said$' || true); unsaid=$(echo "$res" | grep -c '^REPORT (' || true)
echo "$res" | grep -v '^said$' || true
echo "reports of errors: $said as expected, $unsaid not"
[ "$unsaid" = 0 ]

# asserts: which follow, and what is said of those that do not
res=$(for f in examples/kic-tests/prove/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; msg=$("$out/$c" $t "$2" "$out/t/prove-$c-$(basename "$2")" prove 2>&1); got=$?
    if [ "$got" = 0 ] && [ "$msg" = "$(cat "${2%.ki}.expected")" ]; then echo said; else echo "PROVE ($out/$c $t): $2 => $got $msg"; fi')
said=$(echo "$res" | grep -c '^said$' || true); unsaid=$(echo "$res" | grep -c '^PROVE (' || true)
echo "$res" | grep -v '^said$' || true
echo "reports of asserts: $said as expected, $unsaid not"
[ "$unsaid" = 0 ]

res=$(awk 'NF == 3 { print "rust:-", $1, $2, $3; print "kic1:arm64", $1, $2, $3; print "s3-arm64:arm64", $1, $2, $3; print "s3-riscv64:riscv64", $1, $2, $3; print "s3-x86_64:x86_64", $1, $2, $3 }' examples/kic-tests/proof/expected.txt |
  par 4 'c=${1%%:*}; t=${1#*:}; f=examples/kic-tests/proof/$4.ki; b=$out/t/proof-$c-$4
    if [ "$c" = rust ]; then if if grep -q "^(import" "$f"; then { target/debug/ki check "$f" 2>&1 || echo ":code E-(exit)"; }; else target/debug/ki -s "$b.st" < "$f" 2>&1; fi | grep -q ":code E-"; then echo "REFUSED BY RUST: $f"; fi; rm -rf "$b.st"; exit 0; fi
    got=$("$out/$c" $t "$f" "$b" stats 2>&1)
    if [ "$got" = "kic: checks $2, left out $3" ]; then echo proved; else echo "PROOF ($out/$c $t): $f => $got, expected $2 $3"; fi')
proved=$(echo "$res" | grep -c '^proved$' || true); wrong=$(echo "$res" | grep -cE '^(PROOF|REFUSED BY RUST)' || true)
echo "$res" | grep -v '^proved$' || true
echo "proofs: $proved as expected, $wrong not"
[ "$wrong" = 0 ]

# 7. Names in the store: kic1 hash and a self-built compiler give each definition the hash the Rust implementation
#    gives it (ki hash; SPEC.md, section 2); a float that kic cannot write as Rust does is refused
res=$(for f in examples/kic-tests/*.ki examples/kic.ki examples/kj.ki examples/serve.ki; do for c in kic1 s3-x86_64; do echo "$c $f"; done; done |
  par 2 'n=$(basename "$2" .ki); h=$out/t/hash-$1-$n
    case $n in flt-lit[0-9]) if "$out/$1" hash "$2" "$h" 2>&1 | grep -q "^kic hash: a float"; then echo same; else echo "NOT REFUSED (hash, $1): $2"; fi; exit 0;; esac
    if "$out/$1" hash "$2" "$h" >/dev/null 2>&1 && awk "{ h[\$1] = \$2 } END { for (n in h) print n, h[n] }" "$h" | sort > "$h.k" && target/debug/ki hash "$2" 2>/dev/null | sort > "$h.r" && cmp -s "$h.k" "$h.r"; then echo same; else echo "HASHES DIFFER ($out/$1 hash): $2"; fi')
same=$(echo "$res" | grep -c '^same$' || true); differ=$(echo "$res" | grep -cvE '^same$' || true)
echo "$res" | grep -v '^same$' || true
echo "names in the store: $same as the Rust implementation, $differ not"
[ "$differ" = 0 ]

# 8. A program from the store: kic1 builds kic from the store the Rust implementation made of kic.ki (step 1), and that
#    compiler compiles kic.ki to the bytes of stage 3; each test (without import) is published into a store of its own
#    and built from there, and must exit with its code; name-later needs two definitions of one name and is refused
"$out/kic1" x86_64 "$out/store" "$out/kic-store"
"$out/kic-store" x86_64 examples/kic.ki "$out/s3-store"
if ! cmp -s "$out/s3-store" "$out/s3-x86_64"; then echo "kic built from the store compiles kic.ki to other bytes"; exit 1; fi
res=$(for f in $(grep -L "^(import" examples/kic-tests/*.ki); do n=$(basename "$f" .ki); awk -v n="$n" '$2 == n { print n, $1 }' examples/kic-tests/expected.txt; done |
  par 2 'd=$out/t/store-$1; rm -rf "$d"; target/debug/ki -s "$d" < examples/kic-tests/$1.ki > /dev/null 2>&1
    if [ "$1" = name-later ]; then if "$out/kic1" x86_64 "$d" "$d.p" 2>&1 | grep -q "two definitions in the store named"; then echo built; else echo "NOT REFUSED (store): $1"; fi; exit 0; fi
    case $1 in arg|fs-*) echo built; exit 0;; esac
    "$out/kic1" x86_64 "$d" "$d.p" > /dev/null 2>&1; "$d.p" > /dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo built; else echo "FROM THE STORE: $1 => $got, expected $2"; fi')
built=$(echo "$res" | grep -c '^built$' || true); notb=$(echo "$res" | grep -cv '^built$' || true)
echo "$res" | grep -v '^built$' || true
echo "programs from the store: kic built from it as stage 3, $built tests built from their stores, $notb not"
[ "$notb" = 0 ]

# 9. Units (SPEC.md, section 12): each function of a store compiled on its own and their code put together
#    (kic-units.sh). Every test without import, from its store of step 8, for each target, must exit with its code;
#    ct-post-bad and ct-post-bad-ok are refused (a function whose :post is not shown used as a value of a function type
#    with :post). kic built so from the store of kic.ki compiles kic.ki to the bytes of stage 3, and built once more
#    nothing is compiled again
res=$(for f in $(grep -L "^(import" examples/kic-tests/*.ki); do n=$(basename "$f" .ki); for t in arm64 riscv64 x86_64; do awk -v n="$n" -v t=$t '$2 == n { print n, $1, t }' examples/kic-tests/expected.txt; done; done |
  par 3 'd=$out/t/store-$1
    case $1 in arg|fs-*|name-later) echo built; exit 0;; esac
    if ! o=$(sh examples/kic-units.sh "$out/kic1" $3 "$d" "$d.u-$3" 2>&1); then
      case $1 in ct-post-bad|ct-post-bad-ok) if echo "$o" | grep -q "cannot be a value of a function type with :post"; then echo built; else echo "NOT REFUSED (units, $3): $1"; fi;; *) echo "UNITS ($3): $1: $(echo "$o" | tail -1)";; esac; exit 0; fi
    "$d.u-$3" > /dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo built; else echo "FROM UNITS ($3): $1 => $got, expected $2"; fi')
built=$(echo "$res" | grep -c '^built$' || true); notb=$(echo "$res" | grep -cv '^built$' || true)
echo "$res" | grep -v '^built$' || true
[ "$notb" = 0 ] || { echo "units: $built tests built from their units, $notb not"; exit 1; }
for t in arm64 riscv64 x86_64; do
  rm -rf "$out/store/code/$t"
  sh examples/kic-units.sh "$out/kic1" $t "$out/store" "$out/kic-units-$t"
  "$out/kic-units-$t" $t examples/kic.ki "$out/s3-units-$t"
  if ! cmp -s "$out/s3-units-$t" "$out/s3-$t"; then echo "kic built from units compiles kic.ki to other bytes ($t)"; exit 1; fi
done
again=$(sh -x examples/kic-units.sh "$out/kic1" x86_64 "$out/store" "$out/kic-units-again" 2>&1 | grep -c ' unit$' || true)
cmp -s "$out/kic-units-again" "$out/kic-units-x86_64" || { echo "kic built again from its units differs"; exit 1; }
[ "$again" = 0 ] || { echo "built again, $again units were compiled again"; exit 1; }
echo "units: $built tests built from their units, kic built so for each target as stage 3, $(ls "$out/store/code/x86_64" | wc -l) units, none compiled again"

# 10. Names: with names, the program is the same bytes up to its end, then an ELF symbol table that readelf reads, for
#    each target; and it runs as before
for t in arm64 riscv64 x86_64; do
  "$out/kic1" $t examples/kic-tests/lib-float.ki "$out/t/names-$t" names > /dev/null
  "$out/kic1" $t examples/kic-tests/lib-float.ki "$out/t/plain-$t"
  n=$(stat -c %s "$out/t/plain-$t")
  head -c "$n" "$out/t/names-$t" | tail -c +65 | cmp -s - "$out/t/plain-$t" -i 0:64 || { echo "names ($t): the code differs"; exit 1; }
  readelf -s "$out/t/names-$t" | grep -q ' float-exp$' || { echo "names ($t): no symbol float-exp"; exit 1; }
  readelf -s "$out/t/names-$t" | grep -q ' float-pow2.chk$' || { echo "names ($t): no symbol float-pow2.chk"; exit 1; }
  got=0; "$out/t/names-$t" || got=$?; [ "$got" = 7 ] || { echo "names ($t): exit $got"; exit 1; }
done
echo "names: the functions of a program in its ELF file for each target, its code as without them"
