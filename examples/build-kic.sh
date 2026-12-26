#!/bin/sh
# The tests of kic, the compiler of Ki written in Ki (compiler/kic.ki). To build it only: sh examples/build.sh (seconds).
#   sh examples/build-kic.sh          every step below, for the three targets: before a release, and after a change of the code
#                                     for a target or of the units, the libraries or the store
#   sh examples/build-kic.sh quick    x86_64 only, and without steps 8, 9, 9b and ki-check: after each other change
# Each line of the result ends with the seconds its step took.
# 1. The first compiler, kic1 (it runs on this machine), is kic.ki compiled by a kic already built: the seed,
#    bin/kic-seed-x86_64.xz (or the file KIC_SEED names). With KIC_RUST=1 the Rust implementation builds it instead.
#    The seed must know what kic.ki uses: when kic.ki takes up something new, build once with the seed of before
#    (or KIC_RUST=1), then make the new stage 3 the seed: xz -9e -c target/kic/s3-x86_64 > bin/kic-seed-x86_64.xz.
#    The build needs no Rust: kis (compiler/kis.ki, the operations on a store), built by kic1, makes the stores, and
#    kic1 check checks the tests. The Rust implementation (old/rust/, frozen at 0.7) is where the expected answers came
#    from: the hashes of the tests (kic-tests/hashes.txt), the outputs of kis-tests and of conformance. A test whose
#    first lines say "; kic-only" uses what only kic has (it has no hashes there).
# 2. kic1 compiles the small programs in examples/kic-tests for the three targets (arm64, riscv64, x86_64); each must exit with
#    the code listed in expected.txt.
# 3. Self-compilation: kic1 compiles kic.ki (stage 2), stage 2 compiles kic.ki (stage 3), stage 3
#    compiles it again (stage 4). Stages 2, 3 and 4 must be the same bytes, for every target, and a
#    compiler built for one target must produce the same bytes for another as the native one.
# 4. The self-built compiler must compile every test to the same bytes as kic1 does.
# 5. Checking: every program in examples/kic-tests/bad has one mistake in its types, its effects or its borrows. The
#    compilers, kic1 and the self-built ones, must each refuse it with
#    "type error", "effect error", "borrow error" or plain "error" (a name that is not known).
# 6. Proofs: kic leaves out a check (array bounds, overflow of + and -, division by zero, cast) when the
#    conditions on the way to it show that it cannot fail. Each program in examples/kic-tests/proof has
#    a known number of checks and of checks left out (proof/expected.txt); kic1 and the self-built
#    compilers must find exactly those: no fewer (a proof lost) and no more (a check wrongly dropped).
#    What is written in the program counts too: :pre of a function (the function is compiled twice, and the
#    copy that trusts :pre is called only where :pre is shown; such a call is counted as a check) and :inv of
#    a loop (relied on only if it holds for the first values and every recur is shown to keep it), and :post
#    (shown wherever the function gives its result; then known of a variable that a let binds to a call).
# 7. The hashes of the definitions: kic hash against kic-tests/hashes.txt (see the end).
# 8. Programs built from a store (see the end).
# 9. Units, 10. the names of the functions in the file, 11. kis and conformance (see the end).
# Random programs against the Rust implementation, and known ways to spoil the prover that the tests must
# notice: node examples/kic-fuzz.mjs (not run here: it takes minutes, and needs cargo build).
# Programs for a target that is not this machine run here through qemu-user (binfmt_misc).
# The steps that do not depend on each other run side by side, on half of the processors (JOBS=N: on N).
set -e
# programs that are meant to fail must not leave core files (qemu writes one per crash)
ulimit -c 0
quick=0; case "${1:-}" in quick) quick=1;; "") ;; *) echo "usage: build-kic.sh [quick]"; exit 2;; esac
cd "$(dirname "$0")/.."
targets="arm64 riscv64 x86_64"; [ $quick = 0 ] || targets=x86_64
out=target/kic
# half of the cores, so that the machine stays usable (JOBS=N: another number)
jobs=${JOBS:-$(( ($(nproc 2>/dev/null || echo 4) + 1) / 2 ))}
rm -rf "$out" && mkdir -p "$out/t" "$out/st"
# par N CMD: runs the shell text CMD once for each N words read from stdin (as $1..$N), up to $jobs at once
par() { n=$1; shift; xargs -r -n "$n" -P "$jobs" sh -c "$1" sh; }
export out
# done_ TEXT: a step has ended: its result and the seconds since the step before
t0=$(date +%s); t1=$t0
done_() { t2=$(date +%s); echo "$1 ($((t2 - t1)) s)"; t1=$t2; }
if [ "${KIC_RUST:-0}" = 1 ]; then
  cargo build --quiet --manifest-path old/rust/Cargo.toml --target-dir target
  { cat compiler/kic.ki; echo "(build kic-main \"$out/kic.o\")"; } | target/debug/ki -s "$out/store" > "$out/check.txt"
  if grep -q -E 'rejected|:status draft|severity error' "$out/check.txt"; then echo "kic.ki does not check; see $out/check.txt"; exit 1; fi
  tail -1 "$out/check.txt"
  cc -O2 -Wall -o "$out/kic1" examples/kic-main.c runtime/ki_rt.c "$out/kic.o"
else
  if [ -n "${KIC_SEED:-}" ]; then cp "$KIC_SEED" "$out/seed"; else xz -dc bin/kic-seed-x86_64.xz > "$out/seed"; fi
  chmod +x "$out/seed"
  "$out/seed" x86_64 compiler/kic.ki "$out/kic1"
  done_ "kic1: kic.ki compiled by the seed"
fi
# kis, built by kic1; it runs kic1 to check and to hash
"$out/kic1" x86_64 compiler/kis.ki "$out/kis"
KIC="$(realpath "$out/kic1")"; export KIC
# the store of kic.ki for steps 8 and 9 (with KIC_RUST=1 the Rust implementation made it above)
if [ "${KIC_RUST:-0}" != 1 ]; then "$out/kis" -s "$out/store" '(load "compiler/kic.ki")' > "$out/check.txt" 2>&1 || true; fi
store_ok=1
if grep -q -E 'rejected|:status draft|severity error' "$out/check.txt"; then store_ok=0; echo "kis does not take kic.ki: no store of it (steps 8 and 9 for kic.ki left out); see $out/check.txt"; fi
export store_ok

# every test must be a program kic1 check passes without a word
objected=$(ls examples/kic-tests/*.ki | par 1 'if [ -n "$("$out/kic1" check "$1" 2>&1)" ]; then echo "kic1 check objects to $1"; fi')
if [ -n "$objected" ]; then echo "$objected"; exit 1; fi

# the self-compilation (below) runs while the tests are run: kic1 for every target, then each stage 2 compiles stage 3,
# then each stage 3 compiles stage 4 and another target's stage 2
selfc() {
  for target in $targets; do "$out/kic1" $target compiler/kic.ki "$out/s2-$target"; done
  for target in $targets; do "$out/s2-$target" $target compiler/kic.ki "$out/s3-$target" & done; wait
  for target in $targets; do "$out/s3-$target" $target compiler/kic.ki "$out/s4-$target" & done
  if [ $quick = 0 ]; then
    "$out/s3-arm64" riscv64 compiler/kic.ki "$out/x-riscv64" &
    "$out/s3-riscv64" x86_64 compiler/kic.ki "$out/x-x86_64" &
    "$out/s3-x86_64" arm64 compiler/kic.ki "$out/x-arm64" &
  fi
  wait
  for target in $targets; do
    cmp "$out/s2-$target" "$out/s3-$target" && cmp "$out/s3-$target" "$out/s4-$target" || return 1
    [ $quick = 1 ] || cmp "$out/x-$target" "$out/s2-$target" || return 1
  done
}
selfc > "$out/selfc.txt" 2>&1 &
selfpid=$!

res=$(for target in $targets; do awk -v t=$target 'NF == 2 { print t, $1, $2 }' examples/kic-tests/expected.txt; done |
  par 3 'b=$out/t/$3-$1; "$out/kic1" $1 examples/kic-tests/$3.ki "$b"; "$b" >/dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo ok; else echo "FAIL ($1): $3 => $got, expected $2"; fi')
ok=$(echo "$res" | grep -c '^ok$' || true); bad=$(echo "$res" | grep -c '^FAIL (' || true)
echo "$res" | grep -v '^ok$' || true
done_ "kic tests: $ok passed, $bad failed"
if [ "$bad" != 0 ]; then wait $selfpid || true; exit 1; fi
# par where the system gives no thread (a limit of 1): the same results, in the thread there is
res=$(for t in par par-deep par-region par-tree split split-big; do awk -v n=$t '$2 == n && NF == 2 { print n, $1 }' examples/kic-tests/expected.txt; done |
  par 2 '(ulimit -u 1; exec "$out/t/$1-x86_64") >/dev/null 2>&1; got=$?
    # room for the 128 GiB of the program, not for 1 GiB more: nothing for a worker
    (ulimit -v 134800000; exec "$out/t/$1-x86_64") >/dev/null 2>&1; v=$?; [ "$v" = "$2" ] || got="$v (no room)"; if [ "$got" = "$2" ]; then echo ok; else echo "FAIL (no threads): $1 => $got, expected $2"; fi')
echo "$res" | grep -v '^ok$' || true
done_ "par with no threads: $(echo "$res" | grep -c '^ok$') of 6 as expected"
if [ "$(echo "$res" | grep -c '^ok$')" != 6 ]; then wait $selfpid || true; exit 1; fi

if ! wait $selfpid; then cat "$out/selfc.txt"; echo "self-compilation failed"; exit 1; fi
sizes=$(for t in $targets; do printf '%s' ", $t ($(wc -c < "$out/s2-$t") bytes)"; done)
done_ "self-compilation: stages 2, 3, 4 identical for ${sizes#, }"

# the compilers that check: which, and for which target
compilers="kic1:arm64 s3-arm64:arm64 s3-riscv64:riscv64 s3-x86_64:x86_64"; [ $quick = 0 ] || compilers="s3-x86_64:x86_64"

# a source longer than 1 MiB (kic reads up to 2 MiB): padding, then a test with macros, for kic1 and the self-built compilers
{ awk 'BEGIN { for (i = 0; i < 20000; i++) print "; padding so that what follows lies past the first mebibyte of the source ......." }'; cat examples/kic-tests/mac-calc.ki; } > "$out/big.ki"
for c in $compilers; do
  b="$out/t/big-${c%%:*}"; "$out/${c%%:*}" ${c#*:} "$out/big.ki" "$b"
  set +e; "$b" 2>/dev/null; got=$?; set -e
  if [ "$got" != 248 ]; then echo "BIG SOURCE (${c%%:*}): $got, expected 248"; exit 1; fi
done
done_ "a source of $(wc -c < "$out/big.ki") bytes: compiled and run by each"

res=$(for target in $targets; do awk -v t=$target 'NF == 2 { print t, $2 }' examples/kic-tests/expected.txt; done |
  par 2 '"$out/s3-$1" $1 examples/kic-tests/$2.ki "$out/t/self-$2-$1"; if cmp -s "$out/t/$2-$1" "$out/t/self-$2-$1"; then echo same; else echo "DIFFERENT ($1): $2"; fi')
same=$(echo "$res" | grep -c '^same$' || true); diff=$(echo "$res" | grep -c '^DIFFERENT (' || true)
echo "$res" | grep -v '^same$' || true
done_ "self-built compiler against kic1: $same agree, $diff differ"
[ "$diff" = 0 ]

# each checking run below writes its program (if it makes one) to a file of its own
res=$(for f in examples/kic-tests/bad/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; b=$out/t/bad-$c-$(basename "$2")
    msg=$("$out/$c" $t "$2" "$b" 2>&1); got=$?
    case "$got:$msg" in 1:*":severity error"*) echo refused;; *) echo "NOT REFUSED ($out/$c $t): $2 => $got $msg";; esac')
refused=$(echo "$res" | grep -c '^refused$' || true); taken=$(echo "$res" | grep -c '^NOT REFUSED' || true)
echo "$res" | grep -v '^refused$' || true
done_ "wrong programs: $refused refusals, $taken accepted"
[ "$taken" = 0 ]

# what a refusal says: the code, the line and the column, the types
res=$(for f in examples/kic-tests/diag/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; msg=$("$out/$c" $t "$2" "$out/t/diag-$c-$(basename "$2")" 2>&1); got=$?
    if [ "$got" = 1 ] && [ "$msg" = "$(cat "${2%.ki}.expected")" ]; then echo said; else echo "REPORT ($out/$c $t): $2 => $got $msg"; fi')
said=$(echo "$res" | grep -c '^said$' || true); unsaid=$(echo "$res" | grep -c '^REPORT (' || true)
echo "$res" | grep -v '^said$' || true
done_ "reports of errors: $said as expected, $unsaid not"
[ "$unsaid" = 0 ]

# ki-check, the proved checker (proof/, in Lean; docs/trust.md): it shows again every check that kic left out, in kic itself, in kis
# and in every test. proof/tests/*.ki: what it must not confirm, all checks taken as left out; and a list with a line taken out must
# not pass. Not in the quick build. It needs Lean (lake, on the PATH or in ~/.elan/bin): without it the step is left out, and says so
lake=$(command -v lake || echo "${HOME:-}/.elan/bin/lake")
if [ $quick = 1 ]; then :
elif [ ! -x "$lake" ]; then echo "ki-check: LEFT OUT, there is no Lean here; the checks that kic left out rest on its prover alone"
else
  (cd proof && "$lake" build) > "$out/lake.txt" 2>&1 || { cat "$out/lake.txt"; exit 1; }
  if grep -q "sorryAx\|declaration uses .sorry" "$out/lake.txt" || [ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$out/lake.txt")" != 3 ]; then echo "proof/: not what is proved"; cat "$out/lake.txt"; exit 1; fi
  check=proof/.lake/build/bin/ki-check; export check
  confirm='b=$out/t/check-$(echo "$1" | tr / _); "$out/s3-x86_64" x86_64 "$1" "$b" why >/dev/null 2>"$b.why" || exit 0
    timeout "${2:-600}" "$check" "$b" "$b.why" >"$b.out" 2>&1; got=$?; sum=$(tail -1 "$b.out"); case "$got:$sum" in 0:confirmed*) echo "$sum";; *) echo "UNCONFIRMED $1";; esac; rm -f "$b" "$b.why" "$b.out"'
  # kic itself takes a minute: beside the others
  { echo compiler/kic.ki | LEAN_NUM_THREADS=$(((jobs + 1) / 2)) par 1 "$confirm" > "$out/check-kic.txt"; } & one=$!
  { echo compiler/kis.ki; ls examples/kic-tests/*.ki examples/kic-tests/proof/*.ki examples/kic-tests/prove/*.ki examples/kic-tests/stop/*.ki; } | sed 's/$/ 60/' |
    (jobs=$(((jobs + 1) / 2)); export LEAN_NUM_THREADS=1 KI_LIB=examples/kic-tests/stop/lib; par 2 "$confirm") > "$out/check.out"
  wait $one; cat "$out/check-kic.txt" >> "$out/check.out"
  # those it cannot confirm are known: one it cannot show, four at the limits of size (1000 variables, 250 loops in each other), where it takes over a minute
  sed -n 's/^UNCONFIRMED //p' "$out/check.out" | LC_ALL=C sort | diff proof/tests/unconfirmed.txt -
  grep -q '^confirmed' "$out/check-kic.txt"
  for f in proof/tests/*.ki; do
    "$out/s3-x86_64" x86_64 "$f" "$out/checkt" why >/dev/null 2>"$out/checkt.why"
    set +e; "$check" "$out/checkt" "$out/checkt.why" all > "$out/checkt.out" 2>&1; set -e
    diff "${f%.ki}.expected" "$out/checkt.out"
  done
  "$out/s3-x86_64" x86_64 proof/tests/pre.ki "$out/checkt" why 2>&1 >/dev/null | grep -v '^+' > "$out/checkt.why"
  if "$check" "$out/checkt" "$out/checkt.why" >/dev/null; then echo "ki-check passes over a check that is not in the list"; exit 1; fi
  # the machine code: what ki-check reads of each program is what its source says (docs/trust.md); 1: a function that is not
  code='b=$out/t/code-$(echo "$1" | tr / _); "$out/s3-x86_64" x86_64 "$1" "$b" names >/dev/null 2>&1 && "$out/s3-x86_64" x86_64 "$1" "$b.txt" why >/dev/null 2>"$b.why" || exit 0
    "$check" code "$b" "$b.txt" "$b.why" >"$b.out" 2>&1; got=$?; sum=$(tail -1 "$b.out"); case "$got:$sum" in [02]:machine*) echo "$sum";; *) echo "REFUSED $1";; esac; rm -f "$b" "$b.txt" "$b.why" "$b.out"'
  { echo compiler/kic.ki; echo compiler/kis.ki; ls examples/kic-tests/*.ki; } | (export LEAN_NUM_THREADS=2; jobs=$(((jobs + 1) / 2)); par 1 "$code") > "$out/code.out"
  sed -n 's/^REFUSED //p' "$out/code.out" | LC_ALL=C sort | diff proof/tests/refused.txt -
  # one instruction changed, and it is refused
  "$out/s3-x86_64" x86_64 compiler/kis.ki "$out/checkt" why 2> "$out/checkt.why"; "$out/s3-x86_64" x86_64 compiler/kis.ki "$out/checkc" names
  at=$(($(nm "$out/checkc" | awk '/ T kids$/ { print "0x" $1 }') - 0x400000)); printf '\220' | dd of="$out/checkc" bs=1 seek=$at conv=notrunc 2>/dev/null
  if "$check" code "$out/checkc" "$out/checkt" "$out/checkt.why" >/dev/null; then echo "ki-check passes over machine code that was changed"; exit 1; fi
  done_ "ki-check code: $(sed 's/.*confirmed: \([0-9]*\) functions of \([0-9]*\).*/\1 \2/' "$out/code.out" | awk 'NF == 2 { a += $1; b += $2 } END { print a " functions of " b }') are confirmed in their machine code; $(wc -l < proof/tests/refused.txt) programs known with one that is not"
  done_ "ki-check: $(awk '/^confirmed/ { n += $2 } END { print n }' "$out/check.out") checks left out shown again in $(grep -c '^confirmed' "$out/check.out") programs, kic and kis among them; $(wc -l < proof/tests/unconfirmed.txt) known with one it cannot show"
fi

# asserts: which follow, and what is said of those that do not
# a stop of the program (an index out of bounds, an overflow, memory) says its line on the error stream
res=$(for f in examples/kic-tests/stop/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; b=$out/t/stop-$c-$(basename "$2" .ki)
    KI_LIB=examples/kic-tests/stop/lib "$out/$c" $t "$2" "$b" >/dev/null 2>&1; msg=$("$b" 2>&1 >/dev/null); got=$?
    if [ "$got" = 3 ] && [ "$msg" = "$(cat "${2%.ki}.expected")" ]; then echo said; else echo "STOP ($out/$c $t): $2 => $got $msg"; fi')
said=$(echo "$res" | grep -c '^said$' || true); unsaid=$(echo "$res" | grep -c '^STOP (' || true)
echo "$res" | grep -v '^said$' || true
done_ "stops of programs: $said as expected, $unsaid not"
[ "$unsaid" = 0 ]

res=$(for f in examples/kic-tests/prove/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; msg=$("$out/$c" $t "$2" "$out/t/prove-$c-$(basename "$2")" prove 2>&1); got=$?
    if [ "$got" = 0 ] && [ "$msg" = "$(cat "${2%.ki}.expected")" ]; then echo said; else echo "PROVE ($out/$c $t): $2 => $got $msg"; fi')
said=$(echo "$res" | grep -c '^said$' || true); unsaid=$(echo "$res" | grep -c '^PROVE (' || true)
echo "$res" | grep -v '^said$' || true
done_ "reports of asserts: $said as expected, $unsaid not"
[ "$unsaid" = 0 ]

# what a program takes on trust: kic TARGET SOURCE OUT trust lists each admit and device and counts them (trust/)
res=$(for f in examples/kic-tests/trust/*.ki; do for c in $compilers; do echo "$c $f"; done; done |
  par 2 'c=${1%%:*}; t=${1#*:}; msg=$("$out/$c" $t "$2" "$out/t/trust-$c-$(basename "$2")" trust 2>&1); got=$?
    if [ "$got" = 0 ] && [ "$msg" = "$(cat "${2%.ki}.expected")" ]; then echo said; else echo "TRUST ($out/$c $t): $2 => $got $msg"; fi')
said=$(echo "$res" | grep -c '^said$' || true); unsaid=$(echo "$res" | grep -c '^TRUST (' || true)
echo "$res" | grep -v '^said$' || true
done_ "lists of trust: $said as expected, $unsaid not"
[ "$unsaid" = 0 ]

# kic TARGET SOURCE OUT doubt keeps the checks that were shown needless, and one that fails says that the prover was wrong
# (exit 4): every test built so must end as it does without; so must kic itself, which then compiles itself to the same
# bytes. In doubt/ what an admit says is false, and that is what the program must say.
res=$({ for target in $targets; do awk -v t=$target 'NF == 2 { print t, $1, $2 }' examples/kic-tests/expected.txt; done
    for f in examples/kic-tests/doubt/*.ki; do for target in $targets; do echo "$target 4 doubt/$(basename "$f" .ki)"; done; done
    echo "x86_64 self kic"; } |
  par 3 'b=$out/t/doubt-$1-$(basename "$3"); c=$out/s3-$1
    if [ "$2" = self ]; then
      "$c" $1 compiler/kic.ki "$b" doubt >/dev/null 2>&1 && "$b" $1 compiler/kic.ki "$b.2" && cmp "$b.2" "$c" && echo ok || echo "DOUBT ($1): kic"
    else
      "$c" $1 examples/kic-tests/$3.ki "$b" doubt >/dev/null 2>&1; msg=$("$b" 2>&1 >/dev/null); got=$?; e=examples/kic-tests/$3.expected
      if [ "$got" = "$2" ] && { [ ! -e "$e" ] || [ "$msg" = "$(cat "$e")" ]; }; then echo ok; else echo "DOUBT ($1): $3 => $got $msg, expected $2"; fi
    fi')
ok=$(echo "$res" | grep -c '^ok$' || true); bad=$(echo "$res" | grep -c '^DOUBT (' || true)
echo "$res" | grep -v '^ok$' || true
done_ "with the checks shown needless kept: $ok as without, $bad not"
[ "$bad" = 0 ]

res=$(awk -v cs="$compilers" 'NF == 3 { n = split(cs, c, " "); for (i = 1; i <= n; i++) print c[i], $1, $2, $3 }' examples/kic-tests/proof/expected.txt |
  par 4 'c=${1%%:*}; t=${1#*:}; f=examples/kic-tests/proof/$4.ki; b=$out/t/proof-$c-$4
    got=$("$out/$c" $t "$f" "$b" stats 2>&1)
    if [ "$got" = "kic: checks $2, left out $3" ]; then echo proved; else echo "PROOF ($out/$c $t): $f => $got, expected $2 $3"; fi')
proved=$(echo "$res" | grep -c '^proved$' || true); wrong=$(echo "$res" | grep -c '^PROOF' || true)
echo "$res" | grep -v '^proved$' || true
done_ "proofs: $proved as expected, $wrong not"
[ "$wrong" = 0 ]

# 7. Names in the store: kic1 hash and a self-built compiler give each definition of a test the hash the Rust
#    implementation gave it (ki hash; SPEC.md, section 2), as kic-tests/hashes.txt has them; a float that kic cannot
#    write as Rust does is refused (flt-lit0..4); kic.ki, kj.ki and serve.ki get the same hashes from both
res=$({ for n in $(cut -d" " -f1 examples/kic-tests/hashes.txt | sort -u) flt-lit0 flt-lit1 flt-lit2 flt-lit3 flt-lit4; do echo examples/kic-tests/$n.ki; done; echo compiler/kic.ki examples/kj.ki examples/serve.ki; } | tr " " "\n" | while read -r f; do for c in kic1 s3-x86_64; do echo "$c $f"; done; done |
  par 2 'n=$(basename "$2" .ki); h=$out/t/hash-$1-$n
    case $n in flt-lit[0-9]) if "$out/$1" hash "$2" "$h" 2>&1 | grep -q "^kic hash: a float"; then echo same; else echo "NOT REFUSED (hash, $1): $2"; fi; exit 0;; esac
    if ! "$out/$1" hash "$2" "$h" >/dev/null 2>&1; then echo "NO HASHES ($out/$1 hash): $2"; exit 0; fi
    awk -v n="$n" "{ h[\$1] = \$2 } END { for (k in h) print n, k, h[k] }" "$h" | sort > "$h.k"
    case $n in kic|kj|serve) if [ "$1" = kic1 ]; then echo same; exit 0; fi; "$out/kic1" hash "$2" "$h.1" >/dev/null 2>&1
      awk -v n="$n" "{ h[\$1] = \$2 } END { for (k in h) print n, k, h[k] }" "$h.1" | sort | cmp -s - "$h.k" && echo same || echo "HASHES DIFFER (kic1 and $1): $2"; exit 0;; esac
    if grep "^$n " examples/kic-tests/hashes.txt | cmp -s - "$h.k"; then echo same; else echo "HASHES DIFFER ($out/$1 hash): $2"; fi')
same=$(echo "$res" | grep -c '^same$' || true); differ=$(echo "$res" | grep -cvE '^same$' || true)
echo "$res" | grep -v '^same$' || true
done_ "names in the store: $same as expected, $differ not"
[ "$differ" = 0 ]

if [ $quick = 0 ]; then
# 8. A program from the store: kic1 builds kic from the store kis made of kic.ki (step 1), and that compiler compiles
#    kic.ki to the bytes of stage 3; each test (without import) is published by kis into a store of its own and built
#    from there, and must exit with its code; name-later needs two definitions of one name and is refused; kis does
#    not take flt-lit0..4 (kic hash refuses them, step 7)
if [ "$store_ok" = 1 ]; then
"$out/kic1" x86_64 "$out/store" "$out/kic-store"
"$out/kic-store" x86_64 compiler/kic.ki "$out/s3-store"
if ! cmp -s "$out/s3-store" "$out/s3-x86_64"; then echo "kic built from the store compiles kic.ki to other bytes"; exit 1; fi
fi
res=$(for f in $(grep -L -e "^(import" -e "^; kic-only" examples/kic-tests/*.ki); do n=$(basename "$f" .ki); awk -v n="$n" '$2 == n { print n, $1 }' examples/kic-tests/expected.txt; done |
  par 2 'd=$out/t/store-$1; rm -rf "$d"
    case $1 in flt-lit[0-9]) echo built; exit 0;; esac
    "$out/kis" -s "$d" < examples/kic-tests/$1.ki > "$d.txt" 2>&1
    if grep -q -E "^\(rejected|:status draft" "$d.txt"; then echo "KIS DOES NOT TAKE: $1 (see $d.txt)"; exit 0; fi
    if [ "$1" = name-later ]; then if "$out/kic1" x86_64 "$d" "$d.p" 2>&1 | grep -q "two definitions in the store named"; then echo built; else echo "NOT REFUSED (store): $1"; fi; exit 0; fi
    case $1 in arg|fs-*) echo built; exit 0;; esac
    "$out/kic1" x86_64 "$d" "$d.p" > /dev/null 2>&1; "$d.p" > /dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo built; else echo "FROM THE STORE: $1 => $got, expected $2"; fi')
built=$(echo "$res" | grep -c '^built$' || true); notb=$(echo "$res" | grep -cv '^built$' || true)
echo "$res" | grep -v '^built$' || true
done_ "programs from the store: kic built from it as stage 3, $built tests built from their stores, $notb not"
[ "$notb" = 0 ]

# 9. Units (SPEC.md, section 12): each function of a store compiled on its own and their code put together
#    (kic-units.sh). Every test without import, from its store of step 8, for each target, must exit with its code;
#    ct-post-bad and ct-post-bad-ok are refused (a function whose :post is not shown used as a value of a function type
#    with :post). kic built so from the store of kic.ki compiles kic.ki to the bytes of stage 3, and built once more
#    nothing is compiled again
res=$(for f in $(grep -L -e "^(import" -e "^; kic-only" examples/kic-tests/*.ki); do n=$(basename "$f" .ki); for t in $targets; do awk -v n="$n" -v t=$t '$2 == n { print n, $1, t }' examples/kic-tests/expected.txt; done; done |
  par 3 'd=$out/t/store-$1
    case $1 in arg|fs-*|name-later|flt-lit[0-9]) echo built; exit 0;; esac
    if ! o=$(sh examples/kic-units.sh "$out/kic1" $3 "$d" "$d.u-$3" 2>&1); then
      case $1 in ct-post-bad|ct-post-bad-ok) if echo "$o" | grep -q "cannot be a value of a function type with :post"; then echo built; else echo "NOT REFUSED (units, $3): $1"; fi;; *) echo "UNITS ($3): $1: $(echo "$o" | tail -1)";; esac; exit 0; fi
    "$d.u-$3" > /dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo built; else echo "FROM UNITS ($3): $1 => $got, expected $2"; fi')
built=$(echo "$res" | grep -c '^built$' || true); notb=$(echo "$res" | grep -cv '^built$' || true)
echo "$res" | grep -v '^built$' || true
[ "$notb" = 0 ] || { echo "units: $built tests built from their units, $notb not"; exit 1; }
[ "$store_ok" = 1 ] && for t in $targets; do
  rm -rf "$out/store/code/$t"
  sh examples/kic-units.sh "$out/kic1" $t "$out/store" "$out/kic-units-$t"
  "$out/kic-units-$t" $t compiler/kic.ki "$out/s3-units-$t"
  if ! cmp -s "$out/s3-units-$t" "$out/s3-$t"; then echo "kic built from units compiles kic.ki to other bytes ($t)"; exit 1; fi
done
if [ "$store_ok" = 1 ]; then
again=$(sh -x examples/kic-units.sh "$out/kic1" x86_64 "$out/store" "$out/kic-units-again" 2>&1 | grep -c ' unit$' || true)
cmp -s "$out/kic-units-again" "$out/kic-units-x86_64" || { echo "kic built again from its units differs"; exit 1; }
[ "$again" = 0 ] || { echo "built again, $again units were compiled again"; exit 1; }
done_ "units: $built tests built from their units, kic built so for each target as stage 3, $(ls "$out/store/code/x86_64" | wc -l) units, none compiled again"
else done_ "units: $built tests built from their units"; fi

# 9b. Libraries: each test without import split into a library (every form but main) and a program (main); the
#    library compiled once (kic TARGET LIB OUT lib), the program against it (kic TARGET SOURCE OUT with LIB), for
#    each target; it must exit with its code. ct-post-bad and ct-post-bad-ok are refused, as for units. A library of
#    two forms or more and no macro is a library on a library: its first half alone, then the rest on it (kic TARGET
#    SOURCE OUT lib with LIB)
res=$(for f in $(grep -L -e "^(import" -e "^; kic-only" examples/kic-tests/*.ki); do n=$(basename "$f" .ki); for t in $targets; do awk -v n="$n" -v t=$t '$2 == n { print n, $1, t }' examples/kic-tests/expected.txt; done; done |
  par 3 'd=$out/t/kl-$1-$3
    case $1 in arg|fs-*|name-later|flt-lit[0-9]) echo built; exit 0;; esac
    : > "$d.lib.ki"; : > "$d.main.ki"
    awk -v L="$d.lib.ki" -v P="$d.main.ki" '"'"'/^\(/ { m = ($0 ~ /^\((publish \()?defn (kic-)?main( |$)/) } { print > (m ? P : L) }'"'"' examples/kic-tests/$1.ki
    h=$(($(grep -c "^(" "$d.lib.ki") / 2)); if grep -q defmacro "$d.lib.ki"; then h=0; fi
    if [ $h -ge 1 ]; then
      awk -v h=$h -v A="$d.l1.ki" -v B="$d.l2.ki" '"'"'/^\(/ { c++ } { print > (c <= h ? A : B) }'"'"' "$d.lib.ki"
      if ! o=$("$out/kic1" $3 "$d.l1.ki" "$d.kil1" lib 2>&1); then echo "LIBRARY ($3): $1: $(echo "$o" | tail -1)"; exit 0; fi
      if ! o=$("$out/kic1" $3 "$d.l2.ki" "$d.kil" lib with "$d.kil1" 2>&1); then echo "LIBRARY ON A LIBRARY ($3): $1: $(echo "$o" | tail -1)"; exit 0; fi
    elif ! o=$("$out/kic1" $3 "$d.lib.ki" "$d.kil" lib 2>&1); then echo "LIBRARY ($3): $1: $(echo "$o" | tail -1)"; exit 0; fi
    if ! o=$("$out/kic1" $3 "$d.main.ki" "$d.p" with "$d.kil" 2>&1); then
      case $1 in ct-post-bad|ct-post-bad-ok) if echo "$o" | grep -q "cannot be a value of a function type with :post"; then echo built; else echo "NOT REFUSED (with, $3): $1"; fi;; *) echo "WITH ($3): $1: $(echo "$o" | tail -1)";; esac; exit 0; fi
    "$d.p" > /dev/null 2>&1; got=$?; if [ "$got" = "$2" ]; then echo built; else echo "WITH A LIBRARY ($3): $1 => $got, expected $2"; fi')
built=$(echo "$res" | grep -c '^built$' || true); notb=$(echo "$res" | grep -cv '^built$' || true)
echo "$res" | grep -v '^built$' || true
[ "$notb" = 0 ] || { echo "libraries: $built tests built against a library, $notb not"; exit 1; }
done_ "libraries: $built tests built against a library of the rest of them (a library on a library)"

fi

# 10. Names: with names, the program is the same bytes up to its end, then an ELF symbol table that readelf reads, for
#    each target; and it runs as before
for t in $targets; do
  "$out/kic1" $t examples/kic-tests/lib-float.ki "$out/t/names-$t" names > /dev/null
  "$out/kic1" $t examples/kic-tests/lib-float.ki "$out/t/plain-$t"
  n=$(stat -c %s "$out/t/plain-$t")
  head -c "$n" "$out/t/names-$t" | tail -c +65 | cmp -s - "$out/t/plain-$t" -i 0:64 || { echo "names ($t): the code differs"; exit 1; }
  readelf -s "$out/t/names-$t" | grep -q ' float-exp$' || { echo "names ($t): no symbol float-exp"; exit 1; }
  readelf -s "$out/t/names-$t" | grep -q ' float-pow2.chk$' || { echo "names ($t): no symbol float-pow2.chk"; exit 1; }
  got=0; "$out/t/names-$t" || got=$?; [ "$got" = 7 ] || { echo "names ($t): exit $got"; exit 1; }
done
done_ "names: the functions of a program in its ELF file for each target, its code as without them"

# 11. kis: its tests (kis-test.sh), and conformance: each conformance/NAME.ki run by kis on a store of its own must print
#    what NAME.expected has (the Rust implementation wrote them), or NAME.kic.expected where kic differs: the prover of
#    kic does not know products (09-prove-products)
done_ "$(sh examples/kis-test.sh "$out/kic1" | tail -1)"
bad=0
for f in conformance/*.ki; do
  e=${f%.ki}.kic.expected; [ -f "$e" ] || e=${f%.ki}.expected
  rm -rf "$out/conf"; "$out/kis" -s "$out/conf" < "$f" > "$out/conf.txt" 2>&1 || true
  cmp -s "$out/conf.txt" "$e" || { bad=$((bad + 1)); echo "CONFORMANCE: $f"; diff "$e" "$out/conf.txt" | head -6; }
done
[ "$bad" = 0 ] || exit 1
done_ "conformance: $(ls conformance/*.ki | wc -l) scripts as expected"
echo "all: $(($(date +%s) - t0)) s"
