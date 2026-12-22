#!/bin/sh
# kis on its tests: each examples/kis-tests/NAME.ki is run on a store that NAME-setup.ki made (or, for
# examples/kis-tests/queries, conformance/01-examples.ki); what it prints, its exit code and the names of the store
# after must be as NAME.expected has them (first written from the Rust implementation, which gave the same). Then
# queries on the store of kic.ki (target/kic/store, from build-kic.sh), which must answer without an error.
#   sh examples/kis-test.sh [KIC [bless]]   KIC: a kic that runs here (target/kic/kic1); bless: write the NAME.expected
set -e
cd "$(dirname "$0")/.."
kic=${1:-target/kic/kic1}
bless=${2:-}
export KIC="$(realpath "$kic")"   # kis runs kic to check and hash
out=target/kis; rm -rf "$out"; mkdir -p "$out"
"$kic" x86_64 compiler/kis.ki "$out/kis"
bad=0; n=0
for t in examples/kis-tests/*.ki; do
  case $t in *-setup.ki) continue;; esac
  b=$(basename "$t" .ki); setup=examples/kis-tests/$b-setup.ki; [ -f "$setup" ] || setup=conformance/01-examples.ki
  rm -rf "$out/k"; "$out/kis" -s "$out/k" < "$setup" > /dev/null
  k=0; "$out/kis" -s "$out/k" < "$t" > "$out/$b.k" || k=$?
  { echo "(exit $k)"; cat "$out/k/names"; } >> "$out/$b.k"
  n=$((n + 1))
  if [ "$bless" = bless ]; then cp "$out/$b.k" "examples/kis-tests/$b.expected"; continue; fi
  if ! cmp -s "examples/kis-tests/$b.expected" "$out/$b.k"; then
    bad=$((bad + 1)); echo "DIFFERS: $t"; diff "examples/kis-tests/$b.expected" "$out/$b.k" | head -10
  fi
done
if [ -d target/kic/store ]; then
  for q in '(names)' '(find (borrow! ks ksq (emit4 ksq _)))' '(get (@ kic-main :body) :depth 3)' '(sig prim)' '(deps kic-main)' '(dependents emit4)' '(get kic-main)'; do
    n=$((n + 1))
    if ! "$out/kis" -s target/kic/store "$q" > "$out/q.k" || grep -q -E '^\(rejected|:code E-' "$out/q.k" || [ ! -s "$out/q.k" ]; then
      bad=$((bad + 1)); echo "ON THE STORE OF kic.ki: $q"; head -5 "$out/q.k"
    fi
  done
fi
echo "kis: $((n - bad)) of $n as expected"
[ "$bad" = 0 ]
