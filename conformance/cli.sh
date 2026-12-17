#!/bin/sh
# The commands ki run, ki build, ki check: exit codes, output, and the same behaviour of a built program.
#   sh conformance/cli.sh [path/to/ki]
cd "$(dirname "$0")/.."
KI=${1:-target/debug/ki}
KI=$(cd "$(dirname "$KI")" && pwd)/$(basename "$KI")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
# expect NAME CODE OUTPUT: ki run and the built program both exit with CODE and print OUTPUT on stdout
expect() {
  out=$("$KI" run conformance/cli/$1 2>/dev/null); code=$?
  [ "$code" = "$2" ] && [ "$out" = "$3" ] || { echo "FAIL run $1: exit $code, output '$out' (want $2, '$3')"; fail=1; }
  if "$KI" build conformance/cli/$1 -o "$tmp/b" >/dev/null 2>&1; then
    out=$("$tmp/b" 2>/dev/null); code=$?
    [ "$code" = "$2" ] && [ "$out" = "$3" ] || { echo "FAIL build $1: exit $code, output '$out' (want $2, '$3')"; fail=1; }
  elif [ "$4" != "refused" ]; then echo "FAIL build $1: not built"; fail=1; fi
  rm -f "$tmp/b"
}
expect ret7.ki 7 ""
expect neg.ki 255 ""
expect unit.ki 0 "42"
expect abort.ki 3 ""
expect raise.ki 1 ""
expect nomain.ki 1 "(returned 1)" refused
expect parse.ki 1 "" refused
expect param.ki 1 "" refused
expect io.ki 9 "hello
-5
1
AAA"
out=$("$KI" run examples/echo.ki one "two three" 2>&1)
[ "$out" = "one
two three" ] || { echo "FAIL echo: '$out'"; fail=1; }
"$KI" build examples/echo.ki -o "$tmp/echo" && out=$("$tmp/echo" x y) && [ "$out" = "x
y" ] || { echo "FAIL echo built: '$out'"; fail=1; }
"$KI" check examples/echo.ki || { echo "FAIL check echo"; fail=1; }
[ $fail = 0 ] && echo "cli: ok" || { echo "cli: failed"; exit 1; }
