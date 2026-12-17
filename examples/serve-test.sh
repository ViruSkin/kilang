#!/bin/sh
# serve (examples/serve.ki), a small web server in Ki: build it with kic and with the Rust implementation, serve a
# directory with each, ask it with curl, and compare with what is expected. Run sh examples/build-kic.sh first.
#   sh examples/serve-test.sh [PORT]
set -e
cd "$(dirname "$0")/.."
out=target/serve && rm -rf "$out" && mkdir -p "$out/www/sub" .pids
port=${1:-18631}
case "$(uname -m)" in x86_64) t=x86_64;; aarch64) t=arm64;; riscv64) t=riscv64;; *) t=x86_64;; esac
target/kic/kic1 $t examples/serve.ki "$out/serve-kic"
target/debug/ki build examples/serve.ki -o "$out/serve-rust" >/dev/null
printf '<p>hello</p>\n' > "$out/www/index.html"
printf 'some text\n' > "$out/www/a.txt"
printf '{"k": 1}\n' > "$out/www/sub/b.json"
printf 'with a space\n' > "$out/www/space name.txt"
head -c 1048576 /dev/urandom > "$out/www/big.bin"
bad=0; n=0
# check NAME WANT CURL-ARGS...: curl's "status bytes type" (or the error) is WANT
check() {
  name=$1; want=$2; shift 2
  got=$(curl -s -o "$out/body" -w '%{http_code} %{size_download} %{content_type}' --path-as-is -m 5 "$@" || echo "curl failed")
  n=$((n + 1))
  if [ "$got" != "$want" ]; then echo "FAIL ($kind): $name: got '$got', want '$want'"; bad=$((bad + 1)); fi
}
for kind in kic rust; do
  p=$((port + ${#kind}))
  "$out/serve-$kind" $p "$out/www" 13 2>"$out/log-$kind" &
  pid=$!
  printf '%s\n%s\n%s\n' "$pid" "$out/serve-$kind $p $out/www 13" "$(date -Is)" > .pids/serve-test-$kind.pid
  sleep 0.3
  u=http://127.0.0.1:$p
  check index "200 13 text/html; charset=utf-8" $u/
  check text "200 10 text/plain; charset=utf-8" $u/a.txt
  check json "200 9 application/json" $u/sub/b.json
  check space "200 13 text/plain; charset=utf-8" "$u/space%20name.txt"
  check missing "404 14 text/plain; charset=utf-8" $u/nope.txt
  check dir-no-index "404 14 text/plain; charset=utf-8" $u/sub/
  check dotdot "400 16 text/plain; charset=utf-8" $u/../etc/passwd
  check dotdot-encoded "400 16 text/plain; charset=utf-8" "$u/%2e%2e/etc/passwd"
  check post "405 23 text/plain; charset=utf-8" -X POST $u/a.txt
  check head "200 0 text/plain; charset=utf-8" -I $u/a.txt
  check query "200 10 text/plain; charset=utf-8" "$u/a.txt?x=1"
  # the client goes away in the middle of the answer: the server goes on with the next request
  curl -s -m 5 $u/big.bin | head -c 100 > /dev/null || true
  check big "200 1048576 application/octet-stream" $u/big.bin
  n=$((n + 1))
  if ! cmp -s "$out/body" "$out/www/big.bin"; then echo "FAIL ($kind): big: the body differs"; bad=$((bad + 1)); fi
  n=$((n + 1))
  if wait $pid; then :; else echo "FAIL ($kind): the server ended with $?"; bad=$((bad + 1)); fi
  rm -f .pids/serve-test-$kind.pid
  if [ "$(wc -l < "$out/log-$kind")" != 14 ]; then echo "FAIL ($kind): the log has $(wc -l < "$out/log-$kind") lines"; bad=$((bad + 1)); fi
done
echo "serve: $((n - bad)) of $n as expected"
[ "$bad" = 0 ]
