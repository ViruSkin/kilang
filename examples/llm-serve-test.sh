#!/bin/sh
# llm-serve (examples/llm-serve.ki), the API of OpenAI's chat completions in Ki with its echo model: build it with kic,
# ask it with curl and with Python's urllib (a client as the openai package is: JSON in, JSON or events out), and
# compare with what is expected. Run sh examples/build-kic.sh first.
#   sh examples/llm-serve-test.sh [PORT]
set -e
cd "$(dirname "$0")/.."
out=target/llm-serve && rm -rf "$out" && mkdir -p "$out" .pids
port=${1:-18651}
case "$(uname -m)" in x86_64) t=x86_64;; aarch64) t=arm64;; riscv64) t=riscv64;; *) t=x86_64;; esac
KI_LIB=lib target/kic/kic1 $t examples/llm-serve.ki "$out/llm-serve"
python3 -c 'import json; print(json.dumps({"messages": [{"role": "user", "content": " ".join("w%d" % i for i in range(300000))}], "max_tokens": 3}))' > "$out/big.json"
head -c 5000000 /dev/zero | tr '\0' x | sed 's/^/{"messages":[{"role":"user","content":"/; s/$/"}]}/' > "$out/huge.json"
bad=0; n=0
# check NAME WANT CURL-ARGS...: curl's "status type" and the body (with the volatile id cut out) are WANT
check() {
  name=$1; want=$2; shift 2
  got=$(curl -s -o "$out/body" -w '%{http_code} %{content_type} ' -m 10 "$@" || echo "curl failed")
  got="$got$(sed 's/chatcmpl-ki-[0-9]*/ID/g' "$out/body" | tr '\n' '~')"
  n=$((n + 1))
  if [ "$got" != "$want" ]; then echo "FAIL: $name: got '$got', want '$want'"; bad=$((bad + 1)); fi
}
"$out/llm-serve" $port 11 2>"$out/log" &
pid=$!
printf '%s\n%s\n%s\n' "$pid" "$out/llm-serve $port 11" "$(date -Is)" > .pids/llm-serve-test.pid
sleep 0.3
u=http://127.0.0.1:$port
check health '200 application/json {"status":"ok"}' $u/health
check models '200 application/json {"object":"list","data":[{"id":"ki-echo","object":"model","created":0,"owned_by":"ki"}]}' $u/v1/models
check chat '200 application/json {"id":"ID","object":"chat.completion","created":0,"model":"m1","choices":[{"index":0,"message":{"role":"assistant","content":"Привет, \"мир\" ?"},"finish_reason":"stop"}],"usage":{"prompt_tokens":4,"completion_tokens":3,"total_tokens":7}}' \
  $u/v1/chat/completions -H 'Content-Type: application/json' -d '{"model":"m1","messages":[{"role":"system","content":"x"},{"role":"user","content":"Привет, \"мир\"\n ?"}]}'
check stream '200 text/event-stream data: {"id":"ID","object":"chat.completion.chunk","created":0,"model":"ki-echo","choices":[{"index":0,"delta":{"role":"assistant","content":""},"finish_reason":null}]}~~data: {"id":"ID","object":"chat.completion.chunk","created":0,"model":"ki-echo","choices":[{"index":0,"delta":{"content":"one"},"finish_reason":null}]}~~data: {"id":"ID","object":"chat.completion.chunk","created":0,"model":"ki-echo","choices":[{"index":0,"delta":{"content":" two"},"finish_reason":null}]}~~data: {"id":"ID","object":"chat.completion.chunk","created":0,"model":"ki-echo","choices":[{"index":0,"delta":{},"finish_reason":"length"}]}~~data: [DONE]~~' \
  $u/v1/chat/completions -d '{"messages":[{"role":"user","content":[{"type":"text","text":"one two three"}]}],"stream":true,"max_tokens":2}'
check empty '400 application/json {"error":{"message":"messages: a list of at least one message is wanted","type":"invalid_request_error","code":null}}' $u/v1/chat/completions -d '{"messages":[]}'
check missing '404 application/json {"error":{"message":"no such path: /v1/chat/completions, /v1/models and /health are here","type":"not_found_error","code":null}}' $u/v1/nope
check get-chat '405 application/json {"error":{"message":"POST /v1/chat/completions","type":"invalid_request_error","code":null}}' $u/v1/chat/completions
check big '200 application/json {"id":"ID","object":"chat.completion","created":0,"model":"ki-echo","choices":[{"index":0,"message":{"role":"assistant","content":"w0 w1 w2"},"finish_reason":"length"}],"usage":{"prompt_tokens":300000,"completion_tokens":3,"total_tokens":300003}}' \
  $u/v1/chat/completions -d @"$out/big.json"
check huge '413 application/json {"error":{"message":"the body is larger than 4 MiB","type":"invalid_request_error","code":null}}' $u/v1/chat/completions -d @"$out/huge.json"
# as a client of the API reads it: the whole answer, then the pieces of a stream put together
got=$(python3 -I - $u <<'EOF'
import json, sys, urllib.request
u = sys.argv[1] + "/v1/chat/completions"
def ask(body):
    return urllib.request.urlopen(urllib.request.Request(u, data=json.dumps(body).encode(), headers={"Content-Type": "application/json"}), timeout=10)
d = json.load(ask({"messages": [{"role": "user", "content": "a b c d e"}], "max_completion_tokens": 3}))
c = d["choices"][0]
text = ""
for line in ask({"messages": [{"role": "user", "content": "x y \u00e9 \U0001F600"}], "stream": True}):
    line = line.decode().strip()
    if line.startswith("data: ") and line != "data: [DONE]":
        text += json.loads(line[6:])["choices"][0]["delta"].get("content", "")
print(c["message"]["content"], c["finish_reason"], d["usage"]["total_tokens"], text == "x y \u00e9 \U0001F600")
EOF
) || got="python failed"
n=$((n + 1))
if [ "$got" != "a b c length 8 True" ]; then echo "FAIL: python: got '$got'"; bad=$((bad + 1)); fi
n=$((n + 1))
if wait $pid; then :; else echo "FAIL: the server ended with $?"; bad=$((bad + 1)); fi
rm -f .pids/llm-serve-test.pid
if [ "$(wc -l < "$out/log")" != 12 ]; then echo "FAIL: the log has $(wc -l < "$out/log") lines"; bad=$((bad + 1)); fi
echo "llm-serve: $((n - bad)) of $n as expected"
[ "$bad" = 0 ]
