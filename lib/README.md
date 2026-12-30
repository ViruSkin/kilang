# lib — modules for Ki programs

A program takes a module with `(import NAME ...)` (SPEC.md, "Modules"): `lib/NAME.ki` is looked for in the
directory of the program and in each directory above it. Each module says at its top how to use it; every
definition in it is named with the module's name in front.

| Module | What it has |
|---|---|
| `linux` | the calls of Linux as ordinary functions, all through `os-call` — files `os-open`, `os-read`, `os-write`, `os-close`, `os-size`, `os-rm`, `os-dents`; `os-clock`, `os-time`, `os-nap`; sockets `os-sock`, `os-serve`, `os-dial`, `os-take`; `os-arg`, `os-argc`, `os-spawn`, `os-exec`, `os-exit`; the language itself knows no system, and the modules below stand on this one |
| `linux-start`, `virt-start`, `rpi4-start`, `sifive-start`, `efi-start`, `bare-start` | not to be imported: what a program for a system begins with and may ask of it, as machine code; one file for each system, the last what those with no operating system have in common (docs/kic.md) |
| `buf` | `buf`: bytes written to a file descriptor through a buffer — `buf-put`, `buf-str`, `buf-bytes`, `buf-repeat`, `buf-flush` |
| `fmt` | numbers as text into a `buf` — `fmt-u64`, `fmt-i64`, `fmt-pad`, `fmt-hex`; and back — `fmt-parse-u64`, `fmt-parse-i64` (raise `fmt-bad`), `fmt-digits-end` |
| `text` | UTF-8 text — put together on a `bvec`: `text-new`, `text-add`, `text-add-u64`, `text-add-i64`, `text-add-pad`, `text-add-char`, `text-add-f64`, `text-add-sci`, `text-add-part`, `text-done` (a string); `text-f64` (a number with a point read); `text-out` (to stdout); parts: `text-part`, `text-word`, `text-word-end`, `text-line-end`, `text-find`, `text-is-at`, `text-eq`, `text-less`; characters: `text-char`, `text-next`, `text-chars`, `text-upper`, `text-lower`; `text-u64`, `text-i64` |
| `strs` | for lists of strings, `(list (& r str))` — `strs-split` (at a byte: lines, fields), `strs-words`, `strs-join`, `strs-sort`, `strs-find`, `strs-new` |
| `list` | `(list T)`: a list that grows, of anything that is copied: numbers, strings, structs, borrows — `list-new`, `list-push`, `list-get`, `list-set`, `list-len`, `list-insert`, `list-remove`, `list-clear`, `list-sort` (by a closure `(fn (x y) (< x y))`, or `text-less` for strings), `list-each`, `list-map`, `list-fold`, `list-find`, `list-keep` (with closures) |
| `own-list` | `(own-list T)`: a list on the heap of values that hold an `own` (trees, lists), which are not copied — `own-list-new`, `own-list-push`, `own-list-at` (a borrow), `own-list-swap`, `own-list-take`, `own-list-pop`, `own-list-len`, `own-list-each`; `(drop l)` frees all |
| `dict` | `(dict K V)`: a table that grows, keys and values of anything that is copied — `dict-text` (the keys are strings), `dict-num` (numbers), `dict-new` (any others), `dict-set`, `dict-get` (with a value for a key that is not there), `dict-has`, `dict-remove`, `dict-each`, `dict-change` (`(dict-change d w 0 (fn (n) (+ n 1)))` counts), `dict-len`, `dict-key`, `dict-val`, `dict-clear` |
| `file` | whole files — `file-read`, `file-write`, `file-append`, `file-exists`, `file-remove` (raise `file-fail`), and the arguments of the program: `file-args`, `file-arg`; `file-size`, `file-same` (the same bytes?), `file-fill` |
| `dir` | what is in a directory — `dir-each` (each entry to a closure: name, kind, number), `dir-join` (`a/b`) |
| `dec` | exact decimals, for money: an `i64` that counts the last digit — `dec-parse`, `dec-add`, `dec-div`, `dec-mul` (rounded) |
| `num` | whole numbers — `num-gcd`, `num-lcm`, `num-pow`, `num-pow-mod`, `num-inv-mod`, `num-sqrt`, `num-is-prime` (exact for every `u64`), `num-factor`, `num-choose`, `num-mod`, `num-abs`, `num-min`, `num-max` |
| `math` | for proofs, nothing of it runs — definitions `math-pow`, `math-tri`, `math-squares`, `math-geo`, `math-fact`, `math-divides`, `math-gcd` and proved lemmas on them, on products, quotients and rests: `(use math-pow-add b m n)`, `math-cancel`, `math-div-is`, `math-tri-is`, `math-divides-add`, `math-mod-divides`, `math-gcd-divides`, `math-gcd-greatest` … |
| `nums` | arrays of `f64` as vectors — `nums-of` (from text), `nums-new`, `nums-range`, `nums-copy`, `nums-sum`, `nums-dot`, `nums-norm`, `nums-add`, `nums-mul`, `nums-scale`, `nums-map`, `nums-running`, `nums-most`, `nums-least`, `nums-sort`, `nums-text` |
| `mat` | matrices of `f64` — `mat-of` (from text), `mat-mul`, `mat-add`, `mat-flip`, `mat-solve`, `mat-inverse`, `mat-det`, `mat-fit` (least squares), `mat-eigen` (symmetric), `mat-text` |
| `stat` | statistics — `stat-mean`, `stat-var`, `stat-dev`, `stat-median`, `stat-quantile`, `stat-corr`, `stat-line` (the line through points), `stat-counts` |
| `rand` | random numbers, not for keys — `rand-new` (from a seed), `rand-u64`, `rand-below`, `rand-f64`, `rand-between`, `rand-normal`, `rand-shuffle` |
| `date` | days and times — `date-parse`, `date-make`, `date-parts`, `date-add`, `date-add-months`, `date-weekday`, `date-weekday-name`, `date-now`, `date-add-time` |
| `bytes` | ranges of arrays of bytes — `bytes-eq`, `bytes-eq-str`, `bytes-find`, `bytes-skip-space`, `bytes-hash` (FNV-1a), `bytes-copy`, `bytes-move` (8 at a time), `bytes-line`, `bytes-line-start`, and the classes `bytes-is-digit`, `bytes-is-space`, `bytes-is-alpha`, `bytes-lower` |
| `vec` | arrays that grow: `vec` (numbers) and `bvec` (bytes) — `vec-push`, `vec-pop`, `vec-get`, `vec-set`, `vec-reserve`, `bvec-push`, `bvec-str`, `bvec-read` (a whole file), `-len`, `-clear` |
| `net` | TCP over IPv4 — for a server `net-addr`, `net-listen`, `net-accept`, for a client `net-dial`, `net-dial-in` (so many seconds at most), `net-ip`, `net-at` (raise `net-fail`), `net-limit` (how long a read or write may wait), `net-close` |
| `dns` | the address of a name — `dns-ips`, `dns-dial` (a connection to a name; raise `dns-none`): `/etc/hosts`, then the servers of `/etc/resolv.conf`, over TCP |
| `https` | pages and services of the web — `https-get` (follows redirects), `https-ask` (any method, headers and body), `https-within` (the same in so many seconds at most), `https-open`, `https-head`, `https-read` (an answer in parts, however long; the host may be looked for at another address than its name says), `https-header` (raise `https-fail`); `http://` too |
| `tls` | a safe connection, a client of TLS 1.3 — `tls-dial`, `tls-start` (on a connection there is), `tls-read`, `tls-write`, `tls-close` (raise `tls-fail`); for a server or another way to greet: `tls-state`, `tls-message`, `tls-key`, `tls-send` |
| `cert` | certificates of servers — `cert-roots` (whom this system trusts), `cert-file` (those of a file, PEM or DER), `cert-pem` (of the text of one), `cert-chain` (is it good for this name, and if not, why) |
| `http` | HTTP/1.1 for a server — `http-read` (the head of a request), `http-method-end`, `http-target-end`, `http-header`, `http-value-end`, `http-path` (decoded; `..` refused), the body: `http-length` (Content-Length), `http-read-body`; and the answer: `http-start`, `http-field`, `http-field-num`, `http-type`, `http-end-head` |
| `json` | JSON read where it lies, no tree built — `json-key` (the value of a key of an object), `json-first`, `json-next` (the elements of an array), `json-skip`, `json-str` (a string decoded onto a `bvec`: escapes, `\uXXXX` into UTF-8), `json-u64`, `json-f64`, `json-true`, `json-is`, `json-none` (not there); written into a `buf` — `json-put`, `json-put-str` (with quotes and escapes) |
| `csv` | tables as text, RFC 4180 — `csv-read` (any byte between the cells; quotes), `csv-rows`, `csv-cols`, `csv-cell`, `csv-col` (the column with this head), and to write: `csv-add`, `csv-end` (raise `csv-bad`) |
| `regex` | regular expressions over UTF-8, in time that grows only with the text times the pattern — `regex-new` (raises `regex-bad`), `regex-find`, `regex-from`, `regex-to`, `regex-part` (what a group took), `regex-has`, `regex-all`, `regex-split`, `regex-replace` (with `$1`) |
| `flate` | compression: gzip, zlib and what ZIP has in it — `flate-gzip`, `flate-gunzip`, `flate-gunzip-most` (no more than so many bytes), `flate-zlib`, `flate-unzlib`, `flate-raw`, `flate-unraw` (raise `flate-bad`), the sums `flate-crc32`, `flate-adler32` |
| `base` | bytes as text and back — `base-64`, `base-64-url`, `base-64-read`, `base-hex`, `base-hex-read`, `base-url` (`%XX`), `base-url-read` (raise `base-bad`) |
| `sha` | digests — `sha-256`, `sha-384`, `sha-512`, `sha-1` (only for what asks for it), with a key `sha-hmac-256`, `sha-hmac-512`; keys from a secret `sha-hkdf`; `sha-same` (compares in the same time wherever they differ) |
| `ed25519` | signatures — `ed25519-seed` (a new secret), `ed25519-public`, `ed25519-sign`, `ed25519-check` |
| `pk` | was this signed with that key? RSA and ECDSA (P-256, P-384), as certificates and tokens have them — `pk-check`, `pk-pem` (a public key from a `.pem` file; raises `pk-bad`) |
| `x25519` | a secret two make together in the open — `x25519-public`, `x25519-shared` (raise `x25519-bad`) |
| `aead` | text encrypted and protected with a key: ChaCha20-Poly1305, AES-128-GCM (by the instructions of the processor where it has them) — `aead-seal`, `aead-open` (raises `aead-bad`) |
| `hash` | BLAKE2b-256 — `hash-blake2b` (32 bytes), `hash-text` (the 52 letters of base32 by which the store names a definition) |
| `float` | numbers with a point — the externs `f64-bits`, `bits-f64`, `f32-bits`, `bits-f32`, `f64-sqrt`, `f32-sqrt`, `f64-fma`, `f32-fma`; `float-exp`, `float-log`, `float-sin`, `float-cos`, `float-pow`, `float-floor`, `float-ceil`, `float-trunc`, `float-round`, `float-abs`, `float-min`, `float-max`, `float-is-nan`, `float-is-inf`, the halves: `float-of-f16`, `float-to-f16`, `float-of-bf16`, `float-to-bf16`; numbers kept as bytes (little-endian): `float-le`, `float-f32-at`, `float-f64-at`, `float-f16-at`, `float-bf16-at`, `float-take` (a whole array of f32 from f32, f16 or bf16 bytes, a copy; f32 bytes can also be seen in place with `(slice-as f32 …)`) |
| `sort` | heapsort in place — `sort-u64`, `sort-f32` (ascending), `sort-by-f32` (indexes by descending keys, for top-k), `sort-iota` |
| `map` | `map`: a table from keys (bytes) to numbers — `map-set` (grows), `map-put` (fixed size, raises `map-full`), `map-get`, `map-has`, `map-count`, `map-clear`, `map-grow` |
| `live` | values that live longer than the program and are worked on where they lie, all or nothing (`kic` only): `(with-live T "path" x body)`, `live-put`, `live-read`, `live-as`; the types are those of `deflive` |
| `kept` | values that live longer than the program (`kic` only): `deflive` declares a type, `(with-kept T "path" b body)` works on the value kept there, `kept-put` puts one there, `kept-as` turns one of an older type into one of the new |

`examples/kj.ki` uses `buf`, `fmt`, `bytes` and `vec`; `examples/serve.ki` uses `net` and `http` too, `examples/get.ki` `https`, `examples/llm-serve.ki` (the API of OpenAI's chat completions for a language model) `json` as well.

A `vec` grows: when full, its array becomes twice as large with `grow!` (SPEC.md, "Growing an array field"): in place
when nothing was allocated after it, else as a copy, and then the old one stays until the region ends. A `map` grows the same way with `map-set`;
with `map-put` it holds at most 3/4 of its places. A `buf` writes out when its array is full.
