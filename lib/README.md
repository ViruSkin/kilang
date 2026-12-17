# lib — modules for Ki programs

A program takes a module with `(import NAME ...)` (SPEC.md, "Modules"): `lib/NAME.ki` is looked for in the
directory of the program and in each directory above it. Each module says at its top how to use it; every
definition in it is named with the module's name in front.

| Module | What it has |
|---|---|
| `buf` | `buf`: bytes written to a file descriptor through a buffer — `buf-put`, `buf-str`, `buf-bytes`, `buf-repeat`, `buf-flush` |
| `fmt` | numbers as text into a `buf` — `fmt-u64`, `fmt-i64`, `fmt-pad`, `fmt-hex`; and back — `fmt-parse-u64`, `fmt-parse-i64` (raise `fmt-bad`), `fmt-digits-end` |
| `bytes` | ranges of arrays of bytes — `bytes-eq`, `bytes-eq-str`, `bytes-find`, `bytes-skip-space`, `bytes-hash` (FNV-1a), `bytes-copy`, `bytes-line`, `bytes-line-start`, and the classes `bytes-is-digit`, `bytes-is-space`, `bytes-is-alpha`, `bytes-lower` |
| `vec` | arrays that grow: `vec` (numbers) and `bvec` (bytes) — `vec-push`, `vec-pop`, `vec-get`, `vec-set`, `vec-reserve`, `bvec-push`, `bvec-str`, `bvec-read` (a whole file), `-len`, `-clear` |
| `map` | `map`: a table from keys (bytes) to numbers — `map-set` (grows), `map-put` (fixed size, raises `map-full`), `map-get`, `map-has`, `map-count`, `map-clear`, `map-grow` |

Tests: `examples/kic-tests/lib-*.ki`, run by `sh examples/build-kic.sh` with `kic` on all three targets and
checked by the Rust implementation. `examples/kj.ki` uses `buf`, `fmt`, `bytes` and `vec`.

A `vec` grows: when full, it takes an array twice as large in its region (SPEC.md, "Replacing an array field"); the
old one stays until the region ends. A `map` grows the same way with `map-set`;
with `map-put` it holds at most 3/4 of its places. A `buf` writes out when its array is full.
