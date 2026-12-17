# kic — the Ki compiler written in Ki

`examples/kic.ki` is a compiler for Ki written in Ki. The Rust implementation (`src/`) builds the first
`kic`; from then on `kic` compiles itself.

~~~sh
sh examples/build-kic.sh      # build, run the tests, self-compile (stages 2, 3, 4 must be identical)
~~~

## What it does

- Reads one source file of `(publish …)` forms and writes an ELF executable for Linux on **AArch64**,
  **RISC-V (RV64)** or **x86-64**: `kic1 arm64 prog.ki out`, `kic1 riscv64 prog.ki out`, `kic1 x86_64 prog.ki out`.
  Programs for another machine run under qemu-user. kic writes AArch64 code; for x86-64 it translates each
  instruction as it is written (the functions `x…` before `emit4`), floats with SSE2.
- Checks the same language as the Rust implementation: types, effects, linearity, regions, generics,
  structs and enums, `match`, errors (`raise`, `try`/`catch`), function values, macros, and the conditions
  `:pre`, `:post`, `:dec`, `:inv`, `defspec`, `deflemma`. On an error it prints one report in the same form as
  the Rust implementation and stops at the first error.
- Proves what it can (bounds, overflow, conditions, lemmas) and keeps run-time checks for the rest.
- I/O is eight external functions `os-*` (Linux system calls): arguments, open, read, write, close, exit,
  put a byte.

## Tests

- `examples/kic-tests/*.ki` — programs that must build and run; the exit code is in `expected.txt`.
- `examples/kic-tests/diag/*.ki` — programs that must be refused; the report is in `*.expected`.
- `node examples/kic-fuzz.mjs` — random programs and mutants of `kic.ki`: every mutant must be noticed by a
  test, and on every random program `kic` and the Rust implementation must agree.
- `node examples/kic-spoil.mjs` — spoiled test programs: the two implementations must refuse them alike.

## Limits

`kic` compiles a whole program at once into fixed tables:

| What | Limit |
|---|---|
| functions of a program | 1024 |
| copies of generic functions (one per choice of types) | 256 |
| distinct function types | 20 |
| source text | 2 MiB |
| emitted code | 2 MiB |
| loops per pass | 800 |
| parameters of a function | 8 |

Past a limit it reports `E-LIMIT` "the program is too large for a limit of kic". Compiling one definition at a
time against a store, so that a program can grow without these limits, is planned (SPEC.md, section 12).

## Known differences from the Rust implementation

Both refuse the same programs with the same code, except:

- **Order of two errors.** When a program has two errors, the two implementations may report a different one
  first (their passes are ordered differently): macro names before macro bodies, function conditions before
  lemmas, names before types in conditions.
- **Arrays of borrows of arrays** whose elements are not `u8` or `u64` (`(arr (& r (arr u32)))`): Rust accepts,
  `kic` has no representation for them. Arrays of arrays in code are refused by `kic` (`E-TYPE`).
- **Warnings** (`W-…`) of the Rust implementation are not given by `kic`.
- **Store operations** other than `publish` (`get`, `replace`, `run`, `prove`, …) exist only in the Rust
  implementation; `kic` reports `E-OP-UNKNOWN`.
- A macro used where a `let` binds a name: Rust expands it there, `kic` does not.
