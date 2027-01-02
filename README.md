# Ki

Ki is a Lisp-style language for programs written by AI agents and read by people. Every definition is
checked before it is accepted — types, effects, linearity, regions, and optional proofs — and the checker's
reports are trees with ready-made edits, so an agent can fix its own code. Definitions live in a
content-addressed store and are changed by operations on the tree.

- **[SPEC.md](SPEC.md)** — the language. To start writing programs, section 0 "Quick reference" is enough.
- **[docs/kic.md](docs/kic.md)** — `kic`, the compiler for Ki written in Ki (AArch64, RISC-V and x86-64, self-hosting).
- **[docs/kis.md](docs/kis.md)** — `kis`, the store and its operations written in Ki.
- **[docs/trust.md](docs/trust.md)** — what a program built by `kic` guarantees, what it takes on trust, and the known holes.

Ki is meant both for ordinary programs (a server, a command-line utility on Linux) and for programs on
bare metal; its main intended use is an agent operating system, a separate project built on top of it
(SPEC.md, "Purpose").

Version 0.105.0 — an early draft: the language and both implementations work, but much is
still missing (SPEC.md, section 12).

## Implementation

| Directory | What is in it |
|---|---|
| `compiler/` | `kic.ki` and `kis.ki`: the compiler and the store, in Ki |
| `lib/` | the library modules |
| `examples/` | example programs; also the build script |
| `docs/` | how `kic` and `kis` work, and what is taken on trust |
| `proof/` | in Lean: what a core of Ki means, a checker of it, and the proof that a check it lets be left out never fails; `ki-check` reads a program and the list of the checks `kic` left out, and confirms all of those in `kic` itself; `ki-check code` compares the machine code of a program with its source, and confirms all of `kic` and `kis` (building it needs Lean 4) |
| `bin/` | the seed `kic` is first built from |
| `old/rust/` | the first implementation, in Rust, frozen at 0.7 |

Ki is written in Ki: **`compiler/kic.ki`** is the compiler (it checks, proves, hashes and writes machine code
and ELF files by itself) and **`compiler/kis.ki`** keeps the store and runs the operations on it, calling `kic` to
check and hash. The language grows there. `kic` is built from a seed (`bin/kic-seed-x86_64.xz`, `kic` as it built
itself) and then rebuilds itself; `sh examples/build.sh` builds both in seconds with no other compiler, runs no tests, and has
`ki-check`, if it is there, confirm that the machine code of each function does what its source says.

The first implementation is in **`old/rust/`, in Rust** (the `ki` command): the store, tree editing, type checking,
proof checking and a compiler on Cranelift (JIT and object files). It is frozen at 0.7: what is new since then is
in `kic` only.

| Module (`old/rust/src/*.rs`) | What it does |
|---|---|
| `tree` | S-expressions: reading, printing, paths to nodes |
| `schema` | form schemas; a tree that violates a schema does not enter the store |
| `scope` | the structure of name binding (needed for hashes and `rename`) |
| `store` | the content-hash store and the namespace |
| `check` | checking of types, effects, linearity and regions; diagnostics with ready edits |
| `ops` | tree editing operations and queries |
| `verify.rs` | proof obligations, solver, certificate checking: `prove` |
| `compile.rs` | code generation: `run`, `build`, `ir` |
| `runtime/ki_rt.c` | runtime for built object files (regions, `ki_abort`, file `extern`s from the examples) |

## Install

Download `kic` and `kis` for Linux x86-64 from [Releases](https://github.com/ViruSkin/kilang/releases) and put
them on your `PATH`:

~~~sh
curl -L https://github.com/ViruSkin/kilang/releases/download/v0.105.0/ki-0.105.0-x86_64-linux.tar.gz | tar xz
install -m 755 ki-0.105.0-x86_64-linux/{kic,kis,ki-check} ~/.local/bin/
mkdir -p ~/.local/lib/ki && cp ki-0.105.0-x86_64-linux/lib/*.ki ~/.local/lib/ki/
kic x86_64 examples/echo.ki echo    # a Linux executable, with no other tools (docs/kic.md)
kis -s mystore '(publish (defn twice :in ((x u64)) :out (r u64) :eff () :body (* x 2)))'   # docs/kis.md
~~~

`kic` and `kis` are as `kic` built them itself for x86-64. The Rust `ki` (frozen at 0.7) is in the
[v0.7.0 release](https://github.com/ViruSkin/kilang/releases/tag/v0.7.0).

`ki build` also needs a C compiler (`cc`) to link. From source (any platform Cranelift supports, with Rust
installed): `cargo install --git https://github.com/ViruSkin/kilang`.

## For AI agents

`skills/ki/SKILL.md` is a skill in the Agent Skills format: how to write, check, run and prove a Ki program, and the
rules that cause most rejections. Copy the folder `skills/ki` into your tool's folder of skills (for Claude Code,
`~/.claude/skills/` or a project's `.claude/skills/`), or give the file to the model.

## Running

~~~sh
kic run examples/echo.ki hello world    # check the file, run its main; the exit code is main's result
kic x86_64 prog.ki prog again              # build a file; the next time only what changed is compiled
kic x86_64 examples/echo.ki echo        # an executable (also arm64, riscv64)
kic check examples/echo.ki              # only check
~~~

~~~lisp
; count the words of a file
(import text strs file)
(defn main :in () :out (code u64) :body
  (region g
    (let words (strs-words g (file-read g (file-arg g 1))))
    (let t (text-new g))
    (text-add-u64 t (list-len words))
    (text-add t " words\n")
    (text-out (text-done g t))
    0))
~~~

A program is a file of definitions with a `main` that takes no parameters and returns the exit
code; input and output go through a few external functions (SPEC.md, section 0, "Running"). A file takes
modules with `(import buf fmt)`: `lib/NAME.ki`, found in the directory of the program or one above it, or
`NAME.ki` in a directory of `KI_LIB` (SPEC.md, "Modules"). The modules there — text, lists, files, exact decimals, dates, matrices, statistics, random numbers, proved lemmas on whole numbers, CSV, regular expressions, gzip, HTTPS, a server of TLS 1.3, SHA-2, signatures with Ed25519, RSA and ECDSA, an output buffer, numbers as text,
ranges of bytes, a table, arrays that grow, JSON, data that outlives the program and is changed all or nothing, numbers with a point (exp, log, sin, f16, bf16), sorting, a hash — are
listed in [lib/README.md](lib/README.md); `examples/kj.ki`, a small jq, `examples/serve.ki`, a small web
server, `examples/get.ki`, which fetches a page over HTTPS, and `examples/llm-serve.ki`, a server with the API of OpenAI's chat completions
(`/v1/chat/completions`, streamed or not, `/v1/models`) for a language model written in Ki, with an echo in place of
the model, are written with them.

The compiler knows no system by name: a system or a board is a file of the library (`lib/*-start.ki`), and a new one needs no change of `kic`.
`kic` also makes programs that run with no operating system on the machine `virt` of qemu (`riscv64-virt`,
`arm64-virt`), on the Raspberry Pi 4 (`arm64-rpi4`) and on the HiFive Unleashed (`riscv64-sifive`; both tried in qemu,
not yet on the boards themselves). A function named `interrupt` is called for an interrupt (`hw-irq`); drivers are written in Ki with `device` (`examples/virt/`, docs/kic.md). On `riscv64-virt`
such a program can run code in user mode with its own page table and get back each trap (`hw-user`), and lock
memory until reset (`hw-pmp`), and give user code to its other harts (`hw-start`, `hw-hart`): enough for a kernel
that runs programs as processes on several cores. `x86_64-efi` does the same for a real x86-64 machine or qemu: a
UEFI application with user mode, a timer and up to 8 processors (`examples/x86/`). A library is compiled once
(`kic TARGET LIB OUT lib`) and programs against it (`kic TARGET SOURCE OUT with LIB`), and a library can be put
on a library, one definition at a time (docs/kic.md).

`kis` is a store of definitions that takes operations:

~~~sh
kis -s .ki '(publish (defn inc :in ((x i64)) :out (r i64) :eff () :body (+ x 1)))'
kis -s .ki '(replace (@ inc :body 2) 2)' '(get inc)'
kis -s .ki < ops.ki                     # operations from a file
~~~

The store is a directory (`-s`, default `.ki`): `objects/<hash>` with trees and the file `names`.
Each operation is an S-expression, each answer is an S-expression. The exit code is 1 if at least one
operation is rejected.

From the source tree:

~~~sh
cargo build --manifest-path old/rust/Cargo.toml --target-dir target   # the Rust implementation (0.7)
target/debug/ki -s target/elf-store < examples/elf.ki && target/exit42; echo $?   # Ki writes an ELF; exit code 42
sh examples/build.sh                   # kic and kis from the seed, into target/build; kic must compile itself to the same bytes
~~~

## Operations

Node address: `(@ root step…)`; the root is a name, `#hash` (a unique prefix of 4 or more
characters is enough) or `$` — the definition from the previous answer; a step is a field key (`:body`) or a child
index (0 is the head of the form).

| Edit | |
|---|---|
| `(define tree)` | store a definition; the answer is the hash, status, diagnostics |
| `(publish tree)` | `define` and, if the check passed, binding to its own name |
| `(replace addr tree)`, `(insert addr i tree)`, `(delete addr)` | nodes |
| `(wrap addr template-with-one-_)`, `(unwrap addr i)` | wrap / unwrap |
| `(swap addr addr)`, `(move from to-parent i)` | rearrangements |
| `(set-field root :field tree)` | a field of a definition, inserted in schema order |
| `(rename addr name)` | rename a binder; the hash does not change |
| `(tx :base #h edit…)` | atomic group; `:base` is the expected version of the name |
| `(bind name #h)`, `(unbind name)`, `(retarget old new)` | namespace |

| Query | |
|---|---|
| `(get addr :depth n)`, `(sig root)` | subtree; signature without the body |
| `(check root)` | status and diagnostics |
| `(type-of addr)`, `(ctx addr)` | type of a node; variables in scope with type, universe and ownership state |
| `(deps root)`, `(dependents root)`, `(names)` | dependency graph, names |
| `(find pattern)` | tree search: `_` is any node, `___` is the rest of a list |

| Proofs and compilation (Rust only) | |
|---|---|
| `(prove root)` | generate and discharge proof obligations; the answer is `verified` or `unverified`, counters and one diagnostic per unproved obligation: kind, goal, known facts |
| `(run root arg…)` | compile and call; the answer is `(returned value)` or `(raised type value)`. Arguments are numbers, `true`/`false`, strings |
| `(build root… "file.o")` | object file; functions are exported under their names (`-` → `_`) |
| `(ir root)` | Cranelift intermediate code |

An edit by name retargets the name if the result passed the check; otherwise the name stays on the previous
version, and the draft is available by hash. An edit by hash does not touch names. Only
definitions with status `checked` are compiled.

## What is checked

- types without implicit conversions, literals with a range, exhaustive `match`, parametric polymorphism;
- effects: found by the compiler where a function does not write `:eff`, a checked promise where it does (an undeclared effect is an error, an extra one a warning); `region` removes `alloc`, `try` removes `err`, recursion and a loop without `:dec` give `div`;
- linearity: exactly one use on each path, no use during a borrow, escape through `raise` (`E-LIN-ESCAPE`);
- regions: the result of `region`/`borrow` cannot refer to its own region;
- specifications (`:pre`, `:post`, `:inv`, `:dec`, `defspec`, `deflemma`, `defind`, proof forms) are typed at `check` and proved at `prove`.

## Proofs

`(prove root)` proves: absence of overflows, index bounds, division, `cast`, `:pre`
of calls, `:post`, invariants and decrease of the measure of loops and recursion, `assert`. The decidable fragment is
linear integer arithmetic, equality with functions, boolean structure, `if`; for everything else
the author gives hints with the forms `use`, `unfold`, `assert`, `intro`, `inst`, `witness`, `obtain`
(SPEC.md, section 6). Example 10.1 (`count-byte`) is proved fully: 10 proof obligations.

~~~sh
target/debug/ki -s .ki '(publish (defn inc :in ((x u8)) :out (r u8) :eff () :pre (< x 255) :post (= r (+ x 1)) :body (+ x 1)))' '(prove inc)'
~~~

Only `prove` gives the status `verified`; `check`, `names` and edit results still
show `checked`.

## Compiler

Data layout and the calling convention are in SPEC.md, section 9. In short: scalars in registers,
structs and enums on the stack and by address, errors are a tag in the return value, without stack
unwinding; generic functions are monomorphized; specifications and proofs are erased.

Safety conditions — overflow, array bounds, division by zero, `cast` out of range — the
compiler first tries to prove. A proved check does not enter the code; an unproved one stays
and on violation stops the program (`(aborted :code n :msg "…")`, exit code 3).
`:pre`/`:post` are not checked at run time: a function with `:pre` called through `run` or from C
runs in the variant with all checks.
In `kic`, `(old t)` in `:post`, `:inv` or `assert` is what `t` was when the function was called, so a function that
writes through `&!` can say what it did: `:post (= (deref (. c n)) (+ (old (deref (. c n))) 1))`.

In `kic`, a `defspec` marked `:inv true` is the invariant of a type: written once, it stands in the `:pre` of every function that
is given a borrow of such a value, and in the `:post` of those that may write to it, and holds in their loops where it can be shown.

In `kic`, `:total true` on a function promises that it does not stop: every check in it must be proved, and it
calls only such functions (it may still run out of memory; `:total memory` promises that it does not). `kic check prog.ki trust` lists what a program takes
on trust — each `admit` and `device` — and docs/trust.md says what a program of `kic` guarantees.
`kic TARGET prog.ki OUT doubt` keeps the proved checks in the program: one that fails says that the prover was wrong.
`ki-check` (`proof/`, in Lean; in the release) shows again every check that `kic` left out, and that the functions without `div` end, and is proved to be right about it (docs/trust.md).
`ki-check code` does the same for the translation: that the machine code (x86-64, AArch64, RISC-V) of each function does what its source says.
`ki-check source` expands the macros and compares the closures of a program a second time, so that what the rest confirms is the program as it was written.
`ki-check types` checks the types, regions, unique references, owners and effects of a program again, by a checker with a proof: a program it accepts never takes one thing for another,
never uses memory that is gone, frees nothing twice, forgets nothing on the heap, keeps the branches of a `par` apart, and does nothing that its `:eff` does not name.
The two are joined in one theorem, from the text to the processor, for the functions over numbers, references, arrays, strings, fields, loops and calls, a third of `kic` so far (docs/trust.md); `ki-check code` says how many of a program.

## No tests

There are no tests here. What holds `kic` and `kis` is the build itself: `kic` must compile itself to the same bytes, and `ki-check`,
whose rules are proved in Lean, confirms the machine code of each of their functions against its source (docs/trust.md).

## What is missing

- Proofs: only partial correctness; of products, quotients and divisibility `kic` shows what follows from the facts, their products and squares, and the lemmas of `lib/math.ki` (the Rust implementation less); struct fields and distinctness of constructors are opaque; values behind `&!` and floating-point numbers are unknown; certificates are not saved; the status `verified` is not written to the store.
- Mutual recursion (groups), effect row variables.
- Threads: `(par a b)` only (an array goes to both branches in two parts with `split` or `slice2`), its branches take memory in regions of their own only and raise no errors (`par-raise` of the library does); `kic` keeps as many worker threads as were ever busy at once, on Linux only. `dot` (over `f32`, `f64` and `i8`, over `i8` in blocks of 32 with a scale each, as Q8_0 weights are, over two 4-bit weights in a byte, as Q4_0, and over the blocks of a GGUF file as they are: Q4_0, Q4_1, Q8_0, and on x86-64 Q2_K, Q4_K, Q5_K, Q6_K, Q2_0 and weights of one bit) is the one vector operation; its `f32` sum is fixed to the bit, so x86-64 does it four at a time with SSE, not with AVX2/FMA; the others, whose sums within a block are exact, use AVX2 on x86-64 if the processor has it, with the same results. An abort in a program of `kic` writes `ki: stopped (exit 3) at line N` to the error stream (the line of the form, in the source as written) and exits with 3; with no operating system it says nothing.
- Modules have no name spaces of their own (a name says its module: `buf-put`); `import` works for files, not for operations on a store.
- Rust compiler: `(region r :buf …)`; one target — the machine it runs on (tested on x86-64 Linux). An abort in `run` ends the whole `ki` process. Bare metal is not built yet.
- The "outlives" relation between regions beyond the check on leaving the scope; aliases when taking a field through `&!` are not tracked.
- The hash is BLAKE2b-256 instead of BLAKE3.

See SPEC.md, section 12, for the plan.

## License

Apache License 2.0 — see [LICENSE](LICENSE).
