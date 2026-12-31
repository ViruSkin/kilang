# kis — the store and its operations, in Ki

`compiler/kis.ki` does what the Rust implementation does with `ki -s STORE`: it keeps the store of definitions
(SPEC.md, sections 2 and 3) and runs operations on it. It is built by `kic` (`kic x86_64 compiler/kis.ki kis`) and
is meant to take over from the Rust implementation, which is frozen; checking and hashes stay `kic`'s, which `kis`
runs as another process (`os-spawn`).

~~~sh
kis [-s STORE] [OP...]        # the operations as arguments, one each, or else read from the standard input
sh examples/build.sh          # builds kic, then kis with it, into target/build
~~~

Each result is printed as the Rust implementation prints it (on one line if it fits in 100 columns, names for
hashes, the first 10 letters of a hash that has no name); the exit code is 1 if one was rejected.

## What it does so far

- Reads a store: every file of `objects/` (found with `os-dents`) and the file `names`; makes `objects/` if it is
  not there.
- `(names)`, `(get ADDR [:depth D])`, `(sig ADDR)`, `(deps ADDR)`, `(dependents ADDR)`, `(find PATTERN)`,
  `(unbind NAME)`; addresses `(@ ROOT STEP...)` with a name, a hash (`#` and at least 4 letters) or `$` as root.
- `(publish X)`, `(define X)`, `(check ADDR)`, `(bind NAME HASH)`; a `defmacro` is kept as the function `kic`
  makes of it (as Rust keeps it, result `(macro NAME)`), and a definition that uses a macro is kept expanded. So is `:inline true`: the
  store keeps the function without it, and those published together with it with its body in place of the calls.
- `(type-of ADDR)`, `(ctx ADDR)` (`kic check SOURCE LINE COL`), `(prove ADDR)` (`kic check SOURCE prove`).
- The edits `replace`, `insert`, `delete`, `wrap`, `unwrap`, `swap`, `move`, `set-field`, `rename`, alone or in
  `(tx [:base A] EDIT...)`, where `(publish X)` may stand among them, and `(retarget OLD NEW)`. A `tx` checks what each
  definition uses before it, and binds the names of all or of none.
- Text that cannot be read is E-SYNTAX with its line and column; an unknown operation E-OP-UNKNOWN.

Every diag `kic check` gives is kept, with `:related` and `:fixes` as Rust makes them. Integers are printed as Rust
prints them (no `+`, no leading zeros); a float is printed as it was written. Differences that stay: `prove` is
`kic`'s prover (docs/kic.md, products in proofs); a macro taken back from the store is written as `defmacro` with
each parameter `(syn expr)`, as the store does not keep the kinds.

## Checking and hashes

`kis` writes a definition as a source file in `/tmp` (with the definitions it needs before it, each under its own
name) and runs `kic check` on it (`$KIC`, else `kic` on the PATH). The line and column of the error are mapped back
to an address in the definition, `(@ #HASH STEP...)`. The hash comes from `kic hash SOURCE OUT expand`, whose line
before the last is the canonical text of the definition (the last: `+` and it expanded); `kis` hashes it (BLAKE2b, as the store does) and keeps the tree with
the names it used turned into hashes. A definition is bound to its name only if it checks.

## How

A tree is kept on a tape, as in `kj.ki`: one u64 a node (its kind, and where its text is or where the list ends).
Results are trees made on the same tape and printed by `pretty`. Text that is read goes to the end of the tape;
nothing is freed while kis runs.
