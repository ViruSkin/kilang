# kic — the Ki compiler written in Ki

`compiler/kic.ki` is a compiler for Ki written in Ki, and the language grows here: new forms are made in `kic`
only. The first `kic` of a build is `kic.ki` compiled by a `kic` built before, the seed `bin/kic-seed-x86_64.xz`
(or the file `KIC_SEED` names; `KIC_RUST=1` has the Rust implementation, `old/rust/`, build it as it did at first);
from then on `kic` compiles itself. When `kic.ki` takes up something the seed does not know, build once with the
old seed, then make the new stage 3 the seed (`xz -9e -c target/kic/s3-x86_64 > bin/kic-seed-x86_64.xz`).
The Rust implementation stays as it was at 0.7, and the build needs no Rust: `kis` (docs/kis.md), built by `kic`,
makes the stores, and `kic check` checks the tests. What Rust answered is kept as the expected answers: the hashes
of the tests (`examples/kic-tests/hashes.txt`), the outputs of `examples/kis-tests` and of `conformance/`. A test
whose first lines say `; kic-only` uses what only `kic` has (it has no hashes there).

~~~sh
sh examples/build.sh          # build only, into target/build: seconds
sh examples/build-kic.sh      # build, run the tests, self-compile (stages 2, 3, 4 must be identical)
~~~

## What it does

- Reads one source file of `(publish …)` forms, with the modules it imports (`(import NAME …)`, SPEC.md
  "Modules"; they are put before the program, and a report about one has the field `:module`), and writes an ELF executable for Linux on **AArch64**,
  **RISC-V (RV64)** or **x86-64**: `kic1 arm64 prog.ki out`, `kic1 riscv64 prog.ki out`, `kic1 x86_64 prog.ki out`.
  Programs for another machine run under qemu-user. kic writes AArch64 code; for x86-64 it translates each
  instruction as it is written (the functions `x…` before `emit4`), floats with SSE2.
- Checks a program and writes nothing: `kic check prog.ki`. It goes on after most errors and reports each one,
  with `:related` where Rust gives it, and the warnings `W-TRY-UNUSED` and `W-EFF-UNUSED` and the holes (`(hole)`:
  `I-HOLE` with `:expected` and `:ctx`) that a build does not report; exit 0 if there is no error and no hole.
  `kic check prog.ki LINE COL` prints `(ctx ...)` and `(type T)` of the node at that place (as `ctx` and `type-of`
  of the store say them); `kic check prog.ki prove` prints the steps not shown and `(proof ...)` of the last
  definition. `kic hash prog.ki OUT expand` writes, after each line `name canonical-text`, a line `+` and the
  definition as written with its macros expanded. `kis` runs all of these.
- The code of a program for Linux and its memory are two segments: the code can be read and run, not written, and the memory (from 0x7ff000 up)
  read and written, not run. No program changes its own code, or runs its data: one that tries (`device`) is stopped by the processor.
- Runs a program at once: `kic run prog.ki ARGS…` compiles it for the machine kic runs on (as its own ELF file
  says), writes it to `/tmp/kic-run-…`, removes the file and runs it from the open file (`execveat`): the program
  is given `prog.ki` as its name and `ARGS…`, and its exit code is that of `kic run`.
- Checks the same language as the Rust implementation: types, effects, linearity, regions, generics,
  structs and enums, `match`, errors (`raise`, `try`/`catch`), function values, macros, and the conditions
  `:pre`, `:post`, `:dec`, `:inv`, `defspec`, `deflemma`. On an error a build prints one report in the same form
  as the Rust implementation and stops at the first error.
- Proves what it can (bounds, overflow, conditions, lemmas) and keeps run-time checks for the rest.
- I/O is `print-str`, `print-u64` and `print-i64` (the string or the number and a new line, to stdout; with no
  operating system to the UART), and seventeen external functions `os-*` (Linux system calls): arguments, open, read, write, close, exit,
  put a byte, a TCP socket (make one, bind and listen, accept), a monotonic clock (`os-clock`), remove a file
  (`os-rm path`) and become another program (`os-exec fd from`: the one in the open file `fd`, given the arguments
  from number `from - 1` on), and run another program and wait for it (`os-spawn cmd out`: `cmd` holds the path and the
  arguments, each ended by a 0, and an empty one after them; the child's output and errors go to the open file `out` if it
  is below 2^32; the result is its exit code, 128 and the signal that ended it, or 127 if it could not be run; kic only),
  and read the entries of a directory (`os-dents fd buf at n`, as `os-read`: Linux `getdents64`; kic only), and the size of
  an open file (`os-size fd`: `fstat`, 2^64 - 1 if `fd` is not open; kic only), so that `map-file` can take all of it; the last six not
  with no operating system. A file is mapped into memory as an array with the form `map-file` (`fstat`, `mmap`; see
  SPEC §0, Arrays).
- **A stop says where:** a program that stops (an overflow, an index out of bounds, a division by zero, a cast out of
  range, `oom` it does not handle, memory for struct and enum values used up) writes to the error stream
  `ki: stopped (exit 3) at line N` (or `ki: out of memory (exit 3) at line N`), and ` of a module` after it when the line is
  in a module's file, and ends with exit code 3. The line is that of the innermost form being compiled where the check
  is, counted as the reports of errors count it (in the source as written, before macros). How: each check ends in a
  trap (`brk` / `ebreak` / `int3`) with the line in a register (`emit4`, `xa`, `xstop-raw`), and the start-up
  (`stop-init`, after it: `patch-main`) makes a handler of SIGTRAP that writes the message. Not with no operating
  system: there a stop is the exit with 3 as before. The tests are `examples/kic-tests/stop/`.
  A stop for want of a resource is said as `out of memory`: memory, a `par` with no operating system or no room
  for the memory of its branch, a `split` with no room for the parts or whose `mremap` fails. With no operating system a stop
  exits with 94 (the handler there knows no 93): memory (`room-chk`) is still not counted against `:total`, but `par`
  and the room of `split` are.
- **`:total true`** (a field after `:eff`; SPEC §0, "Defining a function"): the function cannot stop but for want of
  a resource. As the copy of it that trusts `:pre` is compiled in the last pass (`total-now`, targs 1175), every stop
  that is not for memory (`stop-seen`, from `emit4`, `xa` and `xstop-raw`) is `E-TOTAL` at the form being compiled; so
  is a call of a function without `:total` (`fn-total`), a call that goes to the copy that checks `:pre`
  (`call-target`), a call through a value (`val-call`), and `div` in `:eff`. The stop of a `match` after its last arm
  cannot be reached and does not count (targs 1176). The tests are `examples/kic-tests/total.ki` and
  `examples/kic-tests/diag/total-*.ki`. With it the prover learned two things: `(mod x c)` of an unsigned `x` and a
  `c` written out lies in 0 to c - 1, and the value x + c of an unsigned type, x a node of the facts, does not
  exceed what the facts bound x by even when nothing bounds it from below (`iv-up`).
- **Invariants of types** (`:inv true` of a `defspec`; SPEC, "Top-level forms"): a pass over the text after the expansion of
  macros (`inv-pass`, before the runtime is added) writes `(f p)` into `:pre` and `:post` of the functions it concerns, and
  notes what it wrote in the map of the state as an expansion, so places in reports are those of the source. All that comes
  after — the prover, `why` and so `ki-check`, libraries, units, `kic hash` — sees conditions like any others.
  The loops of these functions get it as `:tinv (and true (f p)…)` (`inv-loops`), a second invariant beside `:inv`: not shown, it is
  dropped alone and without a report (`tinv-fail`), and not used where `p` names something else (`tinv-seen`).
  The tests are `examples/kic-tests/inv.ki`, `inv-loop.ki` and `examples/kic-tests/diag/inv-*.ki`.
- **Two fields together:** what is known of one field against another (`n <= m`) is kept after an `if` of which one branch writes,
  and after a loop where the loop shows it at its end (`cells-note`, `cells-cond`, `cells-merge`; `examples/kic-tests/prove/inv-fields.ki`).
  A function has room for 32 such values; past that only bounds by numbers are kept.
- Numbers with a point have eight externs that are each one instruction: `f64-bits`, `bits-f64`, `f32-bits`,
  `bits-f32` (none: a number is held as its bits), `f64-sqrt`, `f32-sqrt`, `f64-fma`, `f32-fma` (on x86-64 FMA3).
- **What a program takes on trust:** `kic check prog.ki trust` or `kic TARGET prog.ki OUT trust` reports each `admit`
  and `device` (`trust-say`: from the last pass and the copy that trusts `:pre`, once per function) as
  `(trust :kind admit|device :line :column :form)`, and at the end `(trust :admits N :devices M :checks C :left-out P)`.
  The tests are `examples/kic-tests/trust/`. What this means for a program: docs/trust.md.
- **Doubting the prover:** `kic TARGET prog.ki OUT doubt` keeps every check that was shown needless (`kept`). One that
  fails when the program runs says `ki: the prover was wrong (exit 4) at line N`: the prover made a mistake, or an
  `admit` is false (with no operating system only the exit code 4 says it). All else is as without `doubt`: the same
  checks are shown, calls go to the same copies, and a `:total` function stays one. The build runs every test so
  (`examples/kic-tests/doubt/` has false `admit`s, which must be caught), and `kic` itself.
- **Showing it a second time:** `kic TARGET prog.ki OUT why` writes no program: OUT is the text with macros and imports
  written out, and the error stream gets a line for each check of the last pass (`why-say`), `W PLACE COPY INST OK`: its
  kind (`+ - * / %`, `g` get, `s` set-at, `c` cast, `p` the `:pre` of a call, `v` that of a call through a value, `F` a
  function begins), the byte of its form in the text, 0 in the copy that trusts `:pre` and 1 in the other, 0 or, in a
  copy for type arguments, its number, and 1 if the check was left out. `T N TYPES` says which types copy N is for. `ki-check` (`proof/`, in Lean) shows each of these again from the text alone.
  What it is worth: docs/trust.md. Its tests are `proof/tests/`: all checks are given as left out, and the `.expected`
  file says which it must not confirm.
- **`ki-check code FILE TEXT LIST`** compares the machine code of a program for x86-64 (written with `names`) with its source
  (docs/trust.md); with `show` it says of a function it refuses where the code and the source part. A change of how `kic` writes code that
  `proof/Ki/Code/` does not know is refused there: `examples/build.sh` then says so.
- **The external functions stay within their arrays:** `os-read`, `os-write`, `os-dents` check `at <= len` and
  `n <= len - at`, `os-open` and `os-rm` that the path has a 0, `os-spawn` that an empty string (two 0s in a row, or a
  0 first) comes before the end of `cmd`; if not, 2^64 - 1 and no system call, as the Rust implementation did (it
  checked them; `kic` did not before). The code is in `examples/os-bounds.s`; the test `os-bounds`.
- **Names of the functions for perf and gdb:** `kic1 x86_64 prog.ki out names` writes the same program and after it,
  not loaded, an ELF symbol table with section headers (`sym-write`): each function `f` at its copy that trusts `:pre`,
  and `f.chk` at the copy that trusts nothing where there is one; a copy for type arguments is `f.N` (and `f.N.chk`), N as in the lines `T`
  of `why`; value entries are counted in the function before them. Not for a program with no operating system, nor for one put together from units.
- **No operating system:** `kic1 riscv64-virt prog.ki out` and `kic1 arm64-virt prog.ki out` make a program for the
  machine `virt` of qemu, run with `qemu-system-riscv64 -M virt -bios none -m 2G -nographic -kernel out` or
  `qemu-system-aarch64 -M virt -cpu cortex-a72 -m 2G -nographic -semihosting -kernel out`. The memory is laid out
  as on Linux, moved to where the RAM is (from 0x80000000 / 0x40200000; 2 GiB of RAM are needed). The start-up
  code (`bare-start`) sets the stack (argc 1, an empty argv[0]), turns on the FPU (and on AArch64 the MMU with the
  identity map, so that memory is normal memory), and takes the system calls of the program in a handler of its
  own: exit ends qemu with the code (the test device of RISC-V, semihosting on AArch64), write puts the bytes on
  the UART (on RISC-V each when the UART can take it, LSR.THRE: qemu drops bytes written sooner when its output is slow), any other returns -38 (there are no files, no arguments, no sockets); any other exception ends qemu
  with 99. A driver is written in Ki with `device` (SPEC.md, "Devices"): `examples/virt/hello-riscv64.ki`,
  `examples/virt/hello-arm64.ki`; `sh examples/virt/test.sh` runs them and the tests that need no files.
- **Timer and interrupts with no operating system:** four externs reach the processor — `hw-time` (its counter),
  `hw-freq` (how fast it counts), `hw-alarm t` (the timer interrupt becomes pending when the counter reaches `t`)
  and `hw-wait` (sleep until an interrupt is pending, `wfi`), all with the effect `dev`. The start-up code enables the
  timer and external interrupts, but they are never taken: an interrupt only wakes `hw-wait`, and the program asks
  the interrupt controller what came, as an event loop (no handler runs in the middle of the program). The
  controllers (PLIC, GIC) are driven in Ki with `device`: `examples/virt/clock.ki` (ticks of the timer, one program
  for both machines), `examples/virt/echo-riscv64.ki` and `echo-arm64.ki` (an echo woken by the interrupts of the
  UART). On a Linux target the four are refused (`E-COMPILE`).
- **User mode with no operating system** (riscv64-virt only, for now): `(extern hw-user :rgn (r) :in ((ctx (&! r
  (arr u64)))) :out (cause u64) :eff (dev))` runs code in user mode with the registers in `ctx` — `x0`…`x31` at 0…31,
  the pc at 32, `satp` at 34 (0: no translation; else a page table of Sv39 the program made), `f0`…`f31` at 35…66 and
  `fcsr` at 67 — until a trap: a system
  call (`ecall`, cause 8), a fault (its kind, the address at 33), an interrupt (bit 63). Then `ctx` holds the
  registers of the user (the pc at the instruction that trapped) and the result is `mcause`; the kernel runs it on
  with `hw-user` again. User mode may reach all memory (PMP entry 8, written on each entry), the page table says what
  of it; entries 0 to 7 come before it. The registers of the
  floating point of the kernel are not kept (a kernel that uses none needs nothing more). With fewer than 68 elements
  in `ctx` the result is 2^64 - 1 at once. `examples/virt/user-riscv64.ki` runs a user
  program with no translation and through a page table.
- **Memory locked** (riscv64-virt only): `(extern hw-pmp :rgn (r) :in ((a (&! r (arr u64)))) :out (cfg u64) :eff
  (dev))` writes the protection of memory (PMP) from `a`: `pmpaddr0`…`pmpaddr7` at 0…7, then `pmpcfg0` at 8 (the
  eight bytes of the configuration of entries 0 to 7). The result is `pmpcfg0` as it then reads (2^64 - 1 at once
  with fewer than 9 elements). An entry with the bit L (128) is locked: it holds for machine mode too, and neither
  it nor its configuration can change until the machine is reset; so a kernel can lock its own code read and run
  only, and the data it must never write read only. The lowest entry that matches decides, so these come before the
  entry 8 of `hw-user`. The code of a program for `riscv64-virt` lies from 0x80000000; its arrays begin at
  0x80200000. `examples/virt/pmp-riscv64.ki` locks its code and a page, and a store into that page faults.
- **Several harts** (riscv64-virt only; qemu `-smp N`, up to 8): the program runs on hart 0; the start-up keeps the
  others waiting, each at its mailbox (the page at 0xF0000000 + 4096·h, its stack at the top of it), asleep (`wfi`)
  until its software interrupt. `(extern hw-start :rgn (r) :in ((h u64) (ctx (&! r (arr u64))) (i u64)) :out (ok u64)
  :eff (dev))` gives hart `h` (1 to 7) the registers at `i` of `ctx` (68 words from there, laid out as for `hw-user`)
  and wakes it: it runs them in user mode, as `hw-user` does, until a trap; then they hold its registers, and the
  hart wakes hart 0 (its software interrupt, bit 3 of `mie`: `hw-wait` returns; the program clears `msip` of hart 0,
  at 0x2000000, before it looks). The result is 0, or 2^64 - 1 with no such hart number or no 68 words from `i`.
  `(extern hw-hart :in ((h u64)) :out (what u64) :eff (dev))` says what hart `h` is at: the cause of the trap that
  stopped it (as `hw-user` gives it; the hart is idle again), 2^64 - 1 while it runs, 2^64 - 2 if idle, 2^64 - 3 if
  there is no such hart. The array must stay where it is while the hart runs (the program does not touch those 68
  words then), and the program sets the hart's timer (`mtimecmp` at 0x2004000 + 8·h) if it wants it taken back: the
  hart puts it off when it stops. `examples/virt/harts-riscv64.ki` runs a user program on hart 0, then on harts 1 to 3
  at once (qemu -smp 4).
- **x86-64 with no operating system:** `kic1 x86_64-efi prog.ki out` makes the same program as `x86_64` but may use `hw-*`:
  they, and the few calls of Linux the program needs, are answered by `examples/x86/boot.s`, which `examples/x86/build.sh`
  puts around it as a UEFI application (from a disk, a stick or the network). `hw-user`, `hw-start` and `hw-hart` work as on
  RISC-V, with the registers of x86-64 at the places `boot.s` says (a system call stops with cause 8 and has the number
  RISC-V gives it, a page fault 12, 13 or 15, an interrupt 2^63 + 7), and 4 levels of tables of which the program makes
  the lower 3. `(extern hw-call :in ((n u64) (a u64) (b u64)) :out (v u64) :eff (dev))` is for the rest: ports, a random
  number, the end of a hart's slice, a restart, memory that is read only until
  the machine is reset (`hw_call` in `boot.s`; the last is 8: also the code of the program is then read and run only, and
  nothing else runs in ring 0; `examples/x86/lock.ki`). Not `hw-pmp`. `examples/x86/user.ki`; the tests:
  `sh examples/x86/test.sh`.
- **Names in the store:** `kic1 hash prog.ki names` writes, for each definition (its modules and macros included), its
  name and the hash it has in the store (SPEC.md, section 2), a line each — the same as `ki hash prog.ki` gives
  (`sh examples/build-kic.sh` compares them with `examples/kic-tests/hashes.txt`, which Rust wrote). The canonical text is that of `canon` in `old/rust/src/store.rs` (`cn-walk` binds
  as `analyse` in `old/rust/src/scope.rs`, `cn-ser` writes); the hash is BLAKE2b-256 in base32, as in `lib/hash.ki`.
  `kic1 hash prog.ki out text` writes the canonical texts instead. A float with more than 15 significant digits,
  or below 1e-307 or from 1e308 on, is refused: Rust writes the shortest text of the nearest f64, which kic does
  not compute yet.
- **A program from a store:** when SOURCE is a store (a directory with `names` and `objects/`, as `ki -s DIR` makes
  it), `kic1 TARGET STORE OUT` builds the definition bound to `kic-main` (else `main`) and every definition it refers
  to by hash, each before those that refer to it (`sl-load`). A definition is written with its own name, so two
  definitions of one name cannot both be taken (kic says so); a float the store writes with all its digits is
  written with an exponent. `sh examples/build-kic.sh` builds kic from the store of `kic.ki` (it must compile
  `kic.ki` to the bytes of stage 3) and every test from a store of its own.
- **Units: a function at a time.** From a store, `kic TARGET STORE LIST order` writes the hashes of the functions
  of the program, each after those it calls; `kic TARGET STORE HASH unit` compiles one of them alone into
  `STORE/code/TARGET/HASH`, and `kic TARGET STORE OUT link` puts their code together into a program.
  `sh examples/kic-units.sh KIC TARGET STORE OUT` does the three, and compiles only the functions whose unit is not
  in the store yet: once a definition changes, it and those that refer to it (their hashes change too) are compiled
  again, the rest is taken as it is. In a unit, the function is written whole, and of each function it calls only
  the head, up to `:body` (`(%decl B "HASH")` stands for the body): its parameters, result, effects, `:pre` and
  `:post`, and the types and generic functions they need (generic functions are compiled into each unit that uses
  them). A call to such a function is noted in the object of the unit (where, which entry, the hash) and filled in by
  the linker; the code is the same as for the whole program, at other places. What the whole program learns from
  other functions a unit learns from their objects: whether their `:post` was shown (so they are compiled first).
  Each unit has the copy of its function that trusts `:pre`, the entry for calls through a value and the copy that
  trusts nothing; the linker leaves out the copies no code calls. One rule is stricter than for a whole program: a
  function whose `:post` is not shown cannot be a value of a function type with `:post` (the units that call such
  values were compiled before, trusting it). Not for `arm64-virt` and `riscv64-virt` yet. `sh examples/build-kic.sh`
  builds every test from its units for each target, and kic itself: from 696 units it compiles `kic.ki` to the bytes
  of stage 3; a change of one small function compiles some twenty units again in a second instead of all in twenty.
- **Libraries: compiled once.** `kic TARGET LIB OUT lib` compiles the definitions of `LIB` (no `main` needed) as a
  unit compiles its function, every copy of each, into a file of a library: a table of the functions and the
  offsets of their entries, the heads of `LIB` (each function only up to `:body`, as in a unit; whole if `LIB` has a
  macro, for an expansion may compute them) and the code. `kic TARGET SOURCE OUT with LIB` reads the heads before
  `SOURCE`, compiles `SOURCE` as a unit, puts the code of the library first and that of `SOURCE` after it, and makes
  each call of a function of the library go there; `kic check SOURCE with LIB` checks `SOURCE` against the heads. A
  library is for one target (kic says so otherwise). The lines of an error are those of `SOURCE`. A session that
  compiles many small programs against the same definitions reads only their heads each time: an operating system
  in Ki that compiles each form typed against a large library (some 250 functions) does it in 0.9 s instead of 2.1.
  Of the heads only those the source needs are compiled with it: every one that is not a function (a type, an extern,
  a spec), and each function whose name is a word of the source or of a head kept, and so on (a library or a source
  with a macro keeps them all). A small program against a library of 250 functions is compiled in 15 ms instead of 36.
  `build-kic.sh` splits each test into a library (every form but `main`) and a program, for each target.
- **A library on a library.** `kic TARGET SOURCE OUT lib with LIB` compiles `SOURCE` against the heads of `LIB`, as
  `with` does, and writes a library that is both: the code of `LIB` and then that of `SOURCE` (its calls into `LIB`
  linked), the table of `LIB` and then the functions of `SOURCE`, the heads of `LIB` and then those of `SOURCE`. So
  definitions are added one at a time, each compiled once, and a program is compiled against the last library. A
  function of `SOURCE` of a name `LIB` has takes its place in the table: programs compiled against the new library
  call it, while the code of `LIB` keeps calling what it called (a later definition hides an earlier one). A macro of
  `SOURCE` cannot call a function of `LIB` that the heads hold only up to `:body` (a library with no macro). A session
  can be kept so: each definition is compiled once onto the library of all before it. `build-kic.sh` builds each test with
  no macro as a library of its first half, the rest on it, and the program on that.
- The program starts at `kic-main`, or at `main` if there is no `kic-main` (as for `ki run`); its result is the
  exit code. `examples/kj.ki` (a small jq, `sh examples/kj-test.sh`) is a program built both ways; it imports
  `buf`, `fmt` and `bytes` from `lib/`.

## Tests

- `examples/kic-tests/*.ki` — programs that must build and run; the exit code is in `expected.txt`.
- `examples/kic-tests/diag/*.ki` — programs that must be refused; the report is in `*.expected`.
- `examples/kic-tests/lib/` — modules for the tests of `import`.
- `examples/kic-tests/stop/*.ki` — programs that stop: the message on the error stream is in `*.expected`.
- `node examples/kic-fuzz.mjs` — random programs and mutants of `kic.ki`: every mutant must be noticed by a
  test, and on every random program `kic` and the Rust implementation must agree.
- `node examples/kic-spoil.mjs` — spoiled test programs: the two implementations must refuse them alike.

## Limits

`kic` compiles a whole program at once into fixed tables:

| What | Limit |
|---|---|
| functions of a program | 65536 (131072 with the lemmas and specifications) |
| copies of generic functions (one per choice of types) | 65536 |
| distinct function types | 9900 |
| types declared; their fields; variants | 65536; 1048576; 1048576 |
| source text, with what macros and imports add | 64 MiB |
| modules imported | 4096 |
| macros; calls of them | 4096, each with up to 64 parameters; 1048576 |
| emitted code | 128 MiB |
| loops of a function in each other | 250 |
| parameters of a function, also of one used as a value | 1024 |
| region parameters; regions and borrows in scope at a time | 48; 900 |
| fields of a struct or of a variant | 1024 |
| a value kept by value | 65520 bytes |
| calls in each other; `if`, `match` and `try` in each other | 1000; 4000 |
| variables of a function in scope at a time, its parameters among them | 4094 |
| variables of a loop | 1024 |
| type invariants, lemmas | 65536 each |
| `defspec`s | 900 |
| memory of a compiled program for arrays and `new` (then `oom`) | 128 GiB, taken at start as pages that Linux gives only when touched (`mmap` with `MAP_NORESERVE` at 64 GiB); where that fails, and with no operating system, about 1 GiB |
| memory for struct and enum values, and `box` (then exit 3) | 32 MiB |
| worker threads kept for `par` (beyond them a thread is made for one `par`) | 64, each with a stack of 16 MiB and 1 GiB for the arrays and `new` of its branch (then `oom` in it) and the parts `r` of `split` |
| elements of `(dot a b)` over `i8` (then exit 3) | 65536 |

Past a limit it reports `E-LIMIT`, which limit it is and what to do ("more than 1024 parameters; pass an array"). Built from units (above), the
limits of the tables hold for each unit, a function with the heads of those it calls, and no longer for the program;
the emitted code stays within 128 MiB, and a program within 131069 definitions.

## Known differences from the Rust implementation

Both refuse the same programs with the same code, except:

- **Order of two errors.** When a program has two errors, the two implementations may report a different one
  first (their passes are ordered differently): macro names before macro bodies, function conditions before
  lemmas, names before types in conditions.
- **Arrays of borrows of arrays** whose elements are not `u8` or `u64` (`(arr (& r (arr u32)))`): Rust accepts,
  `kic` has no representation for them. Arrays of arrays in code are refused by `kic` (`E-TYPE`).
- **`:hint`** in a report, a string: where a parenthesis is likely missing or one too many. It is found by the indentation of the lines, in
  the form of the top that is wrong; `:line` and `:column` stay where Rust says them.
- **Warnings** (`W-…`) are given by `kic check` only, not by a build.
- **Store operations** are not `kic`'s: `kis` (docs/kis.md) does them; `kic` reports `E-OP-UNKNOWN`.
- **Products in proofs.** The Rust prover knows `x·y ≥ 0` and that a product grows with a factor; `kic`'s works
  on differences and keeps those checks (`conformance/09-prove-products.ki`: Rust shows them, `kic` and `kis` do
  not; `09-prove-products.kic.expected` has what `kis` says). Rust's `W-PROOF-UNPROVED` of a check also has `:goal` and `:known`; `kic` reports only the steps.
- A macro used where a `let` binds a name: Rust expands it there, `kic` does not.
- **Only in `kic`**: `(dot …)` over `i8`, `(dot a i b j n)` and `(dot a i sa si b j sb sj n)` (blocks of 32 with scales: Q8_0, and Q4_0 when `a` is of `u8`, two weights in a byte), `(dot f o t b j sb sj n)` (blocks of a GGUF file as they are: Q4_0, Q4_1, Q8_0), `(split a k l r body)` (`E-SPLIT`). The Rust
  implementation, frozen at 0.7, refuses them. Two functions of one name in a program are `E-NAME-TWICE`; there a call
  means the last one before it.
