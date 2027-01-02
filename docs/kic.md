# kic — the Ki compiler written in Ki

`compiler/kic.ki` is a compiler for Ki written in Ki, and the language grows here: new forms are made in `kic`
only. The first `kic` of a build is `kic.ki` compiled by a `kic` built before, the seed `bin/kic-seed-x86_64.xz`;
from then on `kic` compiles itself. When `kic.ki` takes up something the seed does not know, build once with the
old seed, then make the new `kic` the seed (`xz -9e -c target/build/kic > bin/kic-seed-x86_64.xz`).
The Rust implementation stays as it was at 0.7, and the build needs no Rust: `kis` (docs/kis.md), built by `kic`,
makes the stores.

~~~sh
sh examples/build.sh          # the seed, then kic by itself to the same bytes, then ki-check on the machine code; into target/build
~~~

## What it does

- Reads one source file of `(publish …)` forms, with the modules it imports (`(import NAME …)`, SPEC.md
  "Modules"; they are put before the program, and a report about one has the field `:module`), and writes an ELF executable for Linux on **AArch64**,
  **RISC-V (RV64)** or **x86-64**: `kic1 arm64 prog.ki out`, `kic1 riscv64 prog.ki out`, `kic1 x86_64 prog.ki out`.
  Programs for another machine run under qemu-user. kic writes AArch64 code; for x86-64 it translates each
  instruction as it is written (the functions `x…` before `emit4`), floats with SSE2.
- Checks a program and writes nothing: `kic check prog.ki`, or for a system `kic check TARGET prog.ki` (`x86_64-efi`: then `hw-*` are known; what
  follows `prog.ki` below may follow it here too). A file without `main` is checked as well. It goes on after most errors and reports each one,
  with `:related` where Rust gives it, and the warnings `W-TRY-UNUSED` and `W-EFF-UNUSED` and the holes (`(hole)`:
  `I-HOLE` with `:expected` and `:ctx`) that a build does not report; exit 0 if there is no error and no hole.
  `kic check prog.ki LINE COL` prints `(ctx ...)` and `(type T)` of the node at that place (as `ctx` and `type-of`
  of the store say them); `kic check prog.ki prove` prints the steps not shown and the checks that stay, with `:goal`, `:known` and `:fix` (`nd-fields`), and `(proof ...)` of the last
  definition. `kic hash prog.ki OUT expand` writes, after each line `name canonical-text`, a line `+` and the
  definition as written with its macros expanded. `kis` runs all of these.
- The code of a program for Linux and its memory are two segments: the code can be read and run, not written, and the memory (from 0x7ff000 up)
  read and written, not run. No program changes its own code, or runs its data: one that tries (`device`) is stopped by the processor.
- `kic version` says which version it is.
- Runs a program at once: `kic run prog.ki ARGS…` compiles it for the machine kic runs on (as its own ELF file
  says), writes it to `/tmp/kic-run-…`, removes the file and runs it from the open file (`execveat`): the program
  is given `prog.ki` as its name and `ARGS…`, and its exit code is that of `kic run`.
- Checks the same language as the Rust implementation: types, effects, linearity, regions, generics,
  structs and enums, `match`, errors (`raise`, `try`/`catch`), function values, macros, and the conditions
  `:pre`, `:post`, `:dec`, `:inv`, `defspec`, `deflemma`, `defind`. On an error a build prints reports in the same form
  as the Rust implementation, the first error of each function ("After an error", below) and all the effects that are not declared (`E-EFF-UNDECLARED`).
- **After an error.** A report stops `kic` wherever in the compiler the error is found. If it is in the body of a function, `kic` first writes to a file with no name (`O_TMPFILE` in `/tmp`, file 3) what it reported and where that body is, and
  becomes itself again (`os-exec` of `/proc/self/exe`, file 4, without the first argument: so it knows that it goes on). The bodies in the list are then read as `?`, of any type and without effects, and what was reported is not reported again (`go-on`,
  `go-start`). For an unknown name and a wrong number of arguments a look at the whole text finds all the others first (`go-names`, `gn-look`; only then, so a program without errors does not depend on it),
  and one start leaves out all their functions. After 15 seconds, or where there is no `/proc` or `O_TMPFILE`, it stops at that error, as before.
- Proves what it can (bounds, overflow, conditions, lemmas) and keeps run-time checks for the rest.
- I/O is `print-str`, `print-u64` and `print-i64` (the string or the number and a new line, to stdout; with no
  operating system to the UART), and four external functions to reach the system: `os-call`, `os-place`, `os-start`, `os-cpu` (SPEC.md, "Input and output"). A file is mapped into memory as an array with the form `map-file` (`fstat`, `mmap`; see
  SPEC §0, Arrays).
- **A stop says where:** a program that stops (an overflow, an index out of bounds, a division by zero, a cast out of
  range, `oom` it does not handle, memory for struct and enum values used up) writes to the error stream
  `ki: stopped (exit 3) at line N` (or `ki: out of memory (exit 3) at line N`), and ` of the module NAME` after it when the line is
  in a module's file, and ends with exit code 3. The line is that of the innermost form being compiled where the check
  is, counted as the reports of errors count it (in the source as written, before macros). How: each check ends in a
  trap (`brk` / `ebreak` / `int3`) with the line in a register (`emit4`, `xa`, `xstop-raw`), and the start-up
  (`stop-init`, after it: `patch-main`) makes a handler of SIGTRAP that writes the message. Not with no operating
  system: there a stop is the exit with 3 as before.
  Which module: `stop-info` notes where the stops of another module begin (`mod-note`), and `mod-table` writes after the code
  a table of these offsets with the text for each; the number at 8 of the file, shifted by 8, is where it lies. The handler looks
  for the address of the trap in it. Without a table (libraries, `kic STORE … link`) it says ` of a module`.
  A stop for want of a resource is said as `out of memory`: memory, a `par` with no operating system or no room
  for the memory of its branch, a `split` with no room for the parts or whose `mremap` fails. With no operating system a stop
  exits with 94 (the handler there knows no 93): memory (`room-chk`) is still not counted against `:total`, but `par`
  and the room of `split` are.
- **`:total true`** (a field after `:eff`; SPEC §0, "Defining a function"): the function cannot stop but for want of
  a resource. As the copy of it that trusts `:pre` is compiled in the last pass (`total-now`, targs 1175), every stop
  that is not for memory (`stop-seen`, from `emit4`, `xa` and `xstop-raw`) is `E-TOTAL` at the form being compiled; so
  is a call of a function without `:total` (`fn-total`), a call that goes to the copy that checks `:pre`
  (`call-target`), a call through a value (`val-call`), and `div` in `:eff`. The stop of a `match` after its last arm
  cannot be reached and does not count (targs 1176). `:total memory` (targs 102999000) adds what `mem-asked` refuses outside a `guard`: `box`, `split`, recursion, and calls of
  functions that do not say it (`total-mem`). With it the prover learned two things: `(mod x c)` of an unsigned `x` and a
  `c` written out lies in 0 to c - 1, and the value x + c of an unsigned type, x a node of the facts, does not
  exceed what the facts bound x by even when nothing bounds it from below (`iv-up`).
- **Memory of the heap when an error leaves.** After each type that holds an `own` (and is not `:univ lin`) `drop-pass` writes a function `drop%T` into the
  text; `emit-drop` frees a value of any such type. Where a call or a form may raise, `clean-on` and `clean-off` catch the error jumps, free the variables
  that `lin-escape` finds live (tlev from 4100 on), and let the error go on; `throw-now` does it for `raise`. With `why` a line `U` for each says what is
  freed, by which `ki-check code` reads the same from the source; two `nop` before the call are its mark in the code. A program of the store and a library get the functions
  for the types they name.
- **Arrays of values with an `own`**: `(at a i)` is `gen-at`, `dropa%` (added with `arr%` in `add-runtime`) frees the elements and the array; in it `take%` and `free%` are `get` and `unbox`
  without the checks that keep others from copying or losing such elements. An argument that waits for those after it is a variable named by the place 1 (`hold-arg`), so
  that it is freed with the others; `ki-check` calls it `%` (`inTurn`).
- **Errors in separate compilation**: the number of an error of a declared type is that of the type in a whole program (`err-tag`), and in units and libraries
  one made of its name (`err-num`), for there each has its own numbering. The heads of a library say the effects that were inferred (`kl-found`).
- **Regions**: the number of a region says which one it is in: the parameters of the function first, then each one opened (`rg-out`). `rg-fit` says whether a value of one region may stand where
  another is asked for, `join-rg` what two paths give; `bind-region` takes for a region parameter the shortest of the regions of the arguments, but for those that must be exactly it (`rg-exact`, `rg-mark`:
  a region given by name, what lies behind a unique borrow, function types).
- **Borrows as type arguments**: what the type parameters of a call hold is of the region 998 of its signature (`arg-rgn`, `rg-slot`), and a type parameter in a
  copy has that region too (`parse-type`, `fnty-gen`). A field that is a borrow gives that borrow (`gen-dot`, `gen-deref`, targs 1191).
  A field lent for a body (`slice`, `slice-as`, `split`) is put in a variable without a name (`fld-take`), and noted (`fld-lend`, targs from
  150000000): a use of its struct is then allowed where it is a field apart from all that are lent (`fld-free`, asked by `use-var`).
- **Which macros a module sees**: `imports` notes which module imports which (`imp-note`, targs from 170000000), and before the macros are read `vis-make` makes of it a row of bits for each
  (mt from 357400000). A call is expanded only where the macro is seen (`row-sees`; `mac-pass` counts the lines of `;` and byte 1), a word of a template is looked up from where it is written (`mac-sees`).
  A macro stays in the text as a function over trees, so a call of one not seen finds that: `hidden-macro` reports it as an unknown name, and `macro-hint` says what to import. With a library under the program (`with LIB`) all are seen.
- **Invariants of types** (`:inv true` of a `defspec`; SPEC, "Top-level forms"): a pass over the text after the expansion of
  macros (`inv-pass`, before the runtime is added) writes `(f p)` into `:pre` and `:post` of the functions it concerns, and
  notes what it wrote in the map of the state as an expansion, so places in reports are those of the source. All that comes
  after — the prover, `why` and so `ki-check`, libraries, units, `kic hash` — sees conditions like any others.
  The loops of these functions get it as `:tinv (and true (f p)…)` (`inv-loops`), a second invariant beside `:inv`: not shown, it is
  dropped alone and without a report (`tinv-fail`), and not used where `p` names something else (`tinv-seen`).
- **Two fields together:** what is known of one field against another (`n <= m`) is kept after an `if` of which one branch writes,
  and after a loop where the loop shows it at its end (`cells-note`, `cells-cond`, `cells-merge`).
  Which nodes stand for cells is a set of any size (`mask-new`), kept for each branch.
- Numbers with a point have eight externs that are each one instruction: `f64-bits`, `bits-f64`, `f32-bits`,
  `bits-f32` (none: a number is held as its bits), `f64-sqrt`, `f32-sqrt`, `f64-fma`, `f32-fma` (on x86-64 FMA3).
- `get-u64 b p` (`prim`): two checks, that `p` is at most the length and that 8 bytes are left, then one load. It is told in `ki-check code` step by step, not known by its bytes.
- `slice2` (`gen-slice2`): as `slice` twice (`part-chk`, `part-in`, `part-out` are shared), and before that the check that `j - i - n` elements are 8 bytes or more. The length of `y` is written first and put back last: where `i` is 0
  that of `x` lies in the place of the length of `a`, which the checks read. No memory, no call of the system. The code is told in `ki-check code` step by step.
- `(oom)`: the word 0 with the type 97. What an `oom` that is caught holds is not told and never read.
- `f32-axpby y i a x j b n` (`prim`, word 5: a name of 9 letters, known where it is declared `extern`, `call-word`): the checks, then a loop known by its bytes (`axpby` in `X86.lean`), four elements at a time with SSE2 and NEON, one at a time on RISC-V.
- `f32-vaxpby y i a o x j b n` (word 6) and `f32-copy y i x j n` (word 9): the same, a check for each array and then a loop (`vaxpby`, `copy`).
- `u64-move`, `u64-copy`, `u64-fill`: the same way; the loop of a move goes up or down, as the parts lie.
  AVX2 is not used: the state it is for is larger than the caches, and there it gains little.
- For ciphers: `aes-mid`, `aes-end`, `clmul`, `clmul-hi` and `cpu-aes` (`prim-aes`; the code: `examples/aes.s`). Their operands that are variables or numbers are
  not saved on the stack, as those of a call.
- For long numbers: `mul-hi`, `bit-len` and `div-wide` (`prim-aes` too; the code: `examples/wide.s`). They touch `rax`, `rbx` and `r12` only, so a function with them keeps its variables in registers.
- **What a program takes on trust:** `kic check prog.ki trust` or `kic TARGET prog.ki OUT trust` reports each `admit`
  and `device` (`trust-say`: from the last pass and the copy that trusts `:pre`, once per function) as
  `(trust :kind admit|device :line :column :form)`, and at the end `(trust :admits N :devices M :checks C :left-out P)`.
  What this means for a program: docs/trust.md.
- **Doubting the prover:** `kic TARGET prog.ki OUT doubt` keeps every check that was shown needless (`kept`). One that
  fails when the program runs says `ki: the prover was wrong (exit 4) at line N`: the prover made a mistake, or an
  `admit` is false (with no operating system only the exit code 4 says it). All else is as without `doubt`: the same
  checks are shown, calls go to the same copies, and a `:total` function stays one.
- **Showing it a second time:** `kic TARGET prog.ki OUT why` writes no program: OUT is the text with macros and imports
  written out, and the error stream gets a line for each check of the last pass (`why-say`), `W PLACE COPY INST OK`: its
  kind (`+ - * / %`, `g` get, `s` set-at, `c` cast, `p` the `:pre` of a call, `v` that of a call through a value, `F` a
  function begins), the byte of its form in the text, 0 in the copy that trusts `:pre` and 1 in the other, 0 or, in a
  copy for type arguments, its number, and 1 if the check was left out. `T N TYPES` says which types copy N is for, `S N` where in the text
  what kic has added begins (its types have the first numbers, which errors carry). `G PLACE COPY INST TYPES`: the name there is a function with type parameters used as a value, or a variant that carries nothing, whose types a later place told. `ki-check` (`proof/`, in Lean) shows each of these again from the text alone, and that the functions without `div` end.
  What it is worth: docs/trust.md.
- **`ki-check code FILE TEXT LIST`** compares the machine code of a program (written with `names`; for x86-64, AArch64 or RISC-V) with its source
  (docs/trust.md); with `show` it says of a function it refuses where the code and the source part. A change of how `kic` writes code that
  `proof/Ki/Code/` does not know is refused there: `examples/build.sh` then says so.
- **What a program needs of the system from its start** (memory, threads, the end, the message of a stop, `print-*`) are pieces of machine code that `kic` does not
  have in itself: it reads them from the file of the system, `(piece NAME "x86-64" "arm64" "riscv64")`, and
  knows only their names and what is in which register (`sys-load`, `emit-piece`). The sources are `examples/*.s`.
- **The target is ARCH or ARCH-SYSTEM**, and `kic` knows no system by name: `arm64-virt` means the file `virt-start.ki`, a target without a system `linux-start.ki`.
  A new board or system is a new file, in `lib/` beside the program too; `kic` stays as it is. In such a file `(from FILE)` says where the pieces are that it does
  not give, and `(fn NAME "types" "x86-64" "arm64" "riscv64")` is a function that a program may declare `extern`: a name of up to 8 letters, the types first of the
  result, then of the parameters (`n` a u64, `u` unit, `a` a `(&! (arr u64))`), its code with the arguments in x0.. / a0.. / rax, rbx, rsi, the result in the first; its
  effect is `dev`. A `!` before the types: the program must have the function `interrupt`. All `hw-*` are such functions. `(num NAME x86-64 arm64 riscv64)` is a number,
  and where everything lies in memory is said by numbers: for a machine with no operating system `arrays`, `cells`, `values`, `val-end`, `stack` ... in `virt-start.ki`, for
  Linux `base`, `mem`, `mem-end`, `slots`, `live-end` in `linux-start.ki`. In a hex text `{NAME}` is the code of a piece read before and `{4=arrays}` the instructions that put
  the number into register 4. What is read first counts, so a machine with 512 MiB of memory is a file with `(from virt-start)` and other numbers, nothing else.
  A system that has the number `skip` is one with no operating system. On arm64 and riscv64 the program lies below 2 GiB (Linux) or 4 GiB; on x86-64 it also
  writes the 4 bytes before 0x800000.
  Modules are looked for in `lib/` of the directory of the program and those above it, in the directories of `KI_LIB`, and beside `kic` itself (`../lib/ki`, `../../lib`, `lib`).
- **`os-call` is all that is known of a system:** the call and its six numbers go into the registers where the processor's convention wants them
  (examples/call.s). `os-open` and the others are functions of `lib/linux.ki`, which `kic.ki` and `kis.ki` import too; that they stay within the
  arrays they are given is written there, in Ki.
- **Names of the functions for perf and gdb:** `kic1 x86_64 prog.ki out names` writes the same program and after it,
  not loaded, an ELF symbol table with section headers (`sym-write`): each function `f` at its copy that trusts `:pre`,
  and `f.chk` at the copy that trusts nothing where there is one; a copy for type arguments is `f.N` (and `f.N.chk`), N as in the lines `T`
  of `why`; value entries are counted in the function before them. Not for a program with no operating system, nor for one put together from units.
- **No operating system:** `kic1 riscv64-virt prog.ki out` and `kic1 arm64-virt prog.ki out` make a program for the
  machine `virt` of qemu, run with `qemu-system-riscv64 -M virt -bios none -m 2G -nographic -kernel out` or
  `qemu-system-aarch64 -M virt -cpu cortex-a72 -m 2G -nographic -semihosting -kernel out`. The memory is laid out
  as on Linux, moved to where the RAM is (from 0x80000000 / 0x40200000; 2 GiB of RAM are needed, or a file with other numbers, above). The start-up
  code (the piece `start` of `lib/virt-start.ki`) sets the stack (argc 1, an empty argv[0]), turns on the FPU (and on AArch64 the MMU with the
  identity map, so that memory is normal memory), and takes the system calls of the program in a handler of its
  own: exit ends qemu with the code (the test device of RISC-V, semihosting on AArch64), write puts the bytes on
  the UART (on RISC-V each when the UART can take it, LSR.THRE: qemu drops bytes written sooner when its output is slow), any other returns -38 (there are no files, no arguments, no sockets); any other exception ends qemu
  with 99. A driver is written in Ki with `device` (SPEC.md, "Devices"): `examples/virt/hello-riscv64.ki`,
  `examples/virt/hello-arm64.ki`.
- **Timer and interrupts with no operating system:** four externs reach the processor — `hw-time` (its counter),
  `hw-freq` (how fast it counts), `hw-alarm t` (the timer interrupt becomes pending when the counter reaches `t`)
  and `hw-wait` (sleep until an interrupt is pending, `wfi`), all with the effect `dev`. The start-up code enables the
  timer and external interrupts, but unless the program asks (`hw-irq`, below) they are not taken: an interrupt only wakes `hw-wait`, and the program asks
  the interrupt controller what came, as an event loop (no handler runs in the middle of the program). The
  controllers (PLIC, GIC) are driven in Ki with `device`: `examples/virt/clock.ki` (ticks of the timer, one program
  for both machines), `examples/virt/echo-riscv64.ki` and `echo-arm64.ki` (an echo woken by the interrupts of the
  UART). On a Linux target the four are refused (`E-COMPILE`).
- **An interrupt handler** (all arm64 and riscv64 targets with no operating system): the function `(publish (defn interrupt :in
  ((cause u64)) :out (r unit) :eff (dev) :body …))` of the program, found by its name. It has no effect but `dev` (its loops
  have `:dec`: it ends) and no regions; anything else is refused. `(extern hw-irq :in ((on u64)) :out (before u64) :eff (dev))`:
  from `(hw-irq 1)` on an interrupt calls it, wherever the program is; from `(hw-irq 0)` on one only wakes `hw-wait`, as before, and
  so it is at the start. The result is what it was. A program that uses `hw-irq` without such a function is refused. The
  cause is that of RISC-V on both: 2^63 + 7 the timer, 2^63 + 11 another (ask the PLIC or the GIC which), 2^63 + 3 a hart that
  is done. It must see to it that the cause is gone (the next `hw-alarm`, the byte read), or it is called again at once. All
  registers are kept, those of the floating point too; it runs on a stack of its own (380 KiB on arm64, 8 MiB on riscv64) and is not interrupted itself:
  `(hw-irq 1)` in it does nothing.
  With the program it shares 512 words, 0 at the start: `(hw-get i)`, `(hw-swap i v)`, `(hw-add i v)` give the word as it was, in one
  step (`:in ((i u64) (v u64)) :out (before u64) :eff (dev)`; `i` counts round). To sleep until the handler has
  done something: `(hw-irq 0)`, look at the word, `(hw-wait)`, `(hw-irq 1)`, again; what comes after the look still wakes
  `hw-wait`. `hw-user` turns `hw-irq` off: an interrupt then ends the user's turn. `examples/virt/ticks.ki`.
- **Boards:** `kic arm64-rpi4 prog.ki kernel8.img` makes the file that the firmware of a Raspberry Pi 4 loads (put it on the
  card next to the firmware, `arm_64bit=1` in `config.txt`; or `qemu-system-aarch64 -M raspi4b -nographic -kernel kernel8.img`).
  Write goes to the UART of the pins 14 and 15 (PL011, 115200 baud), devices are at their own addresses (0xFE000000 and up, the
  GIC-400 at 0xFF841000), memory is seen from 0x40000000 on: address `a` there is the physical `a` - 0x40000000 (a device that
  reads memory itself wants that one). 944 MiB are there for arrays; a program that takes more stops with 99.
  `kic riscv64-sifive prog.ki out` is for the HiFive Unleashed (`qemu-system-riscv64 -M sifive_u -smp 5 -bios none -m 2G -nographic
  -kernel out`): the program runs on hart 1, as hart 0 has no floating point; `hw-start` has the harts 2 to 4, and its done hart
  wakes hart 1 (`msip` at 0x2000004); the UART is at 0x10010000 and takes words of 4 bytes; `hw-user` uses entry 7 of the PMP, so
  `hw-pmp` has 0 to 6. On both boards exit writes a line `exit N` to the UART and the processor sleeps. Both were tried in
  qemu only, not on the boards. Start-up code: `examples/virt/rpi4.s`, `start-arm64.s`, `start-riscv64.s`.
- **User mode with no operating system** (riscv64 only, for now): `(extern hw-user :rgn (r) :in ((ctx (&! r
  (arr u64)))) :out (cause u64) :eff (dev))` runs code in user mode with the registers in `ctx` — `x0`…`x31` at 0…31,
  the pc at 32, `satp` at 34 (0: no translation; else a page table the program made, of the mode that `satp` names: Sv39, Sv48), `f0`…`f31` at 35…66 and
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
- **Several harts** (riscv64-virt; on riscv64-sifive with other numbers, below; qemu `-smp N`): the program runs on hart 0; the start-up keeps the
  others waiting, each at its mailbox (the page at 0xF0000000 + 4096·h, its stack at the top of it), asleep (`wfi`)
  until its software interrupt. `(extern hw-start :rgn (r) :in ((h u64) (ctx (&! r (arr u64))) (i u64)) :out (ok u64)
  :eff (dev))` gives hart `h` (from 1 on) the registers at `i` of `ctx` (68 words from there, laid out as for `hw-user`)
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
  the machine is reset (`hw_call` in `boot.s`; that is 8: also the code of the program is then read and run only, and
  nothing else runs in ring 0; `examples/x86/lock.ki`), and the registers and the memory of devices: `(hw-call 9 a kind)` is where the program
  finds the physical address `a`. Kind 0: below 512 GiB `a` + 0x8000000000 as ever, above that not cached; 1: never cached; 2: write-combining (the memory of a video card;
  its writes are out in order only after an instruction that waits for them). A view other than `a` + 0x8000000000 shows the whole GiB of `a`, up to 512 of them in all; 0 if that cannot be:
  the processor has no such address, or there is ordinary memory in that GiB. Not `hw-pmp`. `examples/x86/user.ki`; the tests:
  `sh examples/x86/test.sh`.
- **Names in the store:** `kic1 hash prog.ki names` writes, for each definition (its modules and macros included), its
  name and the hash it has in the store (SPEC.md, section 2), a line each — the same as `ki hash prog.ki` gives. The canonical text is that of `canon` in `old/rust/src/store.rs` (`cn-walk` binds
  as `analyse` in `old/rust/src/scope.rs`, `cn-ser` writes); the hash is BLAKE2b-256 in base32, as in `lib/hash.ki`.
  `kic1 hash prog.ki out text` writes the canonical texts instead. A float with more than 15 significant digits,
  or below 1e-307 or from 1e308 on, is refused: Rust writes the shortest text of the nearest f64, which kic does
  not compute yet.
- **A program from a store:** when SOURCE is a store (a directory with `names` and `objects/`, as `ki -s DIR` makes
  it), `kic1 TARGET STORE OUT` builds the definition bound to `kic-main` (else `main`) and every definition it refers
  to by hash, each before those that refer to it (`sl-load`). A definition is written with its own name, so two
  definitions of one name cannot both be taken (kic says so); a float the store writes with all its digits is
  written with an exponent.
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
  values were compiled before, trusting it). Not for `arm64-virt` and `riscv64-virt` yet. A change of one small function of `kic`
  compiles some twenty units again in a second instead of all in twenty.
- **`:inline true`** (`inl-note`, `inl-pass`): a step of its own on the text, after the macros are expanded and before anything is read. `inl-note` finds the functions, those that lead to no circle, and which may be written
  in place (`inl-may`, `inl-free`: the names of the body that it does not bind may be names of nothing that another such body binds); `inl-pass` replaces the calls (`inl-fits`, `inl-write`), pass by pass until none is left. A parameter `x` becomes `x%N` as
  a name of a macro does: `(let ((x%N (the T a))) …)`, for a borrow `(borrow a x%N …)`. In `:pre`, `:post`, `:inv`, `:dec`, `assert` and definitions other than functions the calls stay. Each is noted in the map of the expansions, so an error is shown at the call.
  In a library (`lib`) such a function keeps its text, as a macro does.
- **Again: only what changed.** `kic TARGET SOURCE OUT again` builds the same program as without `again`, byte for byte, and keeps what it
  found beside it in `OUT.kept`; the next time it compiles only the functions that changed and those that depend on what changed in them,
  and says how many it took over. A kernel of 300 KB is built again in half a second instead of nine, kic itself in three instead of fifteen.
  `kic TARGET SOURCE OUT times` (a full build) says how long each phase took and which 30 functions took the longest, and how many bounds their proofs looked at. `regs` in its place says which large functions have variables in registers on x86-64, and what keeps the others from it.
  `again names` puts the names into the program too; `again why` says of each function that was compiled why it was not taken over. Macros, the functions they call when they are expanded, and functions with type parameters are compiled each time.
  A function is taken over if its text is the same, so are the heads of the functions it names and the types, specs and lemmas they need
  (`ag-choose`), and what was learned of those functions is what it was: effects left out, whether `:post` was shown, recursion
  (`ag-check`, after the passes; where it is not, their callers are compiled too). In its code only the calls, the addresses and the lines
  that stops tell depend on where it lies: they are noted as they are written (`ag-log`) and made right (`ag-take`). A new type before the
  others, another target or another `kic` means that all is compiled. If there is an error, the last good build stays the one kept.
  Not with the other last arguments (`why`, `names`, `lib` ...); `OUT.kept` may be deleted at any time.
  Every function begins at a multiple of 8 (`fn-align`), so that its code is the same wherever it lies.
- **Libraries: compiled once.** `kic TARGET LIB OUT lib` compiles the definitions of `LIB` (no `main` needed) as a
  unit compiles its function, every copy of each, into a file of a library: a table of the functions and the
  offsets of their entries, the heads of `LIB` (each function only up to `:body`, as in a unit; whole those that an expansion
  may compute: the macros, the functions with the effect `expand`, and what these name, `kl-whole`, but not what stands only in a template, which goes into the text: `kl-runs`) and the code. `kic TARGET SOURCE OUT with LIB` reads the heads before
  `SOURCE`, compiles `SOURCE` as a unit, puts the code of the library first and that of `SOURCE` after it, and makes
  each call of a function of the library go there; `kic check SOURCE with LIB` checks `SOURCE` against the heads. A
  library is for one target (kic says so otherwise). The lines of an error are those of `SOURCE`. A session that
  compiles many small programs against the same definitions reads only their heads each time: an operating system
  in Ki that compiles each form typed against a large library (some 250 functions) does it in 0.9 s instead of 2.1.
  Of the heads only those the source needs are compiled with it: every one that is not a function or a macro (a type, an extern,
  a spec), and each function or macro whose name is a word of the source or of a head kept, and so on. A small program against a library of 250 functions is compiled in 15 ms instead of 36.
- **A library on a library.** `kic TARGET SOURCE OUT lib with LIB` compiles `SOURCE` against the heads of `LIB`, as
  `with` does, and writes a library that is both: the code of `LIB` and then that of `SOURCE` (its calls into `LIB`
  linked), the table of `LIB` and then the functions of `SOURCE`, the heads of `LIB` and then those of `SOURCE`. So
  definitions are added one at a time, each compiled once, and a program is compiled against the last library. A
  function of `SOURCE` of a name `LIB` has takes its place in the table: programs compiled against the new library
  call it, while the code of `LIB` keeps calling what it called (a later definition hides an earlier one: `kl-hide` leaves the head
  of the earlier one out; the same for macros). A type or a `defspec` may be defined anew too: a line of `;` and byte 2 between the heads tells which
  library each is of, and a name in the text of a library never means a later one (`later-unit`). A macro of
  `SOURCE` cannot call a function of `LIB` that the heads hold only up to `:body` (a library with no macro). A session
  can be kept so: each definition is compiled once onto the library of all before it.
- **Code for a program that runs.** `kic TARGET SOURCE OUT code ADDR with LIB` compiles a function that a program made `with LIB` takes in with `load-fn`
  (SPEC.md, section 9): `main` of `SOURCE` has no parameters and no effects, and gives the function. The code is linked to lie at `ADDR` (decimal, a multiple of
  4096 from 1342177280 on, after the code of the program and within 128 MiB; 1409286144 is 64 MiB on), so that it calls the functions of `LIB` where the program has them. Without `with LIB` it is for a program
  made without a library. `SOURCE` has no `:slot` of its own, and the type of its `main` names none of its own types (`ty-hash`). If the functions of `LIB` count their steps (`guard`), so do those of `SOURCE`.
- The program starts at `kic-main`, or at `main` if there is no `kic-main` (as for `ki run`); its result is the
  exit code. `examples/kj.ki` (a small jq) is a program built both ways; it imports
  `buf`, `fmt` and `bytes` from `lib/`.

**What a signature leaves out** is written out before the program is compiled, so that everything after it (the checks, `kis`, `ki-check`, a library)
sees whole signatures. Regions: the pass over the text that writes out the flat forms (`flat-pass`) also writes the regions of borrows and `:rgn`
(`sig-rgns` lists them, `sig-put` writes). Effects: the same pass leaves `:eff (~ …)` with 500 bytes of room; each pass of the compiler adds what the
body does to what is known of the function (`eff-more`, four words a function in `feff` from 393216 on) and there is one more pass while something is
new; then `eff-text` writes the effects in that room, and the last pass checks them as if the author had written them. A function
that is given where a function type asks for more effects takes those (`fn-fits`). `div` is not taken in by a `:total` function, so it is reported. If the names of the effects do
not fit in the room, the function must write its `:eff` (`E-SHAPE-FIELD`).
Types of numbers: a value of `let` or `loop` that says nothing of its type (`lt-val`) gets room around it for `(the u64 …)` (`lt-rooms`, a pass like `inv-pass`). Before closures are taken
out, and after each depth of them, `lt-pass` compiles the definitions that have one, for nothing but this: such a variable is of type 6, as a number written out is, and where its
place asks for a type of number, or the other operand, the other branch or a value given by `recur` has one, that is written into the room (`lt-told`); what one
variable learns another learns in the next round. Then all that pass found of the program is forgotten (`clo-reset`), and the program is compiled as one with the types written. What is said of a number without a type is not reported in that
pass (`diag`): the next one reports it if nothing told. A program without such values costs nothing; `kis` with its 300 types left out takes 0.87 s in place of 0.61.
The place `kic check FILE LINE COL` asks about is looked for through the map of the passes (`lt-place`), since they move the text of a line on.

## Closures

A function with a parameter of the type `(fn (T…) R)` (bit 40 of the effects of the entry in `fnty`) is a pattern: `is-tmpl`. After the text is prepared and before the passes, `clo-pass` takes the
closures out of it. It compiles the program once with the notes on (`clo-on`, `targs` from 400000): a pattern has only its head compiled, and a closure is compiled where it stands (`gen-clo`), for its
types, the regions it names and the variables it uses (`has-local`, `find-region` mark them). At the end of such a call `clo-site` writes, into the upper part of `buf`:

- `F%cNxI`, closure I as a function (`clo-lift`): what it takes comes first among its parameters;
- `W%cN`, the function called without its parameters that are closures (`clo-copy`, `clo-body`): what the closures take takes their place, and `(f x)` is a call of `F%cNxI`;
- the call of `W%cN`.

`clo-write` puts them into the text, before the definition the call is in, and notes them in `xmap`; a body keeps its place, so that an error or a stop in it has the line where it was written. This is
repeated while there are closures left (one in another, those in a pattern). Then the patterns are blanks, and the rest of `kic` and `ki-check` see ordinary functions. Their regions are `%qN` (parameters
of F) and `%rN` (opened in F, N = 100 times the round + the number): a region of a smaller N outlives one of a greater (`made-num`, `rg-out`), and each call is checked for that (`made-order`).
The field `:is ((name type)…)` says what the names of types and regions in the body, which is copied as it was, mean there. Names of that kind cannot be written in a source (`tops-ok`).
What the facts say, where the closure stands, of the integers it takes and of the lengths of the arrays (`clo-facts`: the bounds of each, and of each two of them) is
written into `:pre` of `F%cNxI` and of `W%cN`; so it is proved at the call and known inside, and `ki-check` sees conditions like any others. A round is repeated until its passes find nothing
new, as a first pass believes more of a loop than may hold.

A type of closures, `(deftype T :rgn (r) :body (fn (A…) R))`, is written by `sto-pass`, before the flat forms are, as an enum with one variant `c%z`, a pattern `T%mk` that takes a closure and gives a `T`, and
a function `T%do` that takes a `T` and the arguments, with one arm, `%never`. `(T f)` is a call of `T%mk` and `(h x)` one of `T%do` (`sto-fn`). `clo-site` makes no copy of `T%mk` (`sto-site`): `F%cNxI` is
written as for any closure, but without facts, the call becomes `(T.c%N taken…)`, and the variant and the arm that calls `F%cNxI` go into blanks kept for them (`sto-room`). At the end `c%z` and its
arm go (`sto-tidy`), if there is another. The regions of such an `F%cNxI` are `%sN`: none is known to outlive another, as nothing is known where it is called. `kic hash` hashes the type as it is written
(`sto-kept`).
`kic check` and `kic hash` also compile a pattern as it is where that can be done (`clo-alone`); `kic hash` hashes the text with its closures (`rooms-back` puts the effects found into it).

## The code of an expression

The value of an expression comes into `x0` (`rax`, `a0`), the left operand of an operation into `x1` (`rbx`, `a1`). One pass writes the code as it reads the source; what it need not write it takes back
or puts off, by what it noted of the last few instructions (`vbits` 40 to 66, described above `win-cut`):

- A variable, a number, and a variable plus or minus a number (where no check is left) are not saved on the stack while something else is computed: a *tok* says how to have the value again, and it is
  loaded where it is needed, into the register it is needed in (`tok-push`, `tok-r`, `pop-arg`): the left operand, the array and the index of `get` and `set-at`, up to 8 arguments of a call, the new
  values of `recur`. There a variable of the loop that has its new value by then is saved after all, and one that stays as it is is not touched.
- A right operand that is a number stands in the instruction, if it fits (`bin-side`, `imm-op`, `sh-imm`); so does the size of an element of 1, 2, 4 or 8 bytes in its address (`arr-at`).
- The condition of an `if` that is a comparison is the jump itself (`cmp-op`, `if-cut`, `jump-if`). In `and` and `or` it is a value, as a jump there leads into the next one.
- `(if c 1 0)`, where `c` is a comparison of integers, is the value of `c` itself, without a jump (`if-plain`, `if-flat`): what the two ways say of the bounds is found first, as for any `if`, then their code is taken back. So a carry, `(if (< s a) 1 0)`, costs the same whatever it is.
- The bounds from a node to all others (`bf-block`) are kept for some 200 nodes. Each block knows with how many facts, variables and applications it was found; of what came later only that is looked at (`bf-more`), and all is found anew only where a bound to something older improved. `fact-low` notes each write of a fact, so that blocks found with facts that are gone are dropped (`bf-sync`).

Nothing is taken back from before a place a jump leads to (`win-cut`). On AArch64 and RISC-V the first six variables of a function are in registers (`rslot`); on x86-64 all are in the frame, and up to
four of them in registers too (below). `ki-check code` compares all of this with the source like any code.

On x86-64 also (`vbits` 5000 to 5907):

- A value that is saved while something else is computed goes to the stack at first (`push rax`, with room after it). Where it is needed again, if a register of `r12`, `r10`, `r9`, `r8` was not named since,
  the `push` becomes a `mov` into that register and nothing is read from memory (`tp-before`, `tp-regs`). A call, a piece of code whose registers are not known and numbers with a point keep it on the stack (`tp-off`).
- Up to four variables of a function are in `r11`, `r10`, `r9`, `r8` as well as in the frame (`cv-start` to `cv-hop`, `vbits` 5910 on): those that are loaded most often, a load in a loop counting 8 times more and in each loop within it 16 times more, and at least four times more
  often than there are calls; what is stored to a variable that is not one of a loop counts half against it, a load that is taken back not at all, and the loads of one of a loop count twice. What stands in an `if` counts half, in two `if`s a quarter, down to a sixteenth, a load and a call alike. A few ready pieces of code (`dot` over `i8`, a thread) use
  these registers themselves and keep a function from having any: `kic TARGET SOURCE OUT regs` says for each large function how many it has, or what keeps it from them (`cv-tell`). A load is then a `mov` between registers; a store goes to both places; after a call all are loaded again. So nothing else in `kic` knows of it, a stop or a handler
  finds everything in the frame, and an argument may go into such a register just before a call. The choice is made from the pass before, so the first pass has none. The gain is not the load, which the processor makes cheap, but that what one
  round of a loop leaves to the next no longer goes through memory: the benchmarks of two interpreters of some 9000 lines run 1.05 to 1.5 times faster on a Zen 3, a program with many calls (`kic` itself) 1.02 times.
- What variable `rax` holds is noted (`hand-note`): loaded again right after it was stored or compared, it costs nothing. It is known again too if what was loaded over it is taken back (`win-back`). So
  `(let lo (*% x y)) (let s (+% lo u))` neither stores `lo` nor reads it.
- A variable in a register is named in the instruction itself where it is an operand of an operation or a comparison, the array or the index of `get` and `set-at`: `add rax, r9`, `cmp r11, [r10]`, `mov rax, [r10+r11*8+8]` (`cv-use`, `pop-in`, `hand-in`).
- `(+% x (if (< a b) 1 0))` with `<` of numbers without a sign adds the carry of that comparison: `cmp a, b; adc x, 0` (`carry-add`). The inner loop of a product of long numbers runs 1.3 times faster with these three.
- The offset of a field and the head of an array are in the address of the instruction that loads; so is the register of a variable, and what would be loaded into `rax` only to be moved on is loaded where it goes (`tp-before`, `xa`).
- An index is compared with the length of its array in memory (`cmp-len`).
- A `let` whose variable is never read from the frame, as its value is still in `rax` each time it is wanted, is not stored (`st-let`, `st-read`, `st-end`). Known from the pass before.
- The address of an array in a field of a struct that a parameter refers to, `(. m h)`, is a variable too, if nothing in the program replaces an array in that field (`set!`, `grow!`, or `swap!` of a whole struct with arrays). It takes part in the
  choice for registers; only if it is chosen is it loaded, once, where the function begins (`fa-dot`, `fa-start`, `fa-off`). Not in a unit, which does not see the rest of the program. In a small loop this leaves out one instruction in six; the time
  of two interpreters did not change, as the processor makes such loads beside the rest.
- An `if` on `<`, `<=`, `>`, `>=` of numbers with a point jumps on the flags of `ucomisd` (`fop`, `jump-if`): no answer 0 or 1 is made first. Where one of the two is no number the condition does not hold, as before.
- `f64` and `f32` to a whole number without a sign: one `cvttsd2si`, and only if its answer has the sign bit the long way for numbers from 2^63 on.
- A `match` over integers with four arms or more whose patterns are numbers, the greatest of them below 64 + 8 times their count, jumps by a table that lies in the code after the jump (`sw-arms`, `sw-head`, `sw-rest`):
  one comparison, one load. The numbers may stand in any order; what no arm takes goes to the default. `ki-check` reads the table as the chain of comparisons it stands for.

## Limits

`kic` compiles a whole program at once. Its tables lie in memory that Linux gives only when it is touched, so they are large and a small
program does not pay for them; the memory of the machine ends before most of them do.

| What | Limit |
|---|---|
| source text, with what macros and imports add | 512 MiB |
| emitted code | 1 GB; on AArch64 a call reaches 128 MiB (else `E-LIMIT`); a jump inside a function goes any distance (by way of islands, `isle` in `kic.ki`, where the machine itself reaches 1 MiB) |
| functions of a program; copies of generic functions | 1048576 each (2097152 functions with the lemmas and specifications) |
| types declared; their fields; variants | 479999; 16777216; 16777216 |
| types made from generic types; distinct function types | 1000000; 399900 |
| type parameters of a type or a function | 65535 |
| type invariants, lemmas; `defspec`s | 1048576 each; 2097152 |
| modules imported; macros; calls of them | 131072; 131072, each with up to 1000 parameters; 1048576 |
| what one expansion of a macro computes | calls 1048576 deep; 10^12 calls and rounds; 8 GiB of values; 512 MiB of text; 10000 passes |
| variables of a function | 1048574 |
| parameters of a function, arguments of a call, fields of a struct or of a variant, variables of a loop | 65535 |
| region parameters; regions and borrows in scope at a time | 65000; 65580 |
| closures in one call | 199999 |
| a value kept by value | 16 MiB |
| calls in each other, loops in each other; `if`, `match` and `try` in each other | 100000; 1000000 |
| names bound by a quantified formula | 65535 |
| what the prover follows in one function or lemma | 65536 applications of definitions, with any number of arguments; 500000 quantified formulas; 65536 facts in force; 1000 cells (fields and elements at a number written out); 1024 comparisons in one condition. Past them a proof is not found, never a wrong one |
| memory of a compiled program for arrays and `new` (then `oom`) | 16 TiB of addresses, pages given when touched (examples/room.s); 128 GiB where the machine has only 39 bits of addresses (RISC-V with Sv39); with no operating system about 1 GiB, on arm64 and riscv64 together with the cells of `box` |
| memory for the cells of `box` in use at one time (then exit 3) | 16 TiB after that for arrays; 48 GiB with 39 bits of addresses; with no operating system 256 MiB on x86-64, about 1 GiB together with the arrays on arm64 and riscv64 (arrays grow from below, cells from above). A cell takes a multiple of 16 bytes up to 1024, then 2048, 4096 … 65536; one array in it up to 8 TiB |
| memory for struct and enum values; the stack (then exit 3) | 4 TiB of addresses, 31 MiB with no operating system; a quarter of the memory of the machine |
| worker threads kept for `par` (beyond them a thread is made for one `par`) | 64 |
| branches of `par` running at the same time | addresses for some 65000 threads with the 47 bits of x86-64: what the system allows a program (`ulimit -u`, `vm.max_map_count`, `pids.max`) and its memory end before; a branch for which no thread can be had runs before the other one, in the same thread |
| memory of a branch of `par` in a thread of its own | 128 GiB for arrays, `new` and the parts `r` of `split`, 64 GiB for cells of `box`, 32 GiB for struct and enum values, 32 GiB of stack: addresses, pages given when touched. That is for the first 32 threads; the n-th has about 1/n of 4 TiB for arrays, half of that for `box`: 32 GiB for the hundredth, 4 GiB for the thousandth (examples/par-pool.s) |
| processors with no operating system | those that ACPI names, at most 4093 (x86-64); 4095, as many as the CLINT has (RISC-V) |
| programs with floating point registers kept (x86-64 with no operating system, element 35 of `hw-user`) | 512 in `examples/x86/boot.s` itself; any number where the kernel names 1024 bytes of its own for each |
| functions with `:slot true` | as many as functions |
| stack of a `guard` | as many bytes as its `mem`, 4 MiB at least (then its error 4) |

`(live-at T top x e c)` is what `lib/live.ki` is built on, and is meant for it alone: while `e` runs the cells of `(box e)` come from the memory below the
address `top` (examples/live.s), and `x` is a borrow of the value at `top` + 1024 (`_` for `x`: the value of `e`, a `T`, is put there); if `e` raises an error it goes on after
`c`. The address is taken on trust. A kept value has at most 64 GiB of cells and 64512 bytes of its own.

A program with `guard` in its text counts its steps: each function a few instructions at its entry and at each round of a loop (26 % in the
tightest loop there is). A library it is compiled against (`with`) must count them too, that is, have a `guard` in its own text; else
`kic` says so and ends with 1.

Past a limit it reports `E-LIMIT`, which limit it is and what to do ("more than 65535 parameters; pass an array"). Built from units (above), the
limits of the tables hold for each unit, a function with the heads of those it calls, and no longer for the program;
the emitted code stays within 1 GB.

## Any order of definitions

The first pass (`program-heads`) goes over the names of the types, then their fields, then checks them (`types-pass`, `fin-type`: no type holds itself by
value), and reads the heads of all functions without their bodies. Then come the passes over the bodies. In each, `rec-edge` notes who calls whom, and
at its end `rec-cycles` (Tarjan) gives the functions that reach each other one class. A call within a class is a recursion: `meas-down` compares the `:dec` of the
one called, its parameters replaced by the arguments, with that of the caller, in lexicographic order; without `:dec` in both the effect is `div`. A function of
the class used as a value gives `div`, too. A call of a later function goes to where that lay in the pass before: while one is called and any
function moves (`rec-moved`, `rec-still`), there is one more pass.

What a pass took on trust and does not hold (an invariant, a `:post`, a cell a loop does not change) is counted in `ngiven`; `defn-settle` compiles the function again in its place until it asks for nothing new,
and `copies-asked` compiles at the end of a pass the second copies (those that do not trust `:pre`) its calls have asked for, from the last function to the first. So the number of passes does not grow with the depth of the calls. The bounds `bf` found are kept for as long as the facts, the types and the applications they came from are the same (`bf-same`, `targs` from 3170000 on).
`drop%T` functions may call later ones the same way. `kic hash` takes groups with `cn-cycle`.

## Known differences from the Rust implementation

Both refuse the same programs with the same code, except:

- **Any order of definitions** (above), closures and what else SPEC marks as `kic` only: Rust, frozen at 0.7, refuses them.
- **Order of two errors.** When a program has two errors, the two implementations may report a different one
  first (their passes are ordered differently): macro names before macro bodies, function conditions before
  lemmas, names before types in conditions.
- **Arrays of borrows of arrays** whose elements are not `u8` or `u64` (`(arr (& r (arr u32)))`): Rust accepts,
  `kic` has no representation for them. Arrays of arrays in code are refused by `kic` (`E-TYPE`).
- **`:hint`** in a report, a string: where a parenthesis is likely missing or one too many. It is found by the indentation of the lines, in
  the form of the top that is wrong; `:line` and `:column` stay where Rust says them.
  `shut-hint` does so for text whose parentheses agree in number: a line in the column of a `(` still open. `say-fn-differ` says in what two function types differ.
- **Warnings** (`W-…`) are given by `kic check` only, not by a build.
- **Store operations** are not `kic`'s: `kis` (docs/kis.md) does them; `kic` reports `E-OP-UNKNOWN`.
- **Products in proofs.** The Rust prover knows `x·y ≥ 0` and that a product grows with a factor. `kic` brings terms with `*` to polynomials
  over the nodes its facts speak of (`pl-term`, kept as nodes of their own, so that equal polynomials are one node), and where the
  differences do not settle a comparison `pl-solve` looks for a contradiction in its opposite: facts as rows, elimination column by column with whole
  numbers (Fourier, Motzkin), then with squares and products of rows, then with equalities put in. Bounds: 32 terms, products of 4 nodes, 40
  columns, 480 rows, 8000 nodes in products in a function; past them the step is just not shown. It is asked only in programs that have a product, quotient or rest in
  a condition, so other programs are compiled as before. `ki-check` without `code` has means of its own and does not confirm every
  check left out this way: it names those as unconfirmed. Rust's `W-PROOF-UNPROVED` of a check also has `:goal` and `:known`; `kic` reports only the steps.
- A macro used where a `let` binds a name: Rust expands it there, `kic` does not.
- **Only in `kic`**: `(dot …)` over `i8`, `(dot a i b j n)` and `(dot a i sa si b j sb sj n)` (blocks of 32 with scales: Q8_0, and Q4_0 when `a` is of `u8`, two weights in a byte), `(dot f o t b j sb sj n)` (blocks of a GGUF file as they are: Q4_0, Q4_1, Q8_0, and on x86-64 Q2_K, Q4_K, Q5_K, Q6_K, Q2_0 and weights of one bit, in five loops of their own, `dot-q2k`, `dot-q45k`, `dot-q6k`, `dot-q20` and `dot-q1k`, chosen before the other), `(split a k l r body)` (`E-SPLIT`), `(slice2 a i n x j m y body)`, `(oom)`. The Rust
  implementation, frozen at 0.7, refuses them. Two functions of one name in a program are `E-NAME-TWICE`; there a call
  means the last one before it.
