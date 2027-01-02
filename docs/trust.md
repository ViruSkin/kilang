# What a Ki program can be trusted for

Ki is written to be written by AI agents, so it is built so that a program can be trusted without reading it
closely. This page says what that trust covers, what it rests on and where it ends. It is about programs built by
`kic` (docs/kic.md).

## What a program built by kic guarantees

Assuming the trusted base below is correct, every run of a program that `kic` accepted:

- **Has no undefined behavior.** Every index, overflow, division, `cast`, bound of `dot`, `split` and `slice` is
  either proved by `kic` or checked when the program runs, and a failed check stops the program (exit code 3,
  `ki: stopped (exit 3) at line N`). Memory is released with its region, so nothing is used after it is freed.
  A value is used once where its type says so, and the two branches of `par` share no array they can write.
  The exception is `os-call`, the way out to the system: it takes numbers, one of which may be an address (`os-place`), and what the system
  does there is not checked. The functions of `lib/linux.ki` keep within the arrays they are given: `os-read`, `os-write`, `os-dents` give
  2^64 - 1 and make no call if `at` and `n` are not within the array, `os-open`, `os-rm` if the path does not end within it. A program that
  declares `os-call` itself answers for it.
- **Meets the contracts that `kic` shows.** A `:post` that is shown holds when the function returns. A `:post`
  that is not shown is not given to callers, and `kic check prog.ki prove` lists it. Partial correctness only:
  a function that declares `div` may run forever.
- **Ends, if its effects say so.** A function without `div` has a `:dec` on each loop and recursion, and the
  decrease is proved.
- **Does not stop, if it says so.** A function with `:total true` has no check left: it stops only for want of a
  resource (SPEC §0, "Defining a function"). One with `:total memory` does not stop for that either, as long as the system gives
  the memory whose addresses it gave: Linux may kill a program when the memory of the machine ends.

A program can still stop for want of a resource: memory for regions (`oom` that it does not handle), for struct
values, the stack, or threads. This is said as `ki: out of memory`. Nothing is claimed about time, memory use,
or side channels.

## What it takes on trust from its author

These are the only places where a program's author can make `kic` believe something it does not check.
`kic check prog.ki trust` (or `kic TARGET prog.ki OUT trust`) lists each of them, with its line and the form:

- **`(admit p)`** — `p` is taken as true, and the checks it shows needless are left out. A false `p` can remove an
  index check, so `admit` voids the guarantee of no undefined behavior for the code after it. The function
  must declare the effect `admit`, and so must each caller up to `main`: a program without `admit` in `main`'s
  effects has none (write `:eff` in `main`, so that it is checked; or `kic check FILE trust`).
- **`(device d (u T address) body)`** — the address is believed to be that of a device whose registers are a `T`.
  A wrong address writes over memory. The effect `dev` marks the functions that do this. `kic` and `ki-check` both rely
  on it: what is read or written there is no memory of the program, so what is known of that memory stays known.

The list ends with `(trust :admits N :devices M :checks C :left-out P)`: how many of each, how many checks the
program has, and how many of them `kic` proved and left out.

A program cannot add an external function: `kic` knows its own (`os-call` and three more, the numbers with a point) and
uses its own signature for each, whatever the program declares. The file of the system (`lib/*-start.ki`, docs/kic.md) can give more (`hw-*`):
those are trusted as the start-up code is.

## What is trusted

- **`kic` itself.** Its checks of types, effects, linearity and regions; its prover, which decides which checks
  to leave out; its code for AArch64, RISC-V and x86-64; the code of its external functions. None of it is proved.
  Three parts of that need no trust where `ki-check` (below), which is proved, confirms the program: the prover (a wrong
  step leaves out a check that was needed), the machine code (a wrong instruction), and the types.
- **Macros and closures.** `ki-check` compares the machine code with the text of the program after its macros are expanded and its closures are written
  as functions (docs/kic.md, "Closures"). That this text is the program as it was written is looked at too, by
  `ki-check source prog.ki prog.txt LIB` (below): it is a second implementation, not a theorem.
- **The build of `kic`.** It is built from the seed `bin/kic-seed-x86_64.xz` by itself; stages 2, 3 and 4 are the
  same byte for byte, which shows that the seed compiles `kic` as `kic` does, not that the seed is honest.
- **The machine and Linux.** The processor runs the instructions as its manual says, and Linux behaves as it
  documents its system calls. No other process writes to the program's memory (a debugger, `/proc/PID/mem`),
  and the program does not open its own memory as a file. A file mapped with `map-file` that another process
  shortens makes the program end with a signal.
- **With no operating system** (qemu `virt`, the boards): the start-up code of `kic`, its handler of traps and interrupts, and that all registers are kept while the function `interrupt` runs.

## A checker that is proved

`ki-check` (`proof/`, written in Lean) shares no code with `kic`. It takes the program with its macros and imports written out, and the
list of the checks that `kic` left out, and shows each of them again by its own means:

~~~sh
(cd proof && lake build)                        # needs Lean 4; the release holds ki-check built
kic x86_64 prog.ki prog.txt why 2> prog.why     # the text, and a line for each check: what became of it
ki-check prog.txt prog.why                      # exit 0: all confirmed; 1: a line for each that is not
~~~

`ki-check source prog.ki prog.txt LIB` (LIB: a directory of modules) answers whether that text is the program that was written. It reads the source and its modules, expands the
macros with an evaluator of its own (`proof/Ki/Expand.lean`: all of Ki that a macro may compute, numbers with a point rounded exactly), writes the functions with `:inline true` in place of their calls (`inlineAll` there), and compares definition by
definition (`proof/Ki/Source.lean`): each closure with the function that `kic` made of it, each copy of a function that takes closures with that function, each condition with what was
written. A `drop%T` may do nothing but take apart and free. What the text adds and the source does not say (regions, effects and types of numbers left out) the check of types looks at. It is not proved: it is on trust as the
reading of the text is, but shares no code with `kic`, so an error has to be made twice to be missed.

What a core of Ki means is written down in `proof/Ki/Core.lean`. The theorem `checked_never_wrong` says: if the checker says yes to a
program of the core, no check that was left out would have failed, for any arguments, any memory and any number of steps.
So its search and its rules need no trust, and neither does the prover of `kic`: a program that `ki-check` confirms does not rest on it.

It also shows that the functions without the effect `div` end: that each loop with `:dec`, and each call of a function that may come back to the caller, makes its measure smaller
(`proof/Ki/Ends.lean`; the theorem `checked_ends`: there is a number of steps after which the function is done, for any arguments and any memory that satisfy its `:pre`). The last line says how many
it showed, `shown to end 210 of 210 functions without div` for `kic` itself, and a line `not shown to end: NAME` names each of the others; the exit code does not depend on it.

It takes no fact from `kic`. A check that the list does not name counts as left out; a function that it cannot read, or that is called
and not in the list, is a refusal. What it cannot show it reports; that is no proof of a mistake, but it is worth a look.
It confirms every check left out in `kic` itself (12741) and in `kis`. Not shown: what needs that arrays of different types are different arrays, and (it takes too long) programs at
the limits of size, with 1000 variables or 250 loops in each other.

What a program confirmed by `ki-check` still takes on trust:

- Lean; `Core.lean` (331 lines), that it says what Ki means; `Read.lean` (about 1500), that it turns the text into the core rightly;
- that `kic` was right about types, effects, linearity and regions, unless `ki-check types`, below, confirms them: a unique reference is believed to be unique; and what is freed when an
  error leaves a function is taken from `kic` (which variables hold memory of the heap there; that the machine code frees just those is confirmed);
- that `kic` writes the code for what the text says, and keeps the checks it says it keeps, unless `ki-check code` (below) confirms it too. The bounds of `slice`,
  `split` and `dot`, a `cast` of a number with a point, and the `:pre` of a function called through a value whose type names no
  `:pre`, are always checked, and are not in the list;
- each `admit`;
- that a function shown to end ends: that what the core does not look into (calls of the system, and what stands in it as `other`) comes back or stops the program. A function without `div`
  that calls one `ki-check` could not read is named as not shown.

## The types, the regions, and who owns what

~~~sh
ki-check types prog.txt                         # exit 0: every function is right; 1: a line for each that is not
ki-check types prog.txt why                     # the same, and the step at which each of these goes wrong
~~~

`kic` checks these when it compiles. This looks at them again, by a checker that shares nothing with it and is proved. `proof/Ki/Own/Core.lean` says what a program with types and regions
is and what it does. Its memory is cells that hold values; a reference is a cell and the way to a place in it; a cell is there until its region ends or it is freed. Two ends of a program are
those that must never come: `stuck`, a step was given another thing than it is for (a number where a reference is wanted, a part that the variant does not have, a call with other arguments); and
`gone`, a reference led to memory that is there no more. The theorem `checked_safe` (`Sound.lean`): a function of a program that the checker accepts, called with values of the types it asks for,
is never `stuck` and never `gone`, after any number of steps and whatever the system answers, as long as that is of the type asked for; and it has no effect that it does not name. So

- nothing is used after its region has ended, or after it was freed, and nothing is freed twice;
- as long as a `&!` can be used, nothing else that can be used leads to its place (this is what the proof keeps from step to step); nothing is written through a `&`;
- an `own` is given on, taken apart or freed at most once;
- what an `own` or `&!` field leads to stays while the operands after it are computed, although the machine has read its address already (`(get (. g a) (f g))`, where `f` makes the array anew, is refused since 0.75.0:
  up to 0.74.0 both `kic` and this check let it through, the first because of a missing rule, the second because it read the field after the operands);
- an array on the heap that `grow!` makes longer lies elsewhere afterwards, and where it lay is free: a reference to it from before is `gone` in the theorem too (since 0.77.0; up to 0.76.0 the theorem let the array
  stay in its cell, and so said nothing of such references, though the rules refused them all the same). An array in a region stays in its cell: when it is copied, the old one is there until the region ends;
- the branches of a `par` keep apart: each has what is its own, and what both use is lent to both, to be read; and a branch that has run to its end has changed nothing that the other can reach, by whatever chain of pointers
  (theorem `par_apart`, `Par.lean`, true of either branch; it takes for granted that the system writes only where a unique reference it is given leads);
- the order in which the branches of a `par` run does not show: let them take their steps one after another in any order whatever; when both have come to their end, each has given what it gives where `a` runs before `b`,
  the memory is the same, cell for cell, and the effects of `a` with those of `b` after them are the effects of that run (theorem `par_mix`, `Mix.lean`; what it takes for granted stands below);
- a function ends with no error but those of its `:eff`, and does nothing to the world but what `:eff` says.

It confirms `kic` (1503 functions) and `kis` (269), and each build asks it. A function with type parameters is looked at once for each list of types that the program uses it with, and not at all if it is not used.
The regions of references are found anew: what a function needs of those it is given (one ends no sooner than another) is worked out from its body and asked of every caller, whatever the names in the text say.

It also looks whether an `own`, or a value of a type `:univ lin`, is forgotten: every one must be used on each way to where its name ends (`Once.lean`; `an owner forgotten` in the output). Of what lies on the heap that is
proved. `checked_free` (`Kept.lean`): a function of a program that both checks accept, called with values that hold no pointer, has come to a result that holds none either, and caught no error on its way; then every cell that was made
for an owner is freed. `checked_kept` says it of any result and with errors caught: a cell made for an owner is freed; or owners lead to it from the result; or it was there when an error was caught last, or owners lead to it
from a cell that was. What was alive when an error left a function is freed by code that `kic` writes for that: the core has no such step, so the theorem says nothing of it, and `ki-check code` compares that code. Nor does it say
anything of a value `:univ lin` that holds no `own` (a file, a socket).

The effects `(alloc r)` and `(mmio r)` are looked at too, without a theorem: a function that makes memory in a region it is given, or works the registers of a device it is given, itself or by a call, must say so.

Not shown by it:

- of threads, what `par_mix` leaves out. Where `a` before `b` stops the program, or never ends, it says nothing. How the effects of one branch fall among those of the other is not told. A step is one step of the core: a load, a store,
  a call of the system (for the steps of machine code there is `par_any`, below, and the two are not joined into one theorem); a `par` inside a branch runs in turn there. Taken for granted: that what the system answers depends
  only on what that branch has asked it before and on what the values it is given lead to, and that it changes nothing else (so of two branches that read one file, or the clock, it says nothing); and each branch makes its cells
  in a place of its own. That the state in which the `par` begins is a right one is what the proof of `checked_safe` keeps from step to step;
- the effects `div` and `expand` of a function by itself: they are only passed on to those that call it (that a function without `div` ends is shown by `ki-check` with the list, above);
- what stands in memory that comes from outside: `map-file`, `device`, and the numbers `slice-as` sees in the bytes (the array itself is lent as long as they are seen) are some values of their type. So are the results of `dot`,
  of arithmetic with a point and of calls of the system.

On trust is `Read.lean` there, that it turns the text into that core rightly. That cannot be a theorem: the meaning of the text is written down nowhere but there.

## The machine code, compared with the source

`ki-check code` reads the program that `kic` wrote, for x86-64, AArch64 or RISC-V, and shows, function by function, that its machine code does what the
source says:

~~~sh
kic x86_64 prog.ki prog names                   # the program, with the names of its functions after it
kic x86_64 prog.ki prog.txt why 2> prog.why     # the text, and the list of the checks
ki-check code prog prog.txt prog.why            # exit 0: every function; 1: one is refused; 2: none refused, but some it cannot read
~~~

No test is run. The program is not changed: the file without `names` holds the same bytes, but for the header. `sh examples/build.sh`
does this for `kic` and `kis` each time it builds them: all functions of `kic`, more than 1100, and all 226 of `kis` are confirmed, in about 15
seconds; and so are those of `kis` for AArch64 and RISC-V (with `ALL=1` before it, those of `kic` for these two as well, as is done for a release). So an error in the part of `kic` that writes code is found when it is made, in the function it is made in.

What the instructions do is written down in `proof/Ki/Code/X86.lean`: one machine of small steps, into which the bytes of x86-64 are read there, the
words of AArch64 in `Arm.lean` and those of RISC-V in `Rv.lean`. A word that does two things (`ldr x0, [sp], #16`), or that has no flags to leave where
another machine has them (RISC-V), is two steps or three. The proof is about that machine, so it is one for all three. What the source means, with its words of 64 bits, its memory and
its calls of the system, in `proof/Ki/Code/Low.lean`. The theorem `Ki.Code.code_right` says: if the checker takes a program, then each of its
functions, called at its entry with its arguments, comes to the end that the source says, with the same result, the same memory and the
same calls of the system in the same order; or it stops for want of memory. It rests on the axioms of Lean alone. How the checker finds this
out, and the hints it takes, need no trust.

**From the text to the processor.** `ki-check types` and `ki-check code` rest on two theorems about two readings of the text: one speaks of cells and values, the other of words and
bytes. `Ki.Join.joined` (`proof/Ki/Join/`) puts them together, for the functions in which both readings are found to go the same way step by step (`agree`; `ki-check code` prints how many, and with
`join` after it names the others). Its premises: the program passes the check of the types, the machine code is confirmed, the readings agree; the machine is at the entry of such a function, its registers hold the arguments, memory says what
the cells of the program say, and the cells and the arguments are such as their types tell; the strings of the program lie where the file has them, and nothing that may be written lies there or on the stack. Then

- if the function comes to a value, the machine comes back with the word of that value, memory says what the cells say now, and no byte has changed outside what may be written and the stack (or the
  stack runs out, and the machine stops);
- if the function stops, the machine stops, or a check that `kic` left out would have failed (that none does is shown by `ki-check prog.txt prog.why`; that proof is not joined to this one);
- nothing else can happen: one thing is never taken for another, and memory that is gone is never used;
- of a function that does not come to its end it says nothing.

It speaks of functions that take and give whole numbers, `bool`, `unit` and references (to arrays, structs with one variant, and `own` fields in them), and in which there are arithmetic, comparisons, `if`, `loop`, regions, borrows, reading,
writing, `len`, strings in the text, and calls of such functions. It does not speak yet of new memory, structs and enums as values, `match`, errors, functions as values, numbers with a point, calls of the system
and `par`; a function that calls one with any of these is left out too. So of `kic` it is 786 functions of 2283, of `kis` 170 of 269 (a function with `:pre` counts twice); for the others the two theorems stand side by side, and that both readings mean the
same is on trust. Of threads there are two separate theorems, `par_mix` for cells and `par_any` for the processor.

Most of the longer pieces that `kic` writes ready-made (`dot`, printing, the memory of `box`) are known to the checker by their bytes. The theorem `real_right` (`proof/Ki/Code/Heaps.lean`) says the same as `code_right` of a machine that runs the
instructions of these pieces one by one, and where the kernel gives any answers, each time others: the source, run in one and the same world, comes to what that machine comes to. For that `dot` and
printing are a part of what the source means: `dot` gives the sum that `SPEC.md` says, and `print-u64` and its like tell the world the bytes of the line.

What it covers: whole numbers, numbers with a point, functions with type parameters (each copy for its types), `if`, `match`, `let`, `loop`, calls, functions as values, arrays, strings, structs and enums, errors, regions,
files, `map-file`, sockets, `slice`, `slice2`, `split`, `dot`, `par`, `grow!`, `box` and `unbox`, arrays on the heap, `swap!`, `match` behind a reference, and for a program with no operating system under it (`x86_64-efi`) `device` and the calls `hw-*`.
An error tells where the memory of regions is free besides where its value lies, so a `try` whose body takes memory of a region around it is read as well: that memory stays taken after the error.
Structs of any size `kic` takes are among them (a copy of more than 2032 bytes is a loop, told as one). What it cannot read it names, and leaves out of the count. A program can be confirmed in part; a function that calls one that is left out is
left out too. The jump by a table that `kic` writes for a `match` on x86-64 is read from its bytes as the chain of comparisons that comes to the same place (`tableStep` in `X86.lean`), registers and flags with it. So is a comparison of numbers with a point whose flags a jump takes (`fjumpStep`): the operation whose answer is 0 or 1, and a jump on that, after which the answer is taken for lost;
`cmp` with a place in memory is a load into a register that no processor has and a comparison with it;
that the processor does so belongs to what is said of the processor. It covers the same on all three machines; a program with no operating system under it is read for x86-64 only.

A function with `:slot true` is confirmed too, and so is `slot!`: a call of it runs its own body, or the function of the program whose address lies in its slot. If what lies there is no function of
the program (code taken in with `load-fn`), nothing is said of what that call comes to, nor of what the program does after it.

What a confirmed function still takes on trust:

- Lean, and that `X86.lean` (1533 lines, a good part of them tables of bytes), with `Arm.lean` (265) or `Rv.lean` (232) for these machines, says what the processor does, `Low.lean` (232) what the source means;
- `Read.lean` (1827 lines) and the part of `Tool.lean` that reads the file: that the text is turned into `Low` rightly;
- the system: that a call does what Linux documents, and that memory it gives is new and full of zeros; that `mremap` moves pages as they are (`split`), and that `madvise` with 16 (out of a core dump) changes no byte;
- that the code stays as it is while it runs: the file says that it is not to be written (from 0.27; before, one segment held the code and the memory), and the system and the
  processor see to that;
- code taken in with `load-fn`: it is not read, nor is it known which functions of the program it calls (`fn-addr` is confirmed to be the address of the function, and no more is said of the number), and that it replaces no array in a field is taken for granted too. `load-fn` itself is a piece known by its bytes (`examples/slot.s`); it is shown that it is given the bytes, the number of the program and that of the
  type, and that its three errors are raised;
- `guard`: the pieces of its code (`guardStep`, `guardEnter`, `guardLeave`, `guardLand` in `X86.lean`, `counts`, `land` in `Arm.lean` and `Rv.lean`), known by their bytes. The proof covers what happens where nothing is stopped; that
  a computation that is stopped goes on at the error of its guard, with the stack and the memory as they were, is taken for granted (`examples/guard.s`);
- that an array in a field of a struct stays the same as long as a function runs that keeps its address in a register (`again` in `Low.lean`): the theorem says nothing of a program where it does not. That nothing replaces it is looked at
  by the reader (`still` in `Read.lean`), in the functions it reads, not proved;
- the operations of x86-64 on numbers with a point and the instructions for AES, known by their bytes, taken to do what they are for, to leave `r8` to `r11`, `r13` to `r15` as they were (none of these bytes names them: `keeps` in `X86.lean`);
- a short piece known by its bytes, taken to do what it is for: a number of 64 bits with a point to 32. The pieces named here and below are other bytes on each machine (`floats`, `arms` and `rvs` in `X86.lean`);
- `print-str`, `print-u64`, `print-i64`, known by their bytes: the checker shows what they are given. What they write is proved apart from it, on the three machines
  (`proof/Ki/Code/Writes.lean`, `Print*.lean`): **whatever part the kernel takes each time, and however often it has no room, the bytes that it takes are, one after another, the string and the end of the line, or the
  digits of the number, with a minus before them if it is below 0, and the end of the line**: all of them and each once (`printStrX_writes` and so on). If there is no room and the output is not to be waited for, the piece waits in `poll`. No memory
  is written but 48 bytes (32 for a string) under the stack pointer, which is put back. Taken for granted there: that a call of the kernel changes no registers but the usual ones, and no memory but the answer of `poll`. If the kernel answers with an error,
  the rest is not written, and the program goes on: what it took is then the first part of the line (`print_follows`). They are a part of `real_right`;
- `os-call`, known by its bytes: what it answers is not said, and after it nothing is known of any memory but the stack;
- the memory of `box` (examples/box.s, examples/arr.s): six pieces known by their bytes, which take a cell, give it back, copy the first element of an array over the
  others and make an array longer. The checker shows that they are given the right sizes and addresses in the right order, and that the program goes on rightly with whatever they
  answer. What they do is proved apart from it, for each of the six and on the three machines (`Heap*.lean`, `Grow*.lean`), and what comes of it in `Heap.lean` and `Arrays.lean`: **a cell that is handed out lies apart from every
  cell in use, and those keep what they hold** (`take_new`, `new_array`); a cell given back changes nothing in the others (`give_back`, `free_array`); an array that grows keeps its elements, and its address goes where it was asked for
  (`grow_array`); the elements after the first come out as copies of it (`fill_copies`). If there is no room, the program stops. Taken for granted there: the list of the instructions (what each does stands beside its bytes, in the words of
  `Vec.lean` and `Walk.lean`); that the program begins with the record of the cells empty, and writes neither into it nor into a cell it gave back, and that it gives a piece a cell that it holds (the types see to that); that an element has fewer than 64 MiB. In `real_right`
  these pieces are run too, all along the program, and shown to keep the registers that the program counts on and to write nothing but the cells, their record and the word that leads to an array that grows (`hold`), so **nothing in the stack** (`heap_follows`).
  What the memory of a box holds is not said by the source's meaning;
- in the pieces for AArch64 and RISC-V some words are not compared, as they hold a distance or a line number that differs from place to place (the capital letters in the tables: `letters`);
- a file mapped with `map-file`: its bytes are what the system says they are at the moment it is mapped;
- of a program with no operating system under it: its loader (`examples/x86/boot.s`), which answers `hw-*`. After a call that may change memory (`hw-user`, `hw-call`
  and others) nothing is said of what the memory holds, but for the stack. The registers of a device are told as if they were memory: that each `mmio-load` and `mmio-store`
  is there, at its address and in its place, is what the checker looks at; that a device answers otherwise than memory, that two addresses may be one place, and what other
  processors do meanwhile is not in the proof;
- the operations on numbers with a point: each is a few instructions known by their bytes (`floats` in `X86.lean`: 65 of them, for `+ - * /`,
  the comparisons, `cast`, `sqrt`, `fma`). What such a piece gives is not said; it is shown that the program runs the same ones, in the same order, with
  the same operands, and uses their answers as the source says;
- the instructions for ciphers (`aes-mid`, `aes-end`, `clmul`, `clmul-hi`, `cpu-aes`) and the pieces for long numbers (`mul-hi`, `div-wide`, `bit-len`): the same is so of them;
- the loops of `dot`, known by their bytes too: that they add up the products of the elements at the addresses and in the number they are given. It is
  shown that these lie within the arrays, as the source says. What the loops come to is proved, for each of the six and on the three machines, and for Q2_K, Q4_K, Q5_K, Q6_K, Q2_0 and weights of one bit on x86-64 (`dot_i8_x86`,
  `dot_f32_arm`, `dot_q4_rv`, `dot_gguf_x86`, `dot_q2k_x86`, `dot_q45k_x86`, `dot_q6k_x86`, `dot_q1k_x86`, `dot_q20_x86` and so on in `proof/Ki/Code/Dot*.lean`): from any state the loop comes to its end; over `i8` with the sum of the products in
  32 bits; over `f32` and `f64` with the products added in the order that `SPEC.md` gives; over weights in blocks (`q8`, `q4`, and the types 2, 3, 8, 10, 12, 13, 14, 41 and 42 of GGUF) with the
  exact sum of each block, its scales and the order of `SPEC.md`. On x86-64 that is so whichever of its two ways the processor takes. It holds whatever the additions,
  multiplications and conversions themselves give (the two operands of some stand the other way round, which can only change which NaN comes of two). The scales of 16 bits of
  a GGUF file are made 32 bits by an instruction or, on RISC-V and without AVX2, by a multiplication (`soft` in `Vec.lean`); that the two give the same number is not proved.
  No memory is written but a few bytes of the loop's own: 4 at 0x7ffffc (`i8` and the blocks, x86-64), 16 under the stack pointer (`f32`). What is taken for granted there: the
  list of its instructions (what each does stands beside its bytes, in the words of `Vec.lean`), and that no array lies on those bytes: the source's meaning says nothing of a `dot` over the stack or
  over those 4 bytes. They are a part of `real_right` (`dot_follows`);
- the loop of `f32-axpby`, known by its bytes: that it makes of the memory what the source says (`Vec.axpby` in `Sums.lean`: the first element, then the next), and changes nothing else. Proved for the three machines
  (`axpby_x86`, `axpby_arm`, `axpby_rv` in `proof/Ki/Code/Axpby.lean`) and a part of `real_right` (`move_follows`). It works on four elements at a time, so it holds where the two parts lie apart; that they do is
  not shown there (`Job.takes`), it is what the types say: nobody else holds an array lent with `&!`;
- the loops of `f32-vaxpby` and `f32-copy`, in the same way (`Vec.each` in `Sums.lean`; `vaxpby_x86`, `copy_x86` and so on in `proof/Ki/Code/Each.lean`), for the three machines;
- the loops of `u64-move`, `u64-copy` and `u64-fill` (`Vec.moved`, `Vec.filled`; `move_x86`, `fill_x86` and so on in `proof/Ki/Code/Move.lean`), for the three machines: also that a move over itself takes every element as it was before;
- the threads of `par`. Its code has three pieces known by their bytes: one that gives `a` to a thread, one that ends `a` there, one that waits for it.
  What is shown is the way the program goes when the system gives no thread: `a`, then `b`. That two threads at once come to the same is a theorem of its own (`par_any` in
  `proof/Ki/Code/Threads.lean`): if neither writes a byte that the other reads or writes, then in whatever order their steps come, both end as they do when `a` runs before `b`, and so does
  the memory. Taken for granted there: that the types keep `a` and `b` apart in that way; the three pieces; that each step is done at once for both (a processor may show writes later, but only one that the other
  thread reads could tell);
- the start of the program (it sets up the stack, the regions and the handler of traps), and the report of a stop;
- on AArch64 and RISC-V: that nothing but the start of the program writes to the register that says where its arguments lie (x27, s10): every instruction that is read is
  looked at for that, the pieces known by their bytes are not;
- a check that stays in the code is confirmed to be there; that a check left out was not needed is what `ki-check` without `code` shows.

A refusal is no proof of an error.

## Known holes

- **The prover is not proved.** Every check it leaves out rests on it, unless `ki-check` confirms the program. It can also
  be watched: `kic TARGET prog.ki OUT doubt` keeps the checks that were shown needless, and one that fails ends the program with
  `ki: the prover was wrong (exit 4) at line N` (or an `admit` is false). It sees only what the runs reach. Use it
  for tests, and where speed matters less than safety.
- **Contracts can say less than they seem to.** `kic` checks what a contract says, not what its author meant.
- **Holes found by looking.** The bounds of `os-read`, `os-write`, `os-dents` and the end of the paths of
  `os-open`, `os-rm`, `os-spawn` were not checked by `kic` before 0.13 (the Rust implementation checked them):
  a program could read or write past an array through them. The prover of 0.13.0 and before left out checks that
  were needed in three cases: a subtraction of an element of an array of signed numbers was taken not to overflow;
  what `admit` or `assert` said in one arm of `match`, in an operand of `and` or `or`, or in `try` was believed after
  it; and what was known of the elements of an array stayed known after a write through a part of it that `slice` or
  `split` gave. `doubt`, with random programs, found two more, in 0.13.1 and before: the check of a `cast` of an element
  of an array of `u64` to `i64` was left out, and a sum `x + y` of 64-bit numbers was taken to lie within its type
  where only the whole of `x + y + c` did. An earlier checker, `kiv`, found one more on its first day, in 0.13.2 and before: a unique
  reference that went into a struct, an enum or a variable of a loop, or came out of a `do`, and was written through
  under its new name, left what was known of the array itself. Expect more of this kind.
- `os-arg` past the last argument, or past the end of one, read memory that is not an argument, or ended the program
  with a signal, in 0.13.3 and before. It gives 0 now.
- **References held by values**, in 0.13.3 and before. The checks of regions and of uniqueness were made for references
  and arrays, and in part for structs that hold them. So a struct or an enum with a borrow inside could leave the
  region of the borrow (through a branch of `if`, `match` or `try`, a `recur`, `set!`, `set-at`, `box`, a type
  with type parameters), and the program read memory that was given back; and an enum, or a type with type parameters, that
  held a unique borrow could be copied, which made two of them. Random programs that move, lend and store references with
  little regard for the rules, compared with the Rust implementation and with an interpreter that follows every
  reference, found it. The region of what a value holds is now one notion for every form that hands a value on.
- **The size of an array made around another**, in 0.13.4 and before. In `(new-arr g 2 e)` where `e` itself makes an array, the
  prover took the size of the outer array to be that of the inner one, so an index past its end could go unchecked.
  `kiv` did not confirm such a program.
- **Numbers**, in 0.13.4 and before. A number with a minus as a pattern, `(match x (-3 a) (_ b))`, was taken for a name and fitted
  every value: the program did the wrong thing without a word. `0x10`, `1_000` and `1e3` were read as some other number,
  and a number of 2^64 or more as its rest modulo 2^64, in conditions too. All are refused now, or do what they say (`0x10` is 16 since 0.57.0).

These were found with random programs of all types and forms, each computed a second time by an interpreter written from the
text of SPEC.md, and run on the three targets.
