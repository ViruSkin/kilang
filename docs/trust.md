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
  The external functions take no address: `os-read`, `os-write`, `os-dents` give 2^64 - 1 and make no system call
  if `at` and `n` are not within the array, and `os-open`, `os-rm`, `os-spawn` do the same if the path or the
  strings do not end within it.
- **Meets the contracts that `kic` shows.** A `:post` that is shown holds when the function returns. A `:post`
  that is not shown is not given to callers, and `kic check prog.ki prove` lists it. Partial correctness only:
  a function that declares `div` may run forever.
- **Ends, if its effects say so.** A function without `div` has a `:dec` on each loop and recursion, and the
  decrease is proved.
- **Does not stop, if it says so.** A function with `:total true` has no check left: it stops only for want of a
  resource (SPEC §0, "Defining a function").

A program can still stop for want of a resource: memory for regions (`oom` that it does not handle), for struct
values, the stack, or threads. This is said as `ki: out of memory`. Nothing is claimed about time, memory use,
or side channels.

## What it takes on trust from its author

These are the only places where a program's author can make `kic` believe something it does not check.
`kic check prog.ki trust` (or `kic TARGET prog.ki OUT trust`) lists each of them, with its line and the form:

- **`(admit p)`** — `p` is taken as true, and the checks it shows needless are left out. A false `p` can remove an
  index check, so `admit` voids the guarantee of no undefined behavior for the code after it. The function
  must declare the effect `admit`, and so must each caller up to `main`: a program without `admit` in `main`'s
  effects has none.
- **`(device d (u T address) body)`** — the address is believed to be that of a device whose registers are a `T`.
  A wrong address writes over memory. The effect `dev` marks the functions that do this.

The list ends with `(trust :admits N :devices M :checks C :left-out P)`: how many of each, how many checks the
program has, and how many of them `kic` proved and left out.

A program cannot add an external function: `kic` knows its own (`os-*`, the numbers with a point, `hw-*`) and
uses its own signature for each, whatever the program declares.

## What is trusted

- **`kic` itself.** Its checks of types, effects, linearity and regions; its prover, which decides which checks
  to leave out; its code for AArch64, RISC-V and x86-64; the code of its external functions. None of it is proved.
  A wrong step of the prover leaves out a check that was needed; for this part there is a second opinion, `kiv`
  (below). A program that `kiv` confirms does not rest on the prover for its checks, but on `kiv`.
- **The build of `kic`.** It is built from the seed `bin/kic-seed-x86_64.xz` by itself; stages 2, 3 and 4 are the
  same byte for byte, which shows that the seed compiles `kic` as `kic` does, not that the seed is honest.
- **The machine and Linux.** The processor runs the instructions as its manual says, and Linux behaves as it
  documents its system calls. No other process writes to the program's memory (a debugger, `/proc/PID/mem`),
  and the program does not open its own memory as a file. A file mapped with `map-file` that another process
  shortens makes the program end with a signal.
- **With no operating system**, the machine `virt` of qemu: the start-up code of `kic` and its handler of traps.

## A checker apart from kic

`examples/kiv.ki` is a program of 1252 lines that shares no code with `kic`. It takes the program with its macros and
imports written out, and the list of the checks that `kic` left out, and shows each of them again by its own means:

~~~sh
kic x86_64 examples/kiv.ki kiv
kic x86_64 prog.ki prog.txt why 2> prog.why     # the text, and a line for each check: what became of it
kiv prog.txt prog.why                           # exit 0: all confirmed; 1: a line for each that is not
~~~

It takes no fact from `kic`: which facts hold at a place, what a call or a loop may have written, whether a `:post`
is kept by its function, it finds by walking the program itself. A check that the list does not name counts as left
out. What it cannot show it reports; that is no proof of a mistake, but it is worth a look. It confirms every check left
out in `kic` itself (10195), and in all but six of the test programs (there it does not find the type of a value
that a generic function or a function held in a variable gives, or the proof needs a lemma, which it does not follow).

What a program confirmed by `kiv` still takes on trust:

- that `kic` was right about types, effects, linearity and regions: `kiv` believes that a unique reference is unique;
- that `kic` writes the code for what the text says, and keeps the checks it says it keeps. The bounds of `slice`,
  `split` and `dot` and a `cast` of a number with a point are always kept, and are not in the list;
- each `admit`, whose number `kiv` says;
- that a function without `div` ends (`:dec`): `kiv` does not look at it. Nor does it say which `:post` hold; it uses only
  those it has shown;
- `kiv` itself. It was tried with random programs, all of whose checks it was told were left out: of 100 thousand runs
  that a check stopped, it had confirmed none of the checks. The build runs it on `kic`,
  on itself, on every test, and on programs with checks that it must not confirm (`examples/kiv-tests/`).

## Known holes

- **The prover is not proved.** Every check it leaves out rests on it, unless `kiv` confirms the program. It can also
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
  where only the whole of `x + y + c` did. `kiv` found one more on its first day, in 0.13.2 and before: a unique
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
  `kiv` does not confirm such a program.
- **Numbers**, in 0.13.4 and before. A number with a minus as a pattern, `(match x (-3 a) (_ b))`, was taken for a name and fitted
  every value: the program did the wrong thing without a word. `0x10`, `1_000` and `1e3` were read as some other number,
  and a number of 2^64 or more as its rest modulo 2^64, in conditions too. All are refused now, or do what they say.

These were found with random programs of all types and forms, each computed a second time by an interpreter written from the
text of SPEC.md, and run on the three targets.
