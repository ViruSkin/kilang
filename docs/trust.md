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
  A wrong step of the prover leaves out a check that was needed. The prover gives no certificates; the Rust
  implementation (frozen at 0.7) did.
- **The build of `kic`.** It is built from the seed `bin/kic-seed-x86_64.xz` by itself; stages 2, 3 and 4 are the
  same byte for byte, which shows that the seed compiles `kic` as `kic` does, not that the seed is honest.
- **The machine and Linux.** The processor runs the instructions as its manual says, and Linux behaves as it
  documents its system calls. No other process writes to the program's memory (a debugger, `/proc/PID/mem`),
  and the program does not open its own memory as a file. A file mapped with `map-file` that another process
  shortens makes the program end with a signal.
- **With no operating system**, the machine `virt` of qemu: the start-up code of `kic` and its handler of traps.

## Known holes

- **The prover is not checked.** Every check it leaves out rests on it. `kic check prog.ki prove` shows what it
  could not show; what it could show is not shown a second time by anything else. But it can be watched:
  `kic TARGET prog.ki OUT doubt` keeps the checks that were shown needless, and one that fails ends the program with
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
  where only the whole of `x + y + c` did. Expect more of this kind.
