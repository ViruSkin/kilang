import Ki.Code.Sums
/-!
The part of x86-64 that the code of kic uses: what the bytes say (`decode`) and what an instruction does (`step`). This file is to be
read: `Ki.Code.Checked` speaks of what is written here.

The memory is bytes at 2^64 addresses. The stack grows down to `lim`; the pages just below it (`guard` bytes) are not there, and a
program that touches them ends (`fault`): the stack is used up. The code is not in this memory: it is never written.
-/
namespace Ki.Code

abbrev W := BitVec 64

/-- What a program asks of the system. -/
inductive Event where
  | write (fd : W) (bs : List (BitVec 8))
  | read (fd n : W)
  | close (fd : W)
  | exit (code : W)
  /-- new pages at a place that the program names, for n bytes -/
  | pages (a n : W)
  | openat (dir : W) (path : List (BitVec 8)) (flags mode : W)
  | unlinkat (dir : W) (path : List (BitVec 8)) (flags : W)
  | dents (fd n : W)
  /-- how large an open file is and more -/
  | stat (fd : W)
  /-- n bytes of an open file from o on, as pages at a place that the program names -/
  | file (a n fd o : W)
  /-- the pages of n bytes from a on moved to d -/
  | move (a n d : W)
  /-- what is said of the n bytes from a on (`madvise`) -/
  | advise (a n what : W)
  /-- a piece of code of `pieces`, with the words it was given -/
  | piece (k : Nat) (args : List W)
  /-- These bytes go to the standard output, all of them, by as many calls of the system as it takes; if one of them ends in an error, the rest is left out. -/
  | print (bs : List (BitVec 8))
  deriving Repr

/-- What was asked so far, the last first, and what the system answers after it: a number, and the bytes of a `read`. Nothing is said of the
answers. `thread`: where fs points, the words of the thread; it stays. `args`: where the arguments of the program lie, on AArch64; it stays. `left`: what a piece of `pieces` leaves in the registers and the
places of the stack that it used for itself. -/
structure Io where
  thread : W
  args : W
  did : List Event
  os : List Event → W × (Nat → BitVec 8)
  left : List Event → W → W
  /-- what the processor makes of numbers with a point: the same numbers always give the same number -/
  fp : Vec.Env

/-- The memory, and with it what went on between the program and the system. -/
structure Mem where
  byte : W → BitVec 8
  io : Io

instance : CoeFun Mem (fun _ => W → BitVec 8) := ⟨Mem.byte⟩

@[ext] theorem Mem.ext' {m m' : Mem} (h : ∀ x, m x = m' x) (g : m.io = m'.io) : m = m' := by
  cases m; cases m'; simp only [Mem.mk.injEq]; exact ⟨funext h, g⟩

/-- The n bytes from a on, the lowest first. -/
def ld (m : Mem) (a : W) : Nat → W
  | 0 => 0
  | n + 1 => (ld m (a + 1) n <<< 8) ||| (m a).setWidth 64

/-- The memory with the n low bytes of v from a on. -/
def st (m : Mem) (a : W) (n : Nat) (v : W) : Mem :=
  { m with byte := fun x => if (x - a).toNat < n then (v >>> (8 * (x - a).toNat)).setWidth 8 else m x }

/-- The n bytes from a on. -/
def Mem.bytes (m : Mem) (a : W) (n : Nat) : List (BitVec 8) := (List.range n).map fun i => m (a + BitVec.ofNat 64 i)

def Mem.told (m : Mem) (e : Event) : Mem := { m with io := { m.io with did := e :: m.io.did } }
/-- The answer to what was asked last. -/
def Mem.answer (m : Mem) : W × (Nat → BitVec 8) := m.io.os m.io.did
/-- The memory with the n bytes of f from a on. -/
def Mem.fill (m : Mem) (a : W) (n : Nat) (f : Nat → BitVec 8) : Mem :=
  { m with byte := fun x => if (x - a).toNat < n then f (x - a).toNat else m x }

/-- n bytes from s on go to d on, one after the other from the first. -/
def Mem.move : Nat → Mem → W → W → Mem
  | 0, m, _, _ => m
  | n + 1, m, d, s => Mem.move n (st m d 1 (ld m s 1)) (d + 1) (s + 1)

/-- The n bytes from a on are at d, and those that were there are gone; f is what is left at a. -/
def Mem.remap (m : Mem) (a d : W) (n : Nat) (f : Nat → BitVec 8) : Mem :=
  { m with byte := fun x => if (x - d).toNat < n then m (a + (x - d)) else if (x - a).toNat < n then f (x - a).toNat else m x }

/-- The bytes from a on up to a 0, not more than the system takes for the name of a file. -/
def Mem.text (m : Mem) (a : W) : List (BitVec 8) := (m.bytes a 4096).takeWhile (· != 0)

/-- n bytes in whole pages. -/
def pages (n : W) : Nat := (n.toNat + 4095) / 4096 * 4096

/-- The calls of the system: 1 write, 0 read, 3 close, 231 exit, 217 getdents64, 257 openat,
263 unlinkat, 5 fstat, 9 mmap, 25 mremap, 28 madvise with 16 (the bytes are to stay out of a core dump; nothing else changes); of others nothing is said. 521 stands for 9 with a file: see `words`; the pages at a are then what the system says. 9 is asked for as in `step`: new pages
of zeros in place of what is at a. Where they are there the answer is a, and with any other answer nothing has changed. So is 25: the pages of b bytes at a
are moved to d; what a program would find at a after that is not said (there is nothing: it would be stopped). The system writes no more than it says and
than it was given room for. That `exit` does not come back is not said: the program would go on. -/
def Mem.sys (m : Mem) (nr a b c d : W) : Option (W × Mem) :=
  if nr = 1 then let m := m.told (.write a (m.bytes b c.toNat)); some (m.answer.1, m)
  else if nr = 0 then let m := m.told (.read a c); some (m.answer.1, m.fill b (min c.toNat m.answer.1.toNat) m.answer.2)
  else if nr = 3 then let m := m.told (.close a); some (m.answer.1, m)
  else if nr = 231 then let m := m.told (.exit a); some (m.answer.1, m)
  else if nr = 217 then let m := m.told (.dents a c); some (m.answer.1, m.fill b (min c.toNat m.answer.1.toNat) m.answer.2)
  else if nr = 257 then let m := m.told (.openat a (m.text b) c d); some (m.answer.1, m)
  else if nr = 263 then let m := m.told (.unlinkat a (m.text b) c); some (m.answer.1, m)
  else if nr = 5 then let m := m.told (.stat a); some (m.answer.1, m.fill b 144 m.answer.2)
  else if nr = 521 then let m := m.told (.file a b c d); some (m.answer.1, if m.answer.1 = a then m.fill a (pages b) m.answer.2 else m)
  else if nr = 9 then let m := m.told (.pages a b); some (m.answer.1, if m.answer.1 = a then m.fill a (pages b) fun _ => 0 else m)
  else if nr = 25 then let m := m.told (.move a b d); some (m.answer.1, if m.answer.1 = d then m.remap a d (pages b) m.answer.2 else m)
  else if nr = 28 ∧ c = 16 then let m := m.told (.advise a b c); some (m.answer.1, m)
  else none

/-- How many registers the machine has here: those of x86-64 are the first 16, the others are for ARM (`Ki.Code.Arm`). -/
def nregs : Nat := 33
/-- rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7, r8 to r15. On ARM: 22 is x30, the place to return to; 16 to 21 are x19 to x24, which
a function gives back as they were. -/
abbrev Reg := Fin 33

structure Flags where
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  /-- the carry as ARM has it: after a subtraction the opposite of cf -/
  c : Bool
  deriving Repr

def Flags.add (a b : W) : Flags :=
  { cf := decide (2 ^ 64 ≤ a.toNat + b.toNat), zf := a + b == 0, sf := (a + b).msb, of := decide ((a + b).toInt ≠ a.toInt + b.toInt), c := decide (2 ^ 64 ≤ a.toNat + b.toNat) }
def Flags.sub (a b : W) : Flags :=
  { cf := decide (a.toNat < b.toNat), zf := a - b == 0, sf := (a - b).msb, of := decide ((a - b).toInt ≠ a.toInt - b.toInt), c := !decide (a.toNat < b.toNat) }
def Flags.logic (r : W) : Flags := { cf := false, zf := r == 0, sf := r.msb, of := false, c := false }

/-- The conditions of jumps and `set`. -/
inductive Cc where
  | o | no | b | ae | e | ne | be | a | s | ns | l | ge | le | g
  deriving Repr, DecidableEq, Inhabited, Hashable

def Cc.holds (f : Flags) : Cc → Bool
  | .o => f.of | .no => !f.of
  | .b => f.cf | .ae => !f.cf
  | .e => f.zf | .ne => !f.zf
  | .be => f.cf || f.zf | .a => !(f.cf || f.zf)
  | .s => f.sf | .ns => !f.sf
  | .l => f.sf != f.of | .ge => f.sf == f.of
  | .le => f.zf || f.sf != f.of | .g => !(f.zf || f.sf != f.of)

/-- The conditions of ARM. -/
inductive Ca where
  | eq | ne | hs | lo | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving Repr, DecidableEq, Inhabited

def Ca.holds (f : Flags) : Ca → Bool
  | .eq => f.zf | .ne => !f.zf
  | .hs => f.c | .lo => !f.c
  | .mi => f.sf | .pl => !f.sf
  | .vs => f.of | .vc => !f.of
  | .hi => f.c && !f.zf | .ls => !(f.c && !f.zf)
  | .ge => f.sf == f.of | .lt => f.sf != f.of
  | .gt => !(f.zf || f.sf != f.of) | .le => f.zf || f.sf != f.of

/-- Operations on two words. -/
inductive Bin where
  | add | sub | mul | and | or | xor | mulhu | mulhs | udiv | umod | sdiv | smod | shl | shr | sar | ins8
  /-- the quotients of RISC-V: by 0 all ones -/
  | udivm | sdivm
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- What the flags are of: a sum, a difference, or a word. -/
inductive Fk where
  | add | sub | logic
  deriving Repr, DecidableEq, Inhabited, Hashable

def Fk.flags (k : Fk) (a b : W) : Flags := match k with | .add => .add a b | .sub => .sub a b | .logic => .logic a

inductive Alu where
  | add | sub | and | or | xor | cmp | test
  deriving Repr, DecidableEq, Inhabited

/-- A shift takes the count modulo 64. -/
inductive Sh where
  | shl | shr | sar
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- base + index * scale + disp. -/
structure Addr where
  base : Reg
  index : Option (Reg × Nat)
  disp : W
  deriving Repr, Inhabited

/-- `load w sx`: w bytes, made 64 bits wide with zeros or (sx) with copies of the sign. `alu32` is `xor` of the low halves. -/
inductive Ins where
  | nop
  | mov (d s : Reg)
  | xchg (d s : Reg)
  | imm (d : Reg) (v : W)
  | lea (d : Reg) (a : Addr)
  | load (w : Nat) (sx : Bool) (d : Reg) (a : Addr)
  | store (w : Nat) (a : Addr) (s : Reg)
  /-- load of 8 bytes, o after where fs points -/
  | fsload (d : Reg) (o : W)
  /-- where the arguments of the program lie, to d (x27 of AArch64, which kic gives nothing else) -/
  | args (d : Reg)
  | alu (o : Alu) (d s : Reg)
  | alui (o : Alu) (d : Reg) (v : W)
  | zero (d : Reg)
  | imul (d s : Reg)
  | mulu (s : Reg)
  | muls (s : Reg)
  | divu (s : Reg)
  | divs (s : Reg)
  | cqo
  | shi (o : Sh) (d : Reg) (n : Nat)
  | shc (o : Sh) (d : Reg)
  | set (c : Cc) (d : Reg)
  /-- `adc d, 0`: d and the carry of the flags -/
  | carry (d : Reg)
  | zx8 (d s : Reg)
  | zx32 (d s : Reg)
  | push (s : Reg)
  | pop (d : Reg)
  | jcc (c : Cc) (t : Nat)
  | jmp (t : Nat)
  | call (t : Nat)
  /-- a call of the address in a register -/
  | callr (s : Reg)
  | ret
  | trap
  | sys
  /-- `rep movsb`: rcx bytes from rsi on go to rdi on -/
  | movs
  /-- load of 8 bytes from the address a -/
  | absload (d : Reg) (a : W)
  /-- The entry of a function with `:slot true`: on to the function whose address lies at c, if it is not 0 (it is in rcx, x16 or t0 then). k is not 0 on
  ARM and RISC-V, where the word k bytes under the stack pointer is written first, as a call would. -/
  | slot (k : Nat) (c : W)
  /-- `test` of the low half of d with itself -/
  | test32 (d : Reg)
  /-- `guardLand`: a stop, as far as is said here -/
  | land
  /-- `guardStep`, `guardPar` or `guardLeave`, all of it: rcx and rdx are lost -/
  | count
  /-- nothing is known of this register any more -/
  | lose (d : Reg)
  /-- piece k of `pieces`, all of it -/
  | piece (k : Nat)
  -- what the words of ARM are made of
  /-- d := a op b; the flags stay -/
  | bin (o : Bin) (d a b : Reg)
  | bini (o : Bin) (d a : Reg) (v : W)
  /-- the flags of a and b -/
  | flag (k : Fk) (a b : Reg)
  | flagi (k : Fk) (a : Reg) (v : W)
  /-- the low n bits of a, made 64 bits wide with zeros or with copies of the sign; n is 8, 16 or 32 -/
  | ext (n : Nat) (sx : Bool) (d a : Reg)
  /-- d is 1 if the condition holds, else 0 -/
  | cset (c : Ca) (d : Reg)
  | jca (c : Ca) (t : Nat)
  /-- a jump if a is 0 (z), or if it is not -/
  | jz (z : Bool) (a : Reg) (t : Nat)
  /-- calls: the place to return to has been put into register 22 before -/
  | go (t : Nat)
  | gor (a : Reg)
  /-- back to where register 22 leads -/
  | back
  | svc
  | brk
  deriving Repr, Inhabited

/-- What kic writes for an operation on numbers with a point: its name, the registers of its operands, of what type the answer in rax is
(its highest bit, and whether it has a sign), the code. -/
structure FloatOp where
  name : String
  regs : List Reg
  top : Nat
  signed : Bool
  code : String

/-- The operations on numbers with a point, pieces of `pieces` from 4 on. A number with a point is held as its bits, one of 32 bits in the
low half of a register; the code brings it to the registers of the unit for them and back. What an operation gives is not said, only that
this is its code: `add-f64` is `movq xmm0, rax; movq xmm1, rbx; movaps xmm2, xmm1; addsd xmm2, xmm0; movaps xmm0, xmm2; movq rax, xmm0`, and
`-` (`subsd`), `*` (`mulsd`), `/` (`divsd`) are like it, for f32 with `movd` and `addss`; `lt` and `le` are `ucomisd xmm0, xmm1` and `seta` or
`setae` (b above a), `gt` and `ge` `ucomisd xmm1, xmm0`, `eq` and `ne` look at the parity too, which says NaN. `u64-to-f64` halves a number
above 2^63, turns it (`cvtsi2sd`) and doubles it. To a whole number (`cvttsd2si`) cuts towards 0; that answer is taken at once where it is from 0 to 2^63; NaN gives 0, and past the ends of the type
its nearest number: for the narrow types by a comparison with each end and `cmov`. The names with `-lit`: the same with a in rax and b in rbx, for a
that is written out: b is computed first.

`dot-f32`, `dot-f64` and `dot-i8` are the loops of `dot`: given the addresses of the first elements of a and of b, and how many there are, they read that
much memory and give the sum. `dot-q8` and `dot-q4`: the addresses of the elements of a and b, those of their scales, and the number of blocks;
`dot-gguf`: the addresses of the first block of a, of the elements of b and of their scales, the number of blocks, the bytes of a block of a and its type.
`dot-q2k`: the same for the type 10, Q2_K, whose blocks are of 256 numbers in 84 bytes: the three addresses and the number of blocks.
`dot-q45k`: the same for the types 12, Q4_K, of 144 bytes, and 13, Q5_K, of 176: at last how many bytes the fifth bits take, 0 or 32.
`dot-q6k`: the same as `dot-q2k` for the type 14, Q6_K, of 210 bytes.
`dot-q1k`: for the type 41, weights of one bit, blocks of 18 bytes for 128 numbers.
`dot-q20`: for the type 42, Q2_0, weights of two bits, blocks of 18 bytes for 64 numbers.
The first of them that runs (but `dot-f32` and `dot-f64`) asks the processor what it can do and keeps that in the 4 bytes at 0x7ffffc, which are no memory of the program.

`par-start`, `par-cells` (where the memory for the cells of `box` of a is), `par-done` and `par-wait` are what `(par a b)` has for threads. What is said of them is what they do when no thread is to be had:
nothing but to take down how much memory a may take, and then this thread runs a itself, then b. `par-start` is given the bytes of the frame,
which it copies for a thread. That a thread that runs a at the same time as b comes to the same is shown in
`Threads.lean` (`par_any`) for an a and a b neither of which writes what the other reads or writes; that the types keep them so is taken for granted.

`os-sock`, `os-serve`, `os-take`, `os-dial`, `os-limit`: the calls of the system for sockets (socket and setsockopt; rt_sigaction, bind and listen; accept; rt_sigaction and connect; setsockopt twice), with what they
read put on the stack; `os-size`: fstat with its 144 bytes there.

`os-lock`, `os-seek`, `os-cut`, `os-nap`: flock, lseek, ftruncate, nanosleep (its two numbers put on the stack).

`box-take` to `arr-grow` are the memory of `box` (examples/box.s, arr.s). `box-take`: a cell, given its bytes and where its list is; `box-give`:
the cell goes back to its list. `arr-new`: a cell for n elements of s bytes; `arr-fill`: the elements after the one of that number become copies of it; `arr-free`;
`arr-grow`: the array to which the word at a place leads gets n elements if it has fewer, and the answer is 0 if it has not, else 1 and how many it had. They change
memory (`wilds`), and nothing is said of what is there afterwards. Without memory they stop the program (3, with the line of the text
where `_` stands).

`aes-mid`, `aes-end`, `clmul`, `clmul-hi`: an instruction for ciphers on two numbers of 64 bits; `cpu-aes`: has the processor those? (on RISC-V it is 0, `Read.lean`).
`mul-hi`, `bit-len`, `div-wide`: the high half of a product, the length of a number in bits, 128 bits by 64 (examples/wide.s).

`hw-wait` to `hw-call`: what a program with no operating system under it (`x86_64-efi`) asks of its loader (examples/x86/boot.s), by a number from 4096 on. But for
`hw-time` and `hw-alarm` they change memory (`wilds`): `hw-user` runs a program of the user. -/
def floats : List FloatOp := [
  ⟨"add-f64", [3, 0], 63, false, "66480f6ec066480f6ecb0f28d1f20f58d00f28c266480f7ec0"⟩,
  ⟨"sub-f64", [3, 0], 63, false, "66480f6ec066480f6ecb0f28d1f20f5cd00f28c266480f7ec0"⟩,
  ⟨"mul-f64", [3, 0], 63, false, "66480f6ec066480f6ecb0f28d1f20f59d00f28c266480f7ec0"⟩,
  ⟨"div-f64", [3, 0], 63, false, "66480f6ec066480f6ecb0f28d1f20f5ed00f28c266480f7ec0"⟩,
  ⟨"lt-f64", [3, 0], 0, false, "66480f6ec066480f6ecb660f2ec10f97c10fb6c1"⟩,
  ⟨"le-f64", [3, 0], 0, false, "66480f6ec066480f6ecb660f2ec10f93c10fb6c1"⟩,
  ⟨"gt-f64", [3, 0], 0, false, "66480f6ec066480f6ecb660f2ec80f97c10fb6c1"⟩,
  ⟨"ge-f64", [3, 0], 0, false, "66480f6ec066480f6ecb660f2ec80f93c10fb6c1"⟩,
  ⟨"eq-f64", [3, 0], 0, false, "66480f6ec066480f6ecb660f2ec80f94c10f9bc220d10fb6c1"⟩,
  ⟨"ne-f64", [3, 0], 0, false, "66480f6ec066480f6ecb660f2ec80f95c10f9ac208d10fb6c1"⟩,
  ⟨"sqrt-f64", [0], 63, false, "66480f6ec0f20f51c066480f7ec0"⟩,
  ⟨"fma-f64", [0, 3, 6], 63, false, "66480f6ec066480f6ecb66480f6ed6c4e2f1a9c266480f7ec0"⟩,
  ⟨"u64-to-f64", [0], 63, false, "4885c07807f2480f2ac0eb174889c148d1e989c283e2014809d1f2480f2ac1f20f58c066480f7ec0"⟩,
  ⟨"f64-to-u8", [0], 7, false, "66480f6ec0f2480f2cc04885c0794c660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c04889c3b8ff0000004839c34889c1480f42cb4889c8"⟩,
  ⟨"f64-to-u16", [0], 15, false, "66480f6ec0f2480f2cc04885c0794c660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c04889c3b8ffff00004839c34889c1480f42cb4889c8"⟩,
  ⟨"f64-to-u32", [0], 31, false, "66480f6ec0f2480f2cc04885c0794c660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c04889c3b8ffffffff4839c34889c1480f42cb4889c8"⟩,
  ⟨"f64-to-u64", [0], 63, false, "66480f6ec0f2480f2cc04885c0794c660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f\
     2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c0"⟩,
  ⟨"i64-to-f64", [0], 63, false, "f2480f2ac066480f7ec0"⟩,
  ⟨"f64-to-i8", [0], 7, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c04889c3b87f0000004839c34889c1480f4ccb4889c84889c348c7c080ffffff4839c34889c1480f4fcb4889c8"⟩,
  ⟨"f64-to-i16", [0], 15, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c04889c3b8ff7f00004839c34889c1480f4ccb4889c84889c348c7c00080ffff4839c34889c1480f4fcb4889c8"⟩,
  ⟨"f64-to-i32", [0], 31, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c04889c3b8ffffff7f4839c34889c1480f4ccb4889c84889c348c7c0000000804839c34889c1480f4fcb4889c8"⟩,
  ⟨"f64-to-i64", [0], 63, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c0"⟩,
  ⟨"add-f32", [3, 0], 31, false, "660f6ec0660f6ecb0f28d1f30f58d00f28c2660f7ec0"⟩,
  ⟨"sub-f32", [3, 0], 31, false, "660f6ec0660f6ecb0f28d1f30f5cd00f28c2660f7ec0"⟩,
  ⟨"mul-f32", [3, 0], 31, false, "660f6ec0660f6ecb0f28d1f30f59d00f28c2660f7ec0"⟩,
  ⟨"div-f32", [3, 0], 31, false, "660f6ec0660f6ecb0f28d1f30f5ed00f28c2660f7ec0"⟩,
  ⟨"lt-f32", [3, 0], 0, false, "660f6ec0660f6ecb0f2ec10f97c10fb6c1"⟩,
  ⟨"le-f32", [3, 0], 0, false, "660f6ec0660f6ecb0f2ec10f93c10fb6c1"⟩,
  ⟨"gt-f32", [3, 0], 0, false, "660f6ec0660f6ecb0f2ec80f97c10fb6c1"⟩,
  ⟨"ge-f32", [3, 0], 0, false, "660f6ec0660f6ecb0f2ec80f93c10fb6c1"⟩,
  ⟨"eq-f32", [3, 0], 0, false, "660f6ec0660f6ecb0f2ec80f94c10f9bc220d10fb6c1"⟩,
  ⟨"ne-f32", [3, 0], 0, false, "660f6ec0660f6ecb0f2ec80f95c10f9ac208d10fb6c1"⟩,
  ⟨"sqrt-f32", [0], 31, false, "660f6ec0f30f51c0660f7ec0"⟩,
  ⟨"aes-mid", [0, 3], 63, false, "66480f6ec066480f6ecb660f6cc1660fefc9660f38dcc166480f7ec0"⟩,
  ⟨"aes-end", [0, 3], 63, false, "66480f6ec066480f6ecb660f6cc1660fefc9660f38ddc166480f7ec0"⟩,
  ⟨"clmul", [0, 3], 63, false, "66480f6ec066480f6ecb660f3a44c10066480f7ec0"⟩,
  ⟨"clmul-hi", [0, 3], 63, false, "66480f6ec066480f6ecb660f3a44c100660f73d80866480f7ec0"⟩,
  ⟨"cpu-aes", [], 0, false, "b8010000000fa281e10200000231c081f9020000020f94c0"⟩,
  ⟨"mul-hi", [0, 3], 63, false, "48f7e34889d0"⟩,
  ⟨"bit-len", [0], 63, false, "48c7c1ffffffff480fbdd0480f44d1488d4201"⟩,
  ⟨"div-wide", [0, 3, 6], 63, false, "4839f0730b4889c24889d848f7f6eb0748c7c0ffffffff"⟩,
  ⟨"fma-f32", [0, 3, 6], 31, false, "660f6ec0660f6ecb660f6ed6c4e271a9c2660f7ec0"⟩,
  ⟨"u64-to-f32", [0], 31, false, "4885c07807f3480f2ac0eb174889c148d1e989c283e2014809d1f3480f2ac1f30f58c0660f7ec0"⟩,
  ⟨"f32-to-u8", [0], 7, false, "660f6ec0f3480f2cc04885c079430f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c04889c3b8ff0000004839c34889c1480f42cb4889c8"⟩,
  ⟨"f32-to-u16", [0], 15, false, "660f6ec0f3480f2cc04885c079430f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c04889c3b8ffff00004839c34889c1480f42cb4889c8"⟩,
  ⟨"f32-to-u32", [0], 31, false, "660f6ec0f3480f2cc04885c079430f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c04889c3b8ffffffff4839c34889c1480f42cb4889c8"⟩,
  ⟨"f32-to-u64", [0], 63, false, "660f6ec0f3480f2cc04885c079430f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480f\
     baf83feb0b48c7c0ffffffffeb0231c0"⟩,
  ⟨"i64-to-f32", [0], 31, false, "f3480f2ac0660f7ec0"⟩,
  ⟨"f32-to-i8", [0], 7, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c04889c3b87f0000004839c34889c1480f4ccb4889c84889c348c7c080ffffff4839c34889c1480f4fcb4889c8"⟩,
  ⟨"f32-to-i16", [0], 15, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c04889c3b8ff7f00004839c34889c1480f4ccb4889c84889c348c7c00080ffff4839c34889c1480f4fcb4889c8"⟩,
  ⟨"f32-to-i32", [0], 31, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c04889c3b8ffffff7f4839c34889c1480f4ccb4889c84889c348c7c0000000804839c34889c1480f4fcb4889c8"⟩,
  ⟨"f32-to-i64", [0], 63, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c0"⟩,
  ⟨"f32-to-f64", [0], 63, false, "660f6ec0f30f5ac066480f7ec0"⟩,
  ⟨"add-f64-lit", [0, 3], 63, false, "66480f6ec866480f6ec30f28d1f20f58d00f28c266480f7ec0"⟩,
  ⟨"sub-f64-lit", [0, 3], 63, false, "66480f6ec866480f6ec30f28d1f20f5cd00f28c266480f7ec0"⟩,
  ⟨"mul-f64-lit", [0, 3], 63, false, "66480f6ec866480f6ec30f28d1f20f59d00f28c266480f7ec0"⟩,
  ⟨"div-f64-lit", [0, 3], 63, false, "66480f6ec866480f6ec30f28d1f20f5ed00f28c266480f7ec0"⟩,
  ⟨"lt-f64-lit", [0, 3], 0, false, "66480f6ec866480f6ec3660f2ec10f97c10fb6c1"⟩,
  ⟨"le-f64-lit", [0, 3], 0, false, "66480f6ec866480f6ec3660f2ec10f93c10fb6c1"⟩,
  ⟨"gt-f64-lit", [0, 3], 0, false, "66480f6ec866480f6ec3660f2ec80f97c10fb6c1"⟩,
  ⟨"ge-f64-lit", [0, 3], 0, false, "66480f6ec866480f6ec3660f2ec80f93c10fb6c1"⟩,
  ⟨"eq-f64-lit", [0, 3], 0, false, "66480f6ec866480f6ec3660f2ec80f94c10f9bc220d10fb6c1"⟩,
  ⟨"ne-f64-lit", [0, 3], 0, false, "66480f6ec866480f6ec3660f2ec80f95c10f9ac208d10fb6c1"⟩,
  ⟨"add-f32-lit", [0, 3], 31, false, "660f6ec8660f6ec30f28d1f30f58d00f28c2660f7ec0"⟩,
  ⟨"sub-f32-lit", [0, 3], 31, false, "660f6ec8660f6ec30f28d1f30f5cd00f28c2660f7ec0"⟩,
  ⟨"mul-f32-lit", [0, 3], 31, false, "660f6ec8660f6ec30f28d1f30f59d00f28c2660f7ec0"⟩,
  ⟨"div-f32-lit", [0, 3], 31, false, "660f6ec8660f6ec30f28d1f30f5ed00f28c2660f7ec0"⟩,
  ⟨"lt-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec10f97c10fb6c1"⟩,
  ⟨"le-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec10f93c10fb6c1"⟩,
  ⟨"gt-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec80f97c10fb6c1"⟩,
  ⟨"ge-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec80f93c10fb6c1"⟩,
  ⟨"eq-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec80f94c10f9bc220d10fb6c1"⟩,
  ⟨"ne-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec80f95c10f9ac208d10fb6c1"⟩,
  ⟨"dot-f32", [6, 7, 8], 31, false, "48c7c2fcffffff4c89c14821d14989cab800000000488d6424f048890424488944240841b9000000000f57db4d39d10f92c20fb6c24885c00f84210000004a8d0c8e0f10014a8d0c8f0f10\
     090f59c10f58d84983c104e9d1ffffff0f1f40000f111c248b04248b5c2404660f6ec0660f6ecb0f28d1f30f58d00f28c2660f7ec08904248b4424088b5c240c660f6ec0660f6ecb0f28d1\
     f30f58d00f28c28b1c24660f6ecb0f28d1f30f58d00f28c2660f7ec08904244d39c10f92c20fb6c24885c00f843f000000428b048e428b1c8f660f6ec0660f6ecb0f28d1f30f59d00f28c2\
     8b1c24660f6ecb0f28d1f30f58d00f28c2660f7ec08904244983c101e9b3ffffff0f1f40008b0424488b1c24488d642410"⟩,
  ⟨"dot-f64", [6, 7, 8], 63, false, "4d89c14983e1f80f57c00f57c90f57d20f57db31c04c39c87354660f1024c6660f102cc7660f59e5660f58c4660f1064c610660f106cc710660f59e5660f58cc660f1064c620660f106cc720660f59e5660f58d4660f1064c630660f106cc730660f59e5660f58dc4883c008eba7660f58c2660f58cb660f58c1660f28c8660f15c9f20f58c14c39c07313f20f1024c6f20f5924c7f20f58c448ffc0ebe866480f7ec0"⟩,
  ⟨"dot-i8", [6, 7, 8], 31, true, "8b0425fcff7f0085c075564989c94989d341ba01000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641\
     ba0200000044891425fcff7f004489d04c89c94c89da83f80275524d89c24983e2e0c5e1efdb4531c94d39d17330c4a27d20040ec4a27d200c0fc5fdf5c1c4a27d204c0e10c4a27d20540f\
     10c5f5f5cac5e5fed8c5e5fed94983c120ebcbc4e37d39d901c5e1fed9c5f877eb614d89c24983e2f0660fefdb4531c94d39d1734ef3420f6f040ef3420f6f0c0f660f6fd0660f60d2660f\
     71e208660f6fe1660f60e4660f71e408660ff5d4660ffeda660f68c0660f71e008660f68c9660f71e108660ff5c1660ffed84983c110ebad660f70c34e660ffed8660f70c3b1660ffed866\
     0f7ed84d39c17314420fbe0c0e420fbe140f0fafca01c849ffc1ebe74863c0"⟩,
  ⟨"dot-q8", [7, 12, 2, 10, 6], 31, false, "8b0425fcff7f0085c075564989c94989d341b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641\
     b80200000044890425fcff7f004489c04c89c94c89da83f802757fc5c057ff4885f6746ac4e27d2007c4c27d200c24c5fdf5c1c4e27d204f10c4c27d20542410c5f5f5cac5fdfec1c4e37d\
     39c101c5f9fec1c5f970c84ec5f9fec1c5f970c8b1c5f9fec1c5fa102ac4c152592ac5f85bc0c5fa59c5c5c258f84883c7204983c4204883c2044983c20448ffce7596c5f97ef8c5f877e9\
     e40000000f57ff4885f60f84d4000000660fefdbf30f6f07f3410f6f0c24660f6fd0660f60d2660f71e208660f6fe1660f60e4660f71e408660ff5d4660ffeda660f68c0660f71e008660f\
     68c9660f71e108660ff5c1660ffed8f30f6f4710f3410f6f4c2410660f6fd0660f60d2660f71e208660f6fe1660f60e4660f71e408660ff5d4660ffeda660f68c0660f71e008660f68c966\
     0f71e108660ff5c1660ffed8660f70c34e660ffed8660f70c3b1660ffed80f5bdbf30f102af3410f1032f30f59eef30f59ddf30f58fb4883c7204983c4204883c2044983c20448ffcee923\
     ffffff660f7ef8"⟩,
  ⟨"dot-q4", [7, 12, 2, 10, 6], 31, false, "8b0425fcff7f0085c075564989c94989d341b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641\
     b80200000044890425fcff7f004489c04c89c94c89da83f8020f85b2000000c5c057ffb80f0f0f0fc5796ec0c4427d58c0b801000100c5796ed0c4427d58d2b808080808c5796ec8c4427d\
     58c94885f67473c5fa6f07c5f171d004c4e37d38c101c4c17ddbc0c4c17e6f0c24c4e27d04c1c4e23504c9c5fdf9c1c4c17df5c2c4e37d39c101c5f9fec1c5f970c84ec5f9fec1c5f970c8\
     b1c5f9fec1c5fa102ac4c152592ac5f85bc0c5fa59c5c5c258f84883c7104983c4204883c2044983c20448ffce758dc5f97ef8c5f877e9230100000f57ffb80f0f0f0f66440f6ec066450f\
     70c000b80808080866440f6ec866450f70c9004885f60f84f3000000660fefdbf30f6f0766440f6fd066410f71d20466450fdbd066450ff8d166410fdbc066410ff8c1f3410f6f0c24660f\
     6fd0660f60d2660f71e208660f6fe1660f60e4660f71e408660ff5d4660ffeda660f68c0660f71e008660f68c9660f71e108660ff5c1660ffed866410f6fc2f3410f6f4c2410660f6fd066\
     0f60d2660f71e208660f6fe1660f60e4660f71e408660ff5d4660ffeda660f68c0660f71e008660f68c9660f71e108660ff5c1660ffed8660f70c34e660ffed8660f70c3b1660ffed80f5b\
     dbf30f102af3410f1032f30f59eef30f59ddf30f58fb4883c7104983c4204883c2044983c20448ffcee904ffffff660f7ef8"⟩,
  ⟨"dot-gguf", [7, 12, 10, 6, 1, 2], 31, false, "31c083fa027505b80808080866440f6ec866450f70c9008b0425fcff7f0085c075564989c94989d341b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e006\
     83f8067517b80700000031c90fa2f7c320000000740641b80200000044890425fcff7f004489c04c89c94c89da83f8020f85e4010000c5c057ffb80f0f0f0fc5796ec0c4427d58c0b80100\
     0100c5796ed0c4427d58d2c4427d78c9c4412574dbc4427d1cdb4885f60f84a001000083fa080f848200000083fa030f84e9000000c5fa6f4702c5f171d004c4e37d38c101c4c17ddbc0c4\
     c17e6f0c24c4e27d04c1c4e23504c9c5fdf9c1c4c17df5c2c4e37d39c101c5f9fec1c5f970c84ec5f9fec1c5f970c8b1c5f9fec1c5f96e2fc4e27913edc4c152592ac5f85bc0c5fa59c5c5\
     c258f84801cf4983c4204983c20448ffce758ce915010000c4e27d204702c4c27d200c24c5fdf5c1c4e27d204f12c4c27d20542410c5f5f5cac5fdfec1c4e37d39c101c5f9fec1c5f970c8\
     4ec5f9fec1c5f970c8b1c5f9fec1c5f96e2fc4e27913edc4c152592ac5f85bc0c5fa59c5c5c258f84801cf4983c4204983c20448ffce7595e9a5000000c5fa6f4704c5f171d004c4e37d38\
     c101c4c17ddbc0c4c17e6f0c24c4e27d04c1c4e22504d9c4c165f5dac4c17df5c2c4e37d39c101c5f9fec1c5f970c84ec5f9fec1c5f970c8b1c5f9fec1c4e37d39d901c5e1fed9c5f970cb\
     4ec5e1fed9c5f970cbb1c5e1fed9c5f96e2fc4e27913edc5f85bc0c5f85bdbc5fa59c5c5fa16f5c5ca59dbc5fa58c3c4c17a5902c5c258f84801cf4983c4204983c20448ffce0f855bffff\
     ffc5f97ef8c5f877e9f00100000f57ffb80f0f0f0f66440f6ec066450f70c000b80000807766440f6ed84885f60f84c60100000fb7070fbfd825ff7f0000c1e00d660f6ee8f3410f59eb3d\
     0000800f72090d0000807f660f6ee881e300000080660f6ef30f56ee83fa087427f30f6f440ff066440f6fd066410f71d20466450fdbd066450ff8d166410fdbc066410ff8c1eb0bf30f6f\
     4702f3440f6f5712f3410f6f0c24660f6fd8660f60db660f71e308660f6fe1660f60e4660f71e408660ff5dc660f68c0660f71e008660f68c9660f71e108660ff5c1660ffed8f3410f6f4c\
     241066410f6fd2660f60d2660f71e208660f6fe1660f60e4660f71e408660ff5d4660ffeda66450f68d266410f71e208660f68c9660f71e10866440ff5d166410ffeda660f70c34e660ffe\
     d8660f70c3b1660ffed80f5bdbf3410f103283fa03741ff30f59eef30f59ddf30f58fb4801cf4983c4204983c20448ffcee9c8fefffff30f59ddb880808080660f6ee0660f70e400660fef\
     d2f3410f6f0424f3410f6f4c2410660fefc4660fefcc660ff6c2660ff6ca660ffec1660f70c84e660ffec1660f7ec02d00100000f30f2ac00fb747020fbfd825ff7f0000c1e00d660f6ee8\
     f3410f59eb3d0000800f72090d0000807f660f6ee881e300000080660f6ee30f56ecf30f59e8f30f58ddf30f59def30f58fbe956ffffff660f7ef8"⟩,
  ⟨"dot-q2k", [7, 12, 10, 6], 31, false, "8b0425fcff7f0085c0754a41b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641b80200000044890425fcff7f004489c083f8020f8510010000c5\
     c057ffb803030303c5796ec0c4427d58c0b801010101c5796ec8c4427d58c9b80f000f00c5796ed0c4427d58d2c44125efdb4885f60f84c80000000fb74750c5f96ee8c4e27913ed0fb74752c5f96ef0c4e27913f631d289d083e004c5fe6f\
     44c71089d083e00301c0c5f96ec8c5fdd1c1c4c17ddbc0c4c17e6f0c24c4e27d04c1c4e23504c9c4e279321457c4e3fd00d250c5ff70d200c5fe70d200c4c16ddbdac5ed71d204c5a5f9d2c5fdf5c3c5f5f5cac4e27d02c1c4e37d39c101c5\
     f9fec1c4e27902c0c5f85bc0c5f970c801c5fa59c5c5f259cec5fa58c1c4c17a5902c5c258f84983c4204983c204ffc283fa080f8560ffffff4883c75448ffcee92fffffffc5f97ef8c5f877e91a0100000f57ffb80000807766440f6ec048\
     85f60f840001000031d24531c04531c94531db4489d8c1e804488d04500fb61c0789d083e004498d04c30fb644071089d183e10301c9d3e883e00389d983e10f0fafc1430fbe0c1c0fafc14101c0c1eb040fafd94129d941ffc34183fb2075\
     b3f3410f2ac0f3410f2ac90fb747500fbfd825ff7f0000c1e00d660f6ee8f3410f59e83d0000800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59c50fb747520fbfd825ff7f0000c1e00d660f6ee8f3410f59e83d0000\
     800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59cdf30f58c1f3410f5902f30f58f84983c4204983c204ffc283fa080f850effffff4883c75448ffcee9f7feffff660f7ef8"⟩,
  ⟨"dot-q45k", [7, 12, 10, 6, 11], 31, false, "8b0425fcff7f0085c0754a41b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641b80200000044890425fcff7f004489c083f8020f8585010000c5\
     c057ffb80f0f0f0fc5796ec0c4427d58c0b801010101c5796ec8c4427d58c9b801000100c5796ed0c4427d58d24489d8d1e883e010b9010101010fafc1c5796ed8c4427d58db4885f60f84290100000fb707c5f96ee8c4e27913ed0fb74702\
     c5f96ef0c4e27913f631d289d0d1e8c1e0054c01d8c5fe6f44071089d083e001c1e002c5f96ec8c5fdd1c1c4c17ddbc0c5fe6f5710c5f96ecac5edd1d1c5ed71f204c4c16ddbd3c5fdebc2c4c17e6f0c24c4e27d04c1c4e23504c9c4c17df5\
     c2c4c175f5cac4e27d02c1c4e37d39c101c5f9fec1c4e27902c0c4c1797ec0c5f970c801c4c1797ec983fa0473120fb644170483e03f0fb64c170883e13feb260fb644170889c183e00fc1e9040fb61c17c1eb06c1e30409d80fb65c1704c1\
     eb06c1e30409d9410fafc0410fafc931db29cbc5f96ec0c5f85bc0c5f96ecbc5f85bc9c5fa59c5c5f259cec5fa58c1c4c17a5902c5c258f84983c4204983c204ffc283fa080f8502ffffff4a8dbc1f9000000048ffcee9cefeffffc5f97ef8\
     c5f877e96b0100000f57ffb80000807766440f6ec04885f60f845101000031d24531c04531c931db0fb6441f1089d1d3e8c1e00483e0104489d9d1e921c8410fbe0c1c4101c90fafc14101c089d0d1e8c1e0054c01d84801d80fb644071089\
     d183e101c1e102d3e883e00f410fbe0c1c0fafc14101c0ffc383fb2075ab83fa0473120fb644170483e03f0fb64c170883e13feb260fb644170889c183e00fc1e9040fb61c17c1eb06c1e30409d80fb65c1704c1eb06c1e30409d9410fafc0\
     410fafc931db29cbf30f2ac0f30f2acb0fb7070fbfd825ff7f0000c1e00d660f6ee8f3410f59e83d0000800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59c50fb747020fbfd825ff7f0000c1e00d660f6ee8f3410f59\
     e83d0000800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59cdf30f58c1f3410f5902f30f58f84983c4204983c204ffc283fa080f85c1feffff4a8dbc1f9000000048ffcee9a6feffff660f7ef8"⟩,
  ⟨"dot-q6k", [7, 12, 10, 6], 31, false, "8b0425fcff7f0085c0754a41b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641b80200000044890425fcff7f004489c083f8020f8525010000c5\
     c057ffb80f0f0f0fc5796ec0c4427d58c0b820202020c5796ec8c4427d58c9b830303030c5796ed0c4427d58d24885f60f84e20000000fb787d0000000c5f96ee8c4e27913ed31d289d083e004c1e00489d183e101c1e1054801c8c5fe6f04\
     0789d083e00201c0c5f96ec8c5fdd1c1c4c17ddbc089d083e004c5fe6f94c78000000089d083e00301c0c5f96ec8c5edd1d1c5ed71f204c4c16ddbd2c5fdebc2c4c17e6f0c24c4e27d04c1c4e23504c9c5fdf9c1c4e279229457c0000000c4\
     e3fd00d250c5ff70d200c5fe70d200c5fdf5c2c4e37d39c101c5f9fec1c4e27902c0c4e27902c0c5f85bc0c5fa59c5c4c17a5902c5c258f84983c4204983c204ffc283fa080f853fffffff4881c7d200000048ffcee915ffffffc5f97ef8c5\
     f877e9060100000f57ffb80000807766440f6ec04885f60f84ec00000031d24531c04531db89d083e004c1e00489d183e101c1e1054801c84c01d80fb6040789d183e10201c9d3e883e00f4189c189d083e004498d04c30fb6840780000000\
     89d183e10301c9d3e8c1e00483e0304409c883e820430fbe0c1c0fafc14489d9c1e904488d0c510fbe8c0fc00000000fafc14101c041ffc34183fb207588f3410f2ac00fb787d00000000fbfd825ff7f0000c1e00d660f6ee8f3410f59e83d\
     0000800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59c5f3410f5902f30f58f84983c4204983c204ffc283fa080f8525ffffff4881c7d200000048ffcee90bffffff660f7ef8"⟩,
  ⟨"dot-q1k", [7, 12, 10, 6], 31, false, "8b0425fcff7f0085c0754a41b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641b80200000044890425fcff7f004489c083f8020f85de000000c5\
     c057ff48b80102040810204080c461f96ec0c4427d59c0b801010101c5796ec8c4427d58c9b802020202c5796ed0c4427d58d24885f60f84950000000fb707c5f96ee8c4e27913ed31d2c4e27d32449702c5ff70c000c5fe70c000c5ed71f0\
     08c5fdebc2c4c17ddbc0c4c17d74c0c4c17ddbc2c4c17e6f0c24c4e27d04c1c4e23504c9c5fdf9c1c4c16d71d108c5fdf5c2c4e37d39c101c5f9fec1c4e27902c0c4e27902c0c5f85bc0c5fa59c5c4c17a5902c5c258f84983c4204983c204\
     ffc283fa0475854883c71248ffcee962ffffffc5f97ef8c5f877e9ba0000000f57ffb80000807766440f6ec04885f60f84a000000031d24531c04531db4489d9c1e903488d0c910fb6440f024489d983e107d3e883e00101c083e801430fbe\
     0c1c0fafc14101c041ffc34183fb2075cdf3410f2ac00fb7070fbfd825ff7f0000c1e00d660f6ee8f3410f59e83d0000800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59c5f3410f5902f30f58f84983c4204983c204\
     ffc283fa040f856effffff4883c71248ffcee957ffffff660f7ef8"⟩,
  ⟨"dot-q20", [7, 12, 10, 6], 31, false, "8b0425fcff7f0085c0754a41b801000000b8010000000fa281e10000001881f900000018752431c90f01d083e00683f8067517b80700000031c90fa2f7c320000000740641b80200000044890425fcff7f004489c083f8020f85bf000000c5\
     c057ffb801010101c5796ec8c4427d58c9b803030303c5796ed0c4427d58d24885f60f848a0000000fb707c5f96ee8c4e27913ed31d2c4e27d3144d702c5ed72f006c5fdebc2c5ed72f00cc5fdebc2c4c17ddbc2c4c17e6f0c24c4e27d04c1\
     c4e23504c9c5fdf9c1c4c16d71d108c5fdf5c2c4e37d39c101c5f9fec1c4e27902c0c4e27902c0c5f85bc0c5fa59c5c4c17a5902c5c258f84983c4204983c204ffc283fa0275904883c71248ffcee96dffffffc5f97ef8c5f877e9ba000000\
     0f57ffb80000807766440f6ec04885f60f84a000000031d24531c04531db4489d9c1e902488d0cd10fb6440f024489d983e10301c9d3e883e00383e801430fbe0c1c0fafc14101c041ffc34183fb2075cdf3410f2ac00fb7070fbfd825ff7f\
     0000c1e00d660f6ee8f3410f59e83d0000800f72090d0000807f660f6ee881e300000080660f6ef30f56eef30f59c5f3410f5902f30f58f84983c4204983c204ffc283fa020f856effffff4883c71248ffcee957ffffff660f7ef8"⟩,
  ⟨"axpby", [6, 7, 8, 0, 3], 63, false, "660f6ed0660f6edb660f70d200660f70db004983f80472200f10060f59c20f100f0f59cb0f58c10f11064883c6104883c7104983e804ebda4d85c0742c8b06660f6ec08b07660f6ec8f30f59c2f30f59cbf30f58c1660f7ec089064883c6044883c7044983e801ebcf"⟩,
  ⟨"vaxpby", [6, 7, 8, 0, 3], 63, false, "660f6edb660f70db004983f80472270f10060f10100f59c20f100f0f59cb0f58c10f11064883c6104883c7104883c0104983e804ebd34d85c074368b0e660f6ec18b08660f6ed18b0f660f6ec9f30f59c2f30f59cbf30f58c1660f7ec1890e4883c6044883c7044883c0044983e801ebc5"⟩,
  ⟨"copy", [6, 7, 8], 63, false, "4983f80472140f10070f11064883c6104883c7104983e804ebe64d85c074128b0f890e4883c6044883c7044983e801ebe9"⟩,
  ⟨"move", [6, 7, 8], 63, false, "4889f04829f848c1e8034c39c072194d85c0742331c0488b0cc748890cc648ffc04c39c072f0eb0f4a8b4cc7f84a894cc6f849ffc875f1"⟩,
  ⟨"fill", [6, 8, 0], 63, false, "4d85c0740a4a8944c6f849ffc875f6"⟩,
  ⟨"par-start", [2], 63, false, "48895424f8bb1000800041b93f000000833b00750bb901000000870b85c9745e4883c31041ffc975e74c8b63084d85e4753f31ffbe00100000ba0300000041ba2200000049c7c0ff\
    ffffffb8090000000f054885c078254989c431c0f04c0fb16308740d4c89e74989c4b80b0000000f054c89e341b9ff000000eb9431db4885db740d4c8b63084d85e40f8550010000\
    be0b00000048c1e62b41ba2240000049c7c0ffffffff4531c931ff31d2b8090000000f054885c07919b80100000048c1e02b4829c675e2be0100000048c1e622eb1e4889c7b80b00\
    00000f054889f148c1e92b83c11bbe0100000048d3e6eb364889f048c1e81f83f801762a48c1e60831ff31d2b8090000000f054885c078104889c7b80b0000000f0548c1ee08eb06\
    48c1ee09ebca31ffba03000000b8090000000f054885c0791148d1ee4889f048c1e81c75e1e9ca0100004889c74889f248c1ea024c8da410000000ffba10000000b81c0000000f05\
    4989f148c1ee03498dbc24000000014829f7be0000100031d2b80a0000000f0549d1e94b8d8c0c0000ff00498db424e0fbff0048899e0804000048898e180400004c8d9614040000\
    41c70201000000bf000f2d0031d24c8d8610040000b8380000000f054885c00f881201000074674885db74044c896308488b4c24f8498dbc24d0ffff004829cf4989bc24d8ffff00\
    4889eec1e903f348a5488d056b01000049898424e0ffff00498dbc24f0ffff00b801000000870783f8020f853a010000be01000000ba01000000b8ca0000000f05e924010000498d\
    bc240000000148893f48c747100000040031f6b8830000000f05498dbc24f0ffff000f314189c18b17f7c201000000752ef3900f314429c83da086010072e831c0ba02000000f00f\
    b117a901000000750e31f64531d2b8ca0000000f05ebc8498bac24d8ffff00488d65f04c892424498b8424f8ffff004c29e0482d0000ff0048d1e84d8dbc24000000014d89fe4929\
    c648d1e84d8d2c064981c70000100041ffa424e0ffff00498bb424f8ffff004c29e64881ee0000ff004889f048d1e8498dbc24000000014829c748d1e6b80b0000000f054885db74\
    06c7030000000064488b0425080000004883780800752348bf00000000800000004c01ff4839c7731148c74708000000006448893c2508000000"⟩,
  ⟨"par-cells", [], 63, false, "64488b0c2508000000488b14244885d27428488d81000001004889818800000048f7da488d9411000001ff48d1ea4801c248899180000000eb2b488b5424284839ca742c488b9280\
    00000048899180000000488b542428488b92880000004889918800000048c7819000000000000000"⟩,
  ⟨"par-done", [], 63, false, "4c8b24244d85e47448498b9c24e8ffff00498dbc24f0ffff0031c0870783f8037511be01000000ba01000000b8ca0000000f054885db7410498b8424e0ffff00482d19010000ffe0\
    31ffb83c0000000f05488b442428644889042508000000"⟩,
  ⟨"par-wait", [], 63, false, "4c8b24244d85e40f84ab000000498b9c24e8ffff00498dbc24f0ffff004885db751c498dbc24f4ffff008b1785d2745b31f64531d2b8ca0000000f05ebec0f314189c18b17f7c201\
    0000007436f3900f314429c83da086010072e8b801000000ba03000000f00fb117a9010000007413ba0300000031f64531d2b8ca0000000f05ebc0c70300000000eb2d498bb424f8\
    ffff004c29e64881ee0000ff004889f048d1e8498dbc24000000014829c748d1e6b80b0000000f05"⟩,
  ⟨"guard-enter", [0], 63, false, ""⟩,
  ⟨"guard-cells", [], 63, false, "488b0c24488b91800000004885d275374889ca48c1ea20741648ba000000003c00000048be0000000030000000eb0aba00000040be000000304889918000000048\
    89b188000000488bb18800000064488b0c2508000000488991800000004829ca480351304839f2480f4cd64889918800000048c7819000000000000000"⟩,
  ⟨"os-sock", [], 63, false, "b802000000bb01000000be00000000b929000000565741524889f24989fa4889de4889c789c80f05415a5f5e4989c1bf01000000488d6424f048893c244c89c8bb01000000be0200000048\
     89e741b804000000b936000000565741524889f24989fa4889de4889c789c80f05415a5f5e4883c4104c89c8"⟩,
  ⟨"os-serve", [3, 0], 63, false, "4989c24989dcbf01000000ba00000000488d6424f048891424ba000000004889542408488d6424f048893c24ba000000004889542408b80d0000004889e3be00000000bf08000000b90d00\
     0000565741524889f24989fa4889de4889c789c80f05415a5f5e4883c4204c89d04c89e3488d6424f048890424ba0000000048895424084989d94c89c84889e3be10000000b93100000056\
     5741524889f24989fa4889de4889c789c80f05415a5f5e4883c4104883f8007c254c89c8bb80000000b932000000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"os-dial", [3, 0], 63, false, "4989c24989dcbf01000000ba00000000488d6424f048891424ba000000004889542408488d6424f048893c24ba000000004889542408b80d0000004889e3be00000000bf08000000b90d00\
     0000565741524889f24989fa4889de4889c789c80f05415a5f5e4883c4204c89d04c89e3488d6424f048890424ba0000000048895424084889d84889e3be10000000b92a00000056574152\
     4889f24989fa4889de4889c789c80f05415a5f5e4883c410"⟩,
  ⟨"os-limit", [3, 0], 63, false, "4989da488d6424f048890424ba0000000048895424084c89d0bb01000000be140000004889e741b810000000b936000000565741524889f24989fa4889de4889c789c80f05415a5f5e4c89\
     d0bb01000000be150000004889e741b810000000b936000000565741524889f24989fa4889de4889c789c80f05415a5f5e4883c410"⟩,
  ⟨"os-take", [0], 63, false, "bb00000000be00000000b92b000000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"os-size", [0], 63, false, "4881eca00000004889e3b905000000565741524889f24989fa4889de4889c789c80f05415a5f5e4883f8007c07488b442430eb0748c7c0ffffffff4881c4a0000000"⟩,
  ⟨"box-take", [6, 7], 63, false, "64488b0c25080000004883b990000000007412488b04394885c07409488b1048891439eb61488b81800000004885c075304889ca48c1ea20741648b8000000003c00000048ba0000000030\
     000000eb0ab800000040ba00000030488991880000004889c2482b91880000004839f2730cbf______00b83c000000cc904829f048898180000000"⟩,
  ⟨"box-give", [3, 7], 63, false, "64488b0c25080000004883b990000000007522ba0803000048c7841190000000000000004883ea0875ee48c7819000000001000000488b143948891348891c39"⟩,
  ⟨"arr-new", [0, 3], 63, false, "4889c14885c97502ffc14889ca48c1ea25740cbf______00b83c000000cc90480fafcb4883c1084881f90004000077174883c10f4883e1f04889ce48d1e9488db990000000eb2a48ffc948\
     0fbdc9ffc183f92b760cbf______00b83c000000cc90be0100000048d3e6488d3ccd4002000064488b0c25080000004883b990000000007412488b04394885c07409488b1048891439eb61\
     488b81800000004885c075304889ca48c1ea20741648b8000000003c00000048ba0000000030000000eb0ab800000040ba00000030488991880000004889c2482b91880000004839f2730c\
     bf______00b83c000000cc904829f048898180000000"⟩,
  ⟨"arr-fill", [0, 6, 3], 63, false, "488b084829f1761648ffc9480fafcb480faff3488d743008488d3c1ef3a4"⟩,
  ⟨"arr-free", [0, 3], 63, false, "4989c0488b084885c97502ffc14889ca48c1ea25740cbf______00b83c000000cc90480fafcb4883c1084881f90004000077174883c10f4883e1f04889ce48d1e9488db990000000eb2a48\
     ffc9480fbdc9ffc183f92b760cbf______00b83c000000cc90be0100000048d3e6488d3ccd4002000064488b0c25080000004883b990000000007522ba0803000048c78411900000000000\
     00004883ea0875ee48c7819000000001000000488b14394989104c890439"⟩,
  ⟨"arr-grow", [3, 0, 6], 63, false, "4989d94989c04889f34d8b114d8b1a31c04d39d80f86450200004c89d94885c97502ffc14889ca48c1ea25740cbf______00b83c000000cc90480fafcb4883c1084881f900040000771748\
     83c10f4883e1f04889ce48d1e9488db990000000eb2a48ffc9480fbdc9ffc183f92b760cbf______00b83c000000cc90be0100000048d3e6488d3ccd400200004889f84c89c14885c97502\
     ffc14889ca48c1ea25740cbf______00b83c000000cc90480fafcb4883c1084881f90004000077174883c10f4883e1f04889ce48d1e9488db990000000eb2a48ffc9480fbdc9ffc183f92b\
     760cbf______00b83c000000cc90be0100000048d3e6488d3ccd400200004839f80f845001000064488b0c25080000004883b990000000007412488b04394885c07409488b1048891439eb\
     61488b81800000004885c075304889ca48c1ea20741648b8000000003c00000048ba0000000030000000eb0ab800000040ba00000030488991880000004889c2482b91880000004839f273\
     0cbf______00b83c000000cc904829f0488981800000004c89d64889c74c89d9480fafcb4883c108f3a44989014c89d94885c97502ffc14889ca48c1ea25740cbf______00b83c000000cc\
     90480fafcb4883c1084881f90004000077174883c10f4883e1f04889ce48d1e9488db990000000eb2a48ffc9480fbdc9ffc183f92b760cbf______00b83c000000cc90be0100000048d3e6\
     488d3ccd4002000064488b0c25080000004883b990000000007522ba0803000048c7841190000000000000004883ea0875ee48c7819000000001000000488b14394989124c8914394d8b11\
     4d8902498d4301"⟩,
  ⟨"os-lock", [0], 63, false, "bb06000000b949000000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"os-call", [0, 3, 6, 7, 8, 9, 10], 63, false, "4889fa4889df4d87c24d87c80f05"⟩,
  ⟨"os-seek", [0, 3], 63, false, "be00000000b908000000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"os-cut", [0, 3], 63, false, "b94d000000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"os-time", [], 63, false, "4883ec104889e3b800000000b9e4000000565741524889f24989fa4889de4889c789c80f05415a5f5e488b0424488b5c24084883c410be00ca000048baffff0000ffffffff4821d6ba00009a3b4809d64889c2480fafd64801da4889d0"⟩,
  ⟨"os-nap", [0, 3], 63, false, "4883ec104889042448895c24084889e0bb00000000b923000000565741524889f24989fa4889de4889c789c80f05415a5f5e4883c410"⟩,
  ⟨"hw-wait", [], 63, false, "b900100000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"hw-time", [], 63, false, "b901100000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"hw-alarm", [0], 63, false, "b903100000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"hw-user", [0], 63, false, "b904100000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"hw-start", [0, 3, 6], 63, false, "b905100000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"hw-hart", [0], 63, false, "b906100000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"hw-call", [0, 3, 6], 63, false, "b900110000565741524889f24989fa4889de4889c789c80f05415a5f5e"⟩,
  ⟨"print-str", [0], 63, false, "488b10488d7008bf01000000b8010000000f054885c07f374883f8f575394989f04989d148b80100000004000000504889e7be01000000baffffffffb8070000000f054883c4084c89c64c89caebb84801c64829c277b04883ec10c604240a4889e6ba01000000bf01000000b8010000000f054885c07f374883f8f575394989f04989d148b80100000004000000504889e7be01000000baffffffffb8070000000f054883c4084c89c64c89caebb84801c64829c277b04883c410"⟩,
  ⟨"print-u64", [0], 63, false, "4883ec20488d74241fc6060ab90a00000031db31d248f7f180c23048ffce88164885c075ee85db740648ffcec6062d488d5424204829f2bf01000000b8010000000f054885c07f374883f8f575394989f04989d148b80100000004000000504889e7be01000000baffffffffb8070000000f054883c4084c89c64c89caebb84801c64829c277b04883c420"⟩,
  ⟨"print-i64", [0], 63, false, "4883ec20488d74241fc6060ab90a00000031db4885c0790848f7d8bb0100000031d248f7f180c23048ffce88164885c075ee85db740648ffcec6062d488d5424204829f2bf01000000b8010000000f054885c07f374883f8f575394989f04989d148b80100000004000000504889e7be01000000baffffffffb8070000000f054883c4084c89c64c89caebb84801c64829c277b04883c420"⟩,
  ⟨"load-fn", [0, 7, 6], 63, false, "415541564157554889e5488d58084c8b2041b8010000004983fc400f828700000048b96b6963636f64653148390b75784c39630877724c8b630848397b1075684839731875625348\
     8b7b204c89e6ba0300000041ba2200100049c7c0ffffffff4531c9b8090000000f055b41b802000000483b432075314889c74889de4c89e1f3a44889c74c89e6ba05000000b80a00\
     00000f0541b8020000004885c07509488b4328ffd04989c04c89c04889ec5d415f415e415d"⟩]

/-- The same for AArch64: the pieces that `Arm.decode` knows by their words, with `arm` before the name. -/
def arms : List FloatOp := [
  ⟨"arm add-f64", [3, 0], 63, false, "0000679e2100679e2028601e0000669e"⟩,
  ⟨"arm sub-f64", [3, 0], 63, false, "0000679e2100679e2038601e0000669e"⟩,
  ⟨"arm mul-f64", [3, 0], 63, false, "0000679e2100679e2008601e0000669e"⟩,
  ⟨"arm div-f64", [3, 0], 63, false, "0000679e2100679e2018601e0000669e"⟩,
  ⟨"arm lt-f64", [3, 0], 0, false, "0000679e2100679e2020601ee0579f9a"⟩,
  ⟨"arm le-f64", [3, 0], 0, false, "0000679e2100679e2020601ee0879f9a"⟩,
  ⟨"arm gt-f64", [3, 0], 0, false, "0000679e2100679e2020601ee0d79f9a"⟩,
  ⟨"arm ge-f64", [3, 0], 0, false, "0000679e2100679e2020601ee0b79f9a"⟩,
  ⟨"arm eq-f64", [3, 0], 0, false, "0000679e2100679e2020601ee0179f9a"⟩,
  ⟨"arm ne-f64", [3, 0], 0, false, "0000679e2100679e2020601ee0079f9a"⟩,
  ⟨"arm sqrt-f64", [0], 63, false, "0000679e00c0611e0000669e"⟩,
  ⟨"arm fma-f64", [0, 3, 6], 63, false, "0000679e2100679e4200679e0008411f0000669e"⟩,
  ⟨"arm u64-to-f64", [0], 63, false, "0000639e0000669e"⟩,
  ⟨"arm f64-to-u8", [0], 7, false, "0000679e0000799ee10300aae01f80d23f0000eb2030809a"⟩,
  ⟨"arm f64-to-u16", [0], 15, false, "0000679e0000799ee10300aae0ff9fd23f0000eb2030809a"⟩,
  ⟨"arm f64-to-u32", [0], 31, false, "0000679e0000799ee10300aae0ff9fd2e0ffbff23f0000eb2030809a"⟩,
  ⟨"arm f64-to-u64", [0], 63, false, "0000679e0000799e"⟩,
  ⟨"arm i64-to-f64", [0], 63, false, "0000629e0000669e"⟩,
  ⟨"arm f64-to-i8", [0], 7, true, "0000679e0000789ee10300aae00f80d23f0000eb20b0809ae10300aae00f80923f0000eb20c0809a"⟩,
  ⟨"arm f64-to-i16", [0], 15, true, "0000679e0000789ee10300aae0ff8fd23f0000eb20b0809ae10300aae0ff8f923f0000eb20c0809a"⟩,
  ⟨"arm f64-to-i32", [0], 31, true, "0000679e0000789ee10300aae0ff9fd2e0ffaff23f0000eb20b0809ae10300aa000080d20000b0f2e0ffdff2e0fffff23f0000eb20c0809a"⟩,
  ⟨"arm f64-to-i64", [0], 63, true, "0000679e0000789e"⟩,
  ⟨"arm add-f32", [3, 0], 31, false, "0000271e2100271e2028201e0000261e"⟩,
  ⟨"arm sub-f32", [3, 0], 31, false, "0000271e2100271e2038201e0000261e"⟩,
  ⟨"arm mul-f32", [3, 0], 31, false, "0000271e2100271e2008201e0000261e"⟩,
  ⟨"arm div-f32", [3, 0], 31, false, "0000271e2100271e2018201e0000261e"⟩,
  ⟨"arm lt-f32", [3, 0], 0, false, "0000271e2100271e2020201ee0579f9a"⟩,
  ⟨"arm le-f32", [3, 0], 0, false, "0000271e2100271e2020201ee0879f9a"⟩,
  ⟨"arm gt-f32", [3, 0], 0, false, "0000271e2100271e2020201ee0d79f9a"⟩,
  ⟨"arm ge-f32", [3, 0], 0, false, "0000271e2100271e2020201ee0b79f9a"⟩,
  ⟨"arm eq-f32", [3, 0], 0, false, "0000271e2100271e2020201ee0179f9a"⟩,
  ⟨"arm ne-f32", [3, 0], 0, false, "0000271e2100271e2020201ee0079f9a"⟩,
  ⟨"arm sqrt-f32", [0], 31, false, "0000271e00c0211e0000261e"⟩,
  ⟨"arm aes-mid", [0, 3], 63, false, "0000679e201c184e01e4006f2048284e0068284e0000669e"⟩,
  ⟨"arm aes-end", [0, 3], 63, false, "0000679e201c184e01e4006f2048284e0000669e"⟩,
  ⟨"arm clmul", [0, 3], 63, false, "0000679e2100679e00e0e10e0000669e"⟩,
  ⟨"arm clmul-hi", [0, 3], 63, false, "0000679e2100679e00e0e10e003c184e"⟩,
  ⟨"arm cpu-aes", [], 0, false, "000638d5001c44d31f0400f1e0979f9a"⟩,
  ⟨"arm mul-hi", [0, 3], 63, false, "007cc19b"⟩,
  ⟨"arm bit-len", [0], 63, false, "0010c0da010880d2200000cb"⟩,
  ⟨"arm div-wide", [0, 3, 6], 63, false, "1f0002eb420500544310c0da4220c39a0020c39a24fc41d3651440d28424c59a000004aa2120c39a46fc60d3e703022a24fc60d30308c69a6580069b68fc60d3a80000b5687c079b908005aa1f0110eba9000054630400d1a500068ba8fc60d3e8feffb48080008b6080029bf10303aae403012a0308c69a6580069b68fc60d3a80000b5687c079b908005aa1f0110eba9000054630400d1a500068ba8fc60d3e8feffb46080118b0200001400008092"⟩,
  ⟨"arm fma-f32", [0, 3, 6], 31, false, "0000271e2100271e4200271e0008011f0000261e"⟩,
  ⟨"arm u64-to-f32", [0], 31, false, "0000239e0000261e"⟩,
  ⟨"arm f32-to-u8", [0], 7, false, "0000271e0000399ee10300aae01f80d23f0000eb2030809a"⟩,
  ⟨"arm f32-to-u16", [0], 15, false, "0000271e0000399ee10300aae0ff9fd23f0000eb2030809a"⟩,
  ⟨"arm f32-to-u32", [0], 31, false, "0000271e0000399ee10300aae0ff9fd2e0ffbff23f0000eb2030809a"⟩,
  ⟨"arm f32-to-u64", [0], 63, false, "0000271e0000399e"⟩,
  ⟨"arm i64-to-f32", [0], 31, false, "0000229e0000261e"⟩,
  ⟨"arm f32-to-i8", [0], 7, true, "0000271e0000389ee10300aae00f80d23f0000eb20b0809ae10300aae00f80923f0000eb20c0809a"⟩,
  ⟨"arm f32-to-i16", [0], 15, true, "0000271e0000389ee10300aae0ff8fd23f0000eb20b0809ae10300aae0ff8f923f0000eb20c0809a"⟩,
  ⟨"arm f32-to-i32", [0], 31, true, "0000271e0000389ee10300aae0ff9fd2e0ffaff23f0000eb20b0809ae10300aa000080d20000b0f2e0ffdff2e0fffff23f0000eb20c0809a"⟩,
  ⟨"arm f32-to-i64", [0], 63, true, "0000271e0000389e"⟩,
  ⟨"arm f32-to-f64", [0], 63, false, "0000271e00c0221e0000669e"⟩,
  ⟨"arm add-f64-lit", [0, 3], 63, false, "0100679e2000679e2028601e0000669e"⟩,
  ⟨"arm sub-f64-lit", [0, 3], 63, false, "0100679e2000679e2038601e0000669e"⟩,
  ⟨"arm mul-f64-lit", [0, 3], 63, false, "0100679e2000679e2008601e0000669e"⟩,
  ⟨"arm div-f64-lit", [0, 3], 63, false, "0100679e2000679e2018601e0000669e"⟩,
  ⟨"arm lt-f64-lit", [0, 3], 0, false, "0100679e2000679e2020601ee0579f9a"⟩,
  ⟨"arm le-f64-lit", [0, 3], 0, false, "0100679e2000679e2020601ee0879f9a"⟩,
  ⟨"arm gt-f64-lit", [0, 3], 0, false, "0100679e2000679e2020601ee0d79f9a"⟩,
  ⟨"arm ge-f64-lit", [0, 3], 0, false, "0100679e2000679e2020601ee0b79f9a"⟩,
  ⟨"arm eq-f64-lit", [0, 3], 0, false, "0100679e2000679e2020601ee0179f9a"⟩,
  ⟨"arm ne-f64-lit", [0, 3], 0, false, "0100679e2000679e2020601ee0079f9a"⟩,
  ⟨"arm add-f32-lit", [0, 3], 31, false, "0100271e2000271e2028201e0000261e"⟩,
  ⟨"arm sub-f32-lit", [0, 3], 31, false, "0100271e2000271e2038201e0000261e"⟩,
  ⟨"arm mul-f32-lit", [0, 3], 31, false, "0100271e2000271e2008201e0000261e"⟩,
  ⟨"arm div-f32-lit", [0, 3], 31, false, "0100271e2000271e2018201e0000261e"⟩,
  ⟨"arm lt-f32-lit", [0, 3], 0, false, "0100271e2000271e2020201ee0579f9a"⟩,
  ⟨"arm le-f32-lit", [0, 3], 0, false, "0100271e2000271e2020201ee0879f9a"⟩,
  ⟨"arm gt-f32-lit", [0, 3], 0, false, "0100271e2000271e2020201ee0d79f9a"⟩,
  ⟨"arm ge-f32-lit", [0, 3], 0, false, "0100271e2000271e2020201ee0b79f9a"⟩,
  ⟨"arm eq-f32-lit", [0, 3], 0, false, "0100271e2000271e2020201ee0179f9a"⟩,
  ⟨"arm ne-f32-lit", [0, 3], 0, false, "0100271e2000271e2020201ee0079f9a"⟩,
  ⟨"arm f64-to-f32", [0], 31, false, "0000679e0040621e0000261e"⟩,
  ⟨"arm os-spawn", [0, 3], 63, false, "240040f925200091a400048b060080d2bf0004ebe2000054a7004039a5040091e20006aaa20000b4e60307aaf9ffff17000080923e000014e90300aaea0301aa200280d2010080d2020080\
     d2030080d2040080d2881b80d2010000d4a00400b52bfd60d36b0100b5e00309aa210080d2020080d2080380d2010000d4e00309aa410080d2020080d2080380d2010000d4ff0740d1ed03\
     00914c0140f94b2100916c010c8b7f010cebe20000546e014039ae000034ab8500f86e154038eeffff35f9ffff17bf0100f9630340f9620f038b42400091e00340f9e1030091a81b80d201\
     0000d4e00f80d2c80b80d2010000d4ff4300d1e21f8052e20300b9e1030091020080d2030080d2882080d2010000d4e00340b9ff43009101184092610000b42000029102000014003c48d3"⟩,
  ⟨"arm os-clock", [], 63, false, "ff4300d1e1030091200080d2280e80d2010000d4e00340f9e10740f9ff430091024099d24273a7f20004029b"⟩,
  ⟨"arm os-exec", [0, 3], 63, false, "620f008b630340f9630f038b6320009164200091e00301aae10303aae30304aa040082d2282380d2010000d4"⟩,
  ⟨"arm os-time", [], 63, false, "ff4300d1e1030091000080d2280e80d2010000d4e00340f9e10740f9ff430091024099d24273a7f20004029b"⟩,
  ⟨"arm os-lock", [0], 63, false, "c10080d2080480d2010000d4"⟩,
  ⟨"arm os-call", [0, 3, 6, 7, 8, 9, 10], 63, false, "e80300aae00301aae10302aae20303aae30304aae40305aae50306aa010000d4"⟩,
  ⟨"arm os-seek", [0, 3], 63, false, "020080d2c80780d2010000d4"⟩,
  ⟨"arm os-cut", [0, 3], 63, false, "c80580d2010000d4"⟩,
  ⟨"arm os-nap", [0, 3], 63, false, "ff4300d1e00300f9e10700f9e0030091010080d2a80c80d2010000d4ff430091"⟩,
  ⟨"arm os-size", [0], 63, false, "ff8302d1e1030091080a80d2010000d41f0000f16b000054e01b40f90200001400008092ff830291"⟩,
  ⟨"arm os-sock", [], 63, false, "400080d2210080d2020080d2c81880d2010000d4e50300aa230080d2e30f1ff8e00305aa210080d2420080d2e3030091840080d2081a80d2010000d4ff430091e00305aa"⟩,
  ⟨"arm os-serve", [3, 0], 63, false, "e60300aae70301aa230080d2ff0f1ff8ff0700f9e30f1ff8ff0700f9a00180d2e1030091020080d2030180d2c81080d2010000d4ff830091e00306aae10307aae00f1ff8ff0700f9e50301\
     aae00305aae1030091020280d2081980d2010000d4ff4300911f0000f1ab000054e00305aa011080d2281980d2010000d4"⟩,
  ⟨"arm os-dial", [3, 0], 63, false, "e60300aae70301aa230080d2ff0f1ff8ff0700f9e30f1ff8ff0700f9a00180d2e1030091020080d2030180d2c81080d2010000d4ff830091e00306aae10307aae00f1ff8ff0700f9e00301\
     aae1030091020280d2681980d2010000d4ff430091"⟩,
  ⟨"arm os-limit", [3, 0], 63, false, "e60301aae00f1ff8ff0700f9e00306aa210080d2820280d2e3030091040280d2081a80d2010000d4e00306aa210080d2a20280d2e3030091040280d2081a80d2010000d4ff430091\
     "⟩,
  ⟨"arm os-take", [0], 63, false, "010080d2020080d2481980d2010000d4"⟩,
  ⟨"arm dot-f32", [6, 7, 8], 31, false, "86f47e92000080d2e00f1ff8e00700f9050080d2631c236ebf0006ebe0279f9a200100b44708058be000c03d6708058be100c03d00dc216e63d4204ea5100091f6ffff17e303803de00340\
     b9e10740b90000271e2100271e2028201e0000261ee00300b9e00b40b9e10f40b90000271e2100271e2028201ee10340b92100271e2028201e0000261ee00300b9bf0004ebe0279f9aa001\
     00b4407865b8617865b80000271e2100271e2008201ee10340b92100271e2028201e0000261ee00300b9a5040091f2ffff17e00340b9e10741f8"⟩,
  ⟨"arm dot-f64", [6, 7, 8], 63, false, "86f07d9200e4006f01e4006f02e4006f03e4006f050080d2bf0006ebe20100544414c1ac7044c1ac461cc1ac724cc1ac84dc706ea5dc716ec6dc726ee7dc736e00d4644e21d4654e42d466\
     4e63d4674ea5200091f1ffff1700d4624e21d4634e00d4614e00d8707ebf0004ebe2000054448440fc658440fc8408651e0028641ea5040091f9ffff170000669e"⟩,
  ⟨"arm dot-i8", [6, 7, 8], 31, true, "86ec7c92631c236e050080d2bf0006eb220100544068e53c6168e53c04c0210e05c0214e8368604ea368604ea5400091f7ffff1763b8b14e6000261ebf0004ebc20000544168e5386768e5\
     382000071ba5040091faffff17007c4093"⟩,
  ⟨"arm dot-q8", [6, 7, 28, 24, 9], 31, false, "e703271e850200b44004c1ac6210c1ac05c0220e06c0224ea328604ec368604e25c0240e26c0244ea368604ec368604e63b8b14e63d8215ec54540bc464540bca508261ea308231ee72823\
     1ea50400d1edffff17e000261e"⟩,
  ⟨"arm dot-q4", [6, 7, 28, 24, 9], 31, false, "e703271e450300b44004c13c6210c1ace5e5004f011c254e00040c6f05e5004f2184256e0084256e25c0220e26c0224ea328604ec368604e05c0240e06c0244ea368604ec368604e63b8b1\
     4e63d8215ec54540bc464540bca508261ea308231ee728231ea50400d1e7ffff17e000261e"⟩,
  ⟨"arm axpby", [6, 7, 8, 0, 3], 63, false, "020c044e230c044e9f1000f1630100544000c03d6100c03d00dc226e21dc236e00d4214e4000803d4240009163400091841000d1f5ffff17c40100b4470040b9e000271e670040b9e100271e0008221e2108231e0028211e0700261e470000b94210009163100091840400d1f3ffff17"⟩,
  ⟨"arm vaxpby", [6, 7, 8, 0, 3], 63, false, "230c044e9f1000f1a30100544000c03d0200c03d6100c03d00dc226e21dc236e00d4214e4000803d424000916340009100400091841000d1f3ffff17240200b4470040b9e000271e070040b9e200271e670040b9e100271e0008221e2108231e0028211e0700261e470000b9421000916310009100100091840400d1f0ffff17"⟩,
  ⟨"arm copy", [6, 7, 8], 63, false, "9f1000f1e30000546000c03d4000803d4240009163400091841000d1f9ffff17e40000b4670040b9470000b94210009163100091840400d1faffff17"⟩,
  ⟨"arm move", [6, 7, 8], 63, false, "400003cb00fc43d31f0004eb03010054010080d23f0004eb22010054607861f8407821f821040091fbffff17840400d1607864f8407824f8a4ffffb5"⟩,
  ⟨"arm fill", [6, 8, 0], 63, false, "840000b4840400d1407824f8fdffff17"⟩,
  ⟨"arm box-take", [6, 7], 63, false, "49d03bd5290540f92a4940f9ca0000b4206963f8800000b40a0040f92a6923f813000014204140f9000100b58007c0d20a06c0d22bfd60d36b0000b50000a8d20a00a6d22a4500f9\
     2a4540f90a000acb5f0102eb82000054LLLLLLLLa80b80d2TTTTTTTT000002cb204100f9"⟩,
  ⟨"arm box-give", [3, 7], 63, false, "49d03bd5290540f92a4940f90a0100b52a4102912b610e915f8d00f85f010bebc3ffff542a0080d22a4900f92a6963f82a0000f9216923f8"⟩,
  ⟨"arm arr-new", [0, 3], 63, false, "ec0300aa9f0100f18c159f9a8dfd65d38d0000b4LLLLLLLLa80b80d2TTTTTTTT8c7d019b8c2100919f0110f1c80000548c3d00918ded7c92aefd41d3ce4102910e0000148c0500d1\
     8e11c0da0f0880d2ee010ecbdfad00f189000054LLLLLLLLa80b80d2TTTTTTTT2d0080d2ad21ce9acef17dd3ce01099149d03bd5290540f92a4940f9ca0000b420696ef8800000b4\
     0a0040f92a692ef813000014204140f9000100b58007c0d20a06c0d22bfd60d36b0000b50000a8d20a00a6d22a4500f92a4540f90a000acb5f010deb82000054LLLLLLLLa80b80d2\
     TTTTTTTT00000dcb204100f9"⟩,
  ⟨"arm arr-fill", [0, 6, 3], 63, false, "040040f99f0002eb89010054840400d1840002cb847c019b4300019b632000916200018ba40000b46514403845140038840400d1fcffff17"⟩,
  ⟨"arm arr-free", [0, 3], 63, false, "e40300aa050040f9ec0305aa9f0100f18c159f9a8dfd65d38d0000b4LLLLLLLLa80b80d2TTTTTTTT8c7d019b8c2100919f0110f1c80000548c3d00918ded7c92aefd41d3ce410291\
     0e0000148c0500d18e11c0da0f0880d2ee010ecbdfad00f189000054LLLLLLLLa80b80d2TTTTTTTT2d0080d2ad21ce9acef17dd3ce01099149d03bd5290540f92a4940f90a0100b5\
     2a4102912b610e915f8d00f85f010bebc3ffff542a0080d22a4900f92a696ef88a0000f924692ef8"⟩,
  ⟨"arm arr-grow", [3, 0, 6], 63, false, "f00300aa250040f9a30040f9000080d21f0203eba90e0054ec0303aa9f0100f18c159f9a8dfd65d38d0000b4LLLLLLLLa80b80d2TTTTTTTT8c7d029b8c2100919f0110f1c8000054\
     8c3d00918ded7c92aefd41d3ce4102910e0000148c0500d18e11c0da0f0880d2ee010ecbdfad00f189000054LLLLLLLLa80b80d2TTTTTTTT2d0080d2ad21ce9acef17dd3ce010991\
     e4030eaaec0310aa9f0100f18c159f9a8dfd65d38d0000b4LLLLLLLLa80b80d2TTTTTTTT8c7d029b8c2100919f0110f1c80000548c3d00918ded7c92aefd41d3ce4102910e000014\
     8c0500d18e11c0da0f0880d2ee010ecbdfad00f189000054LLLLLLLLa80b80d2TTTTTTTT2d0080d2ad21ce9acef17dd3ce0109919f000eeb8006005449d03bd5290540f92a4940f9\
     ca0000b420696ef8800000b40a0040f92a692ef813000014204140f9000100b58007c0d20a06c0d22bfd60d36b0000b50000a8d20a00a6d22a4500f92a4540f90a000acb5f010deb\
     82000054LLLLLLLLa80b80d2TTTTTTTT00000dcb204100f9667c029bc6200091e70305aae80300aaea1440380a150038c60400d1a6ffffb5200000f949d03bd5290540f92a4940f9\
     0a0100b52a4102912b610e915f8d00f85f010bebc3ffff542a0080d22a4900f92a6964f8aa0000f9256924f8e50300aab00000f960040091"⟩,
  ⟨"arm par-start", [6], 63, false, "ef0302aa0110a0d221400091e60780d22400805222fc5f8882000035247c0388a3ffff351f00001421400091c60400f121ffff542a200091490140f9a90200b5000080d2010082d2\
    620080d2430480d204008092050080d2c81b80d2010000d4010080d21f0000f1cb01005449fd5fc8a90000b540fd03c8a3ffff35e90300aa04000014010082d2e81a80d2010000d4\
    e10309aae61f80d224008052deffff17e90301aa690000b4270540f9a70a00b50600cbd2430488d204008092050080d2000080d2e10306aa020080d2c81b80d2010000d41f0000f1\
    ca0000540a00c1d2c6000aebe1feff548600c0d208000014e81a80d2010000d4cafc6bd34a6d0091260080d2c620ca9a10000014cafc5fd35f0500f1a9010054000080d2c1dc78d3\
    020080d2c81b80d2010000d41f0000f18b000054e81a80d2010000d403000014c6fc41d3f2ffff17000080d2e10306aa620080d2c81b80d2010000d41f0000f1aa000054c6fc41d3\
    cafc5cd3eafeffb56f0000140708468b0a20a0d2e7000acb020280d2281d80d2010000d40a20a0d2e0000a8b000c46cb0102a0d2020080d2481c80d2010000d4ea1fa0d2e2000a8b\
    4204468bea1fa0d20afc9ff2e1000a8b290400f9220c00f92450009122008052820000b9a005a0d200e081f2020080d223400091881b80d2010000d41f0000f18b080054600300b4\
    490000b4270500f9ea1fa0d20af49ff2e6000a8bd35000a9d55801a9d76002a9c3000191c6000fcb66801ff8e2031daa408440f8c08400f8ef2100f1a1ffff54250a0010650401f8\
    2200805262fc9f88e00303aa210080d2220080d2480c80d2010000d4460000140a20a0d2e0000a8b000000f98100a0d2010800f9010080d2881080d2010000d4ea1fa0d20afe9ff2\
    e3000a8b62fcdf885f04007120010054e00303aa010080d2e40303aa030080d2480c80d2010000d4e30304aaf6ffff17664001d1d35040a9d55841a9d76042a97d805ef8bf4300d1\
    e70300f9620440f9ea1fa0d2ea000a8b42000acb0a20a0d2ea000a8b5a0542cb590b428b5c01449165005ff8a0001fd6ea1fa0d20aff9ff2e0686af8ea1fa0d2ea000a8b01000acb\
    40414091000441cb21f87fd3e81a80d2010000d4490000b43ffd9f8842d03bd5400440f9040440f9e40000b50410c0d28403048b9f0000eb620000549f0400f9440400f9"⟩,
  ⟨"arm par-cells", [], 63, false, "49d03bd5290540f9ea0340f90a0100b42a010acbeb1fa0d24a010bcb2b4140916a054a8b2a2d08a906000014ea1740f95f0109eb800000544b3148a92b3108a93f4900f9"⟩,
  ⟨"arm par-done", [], 63, false, "e70340f9670200b4ea1fa0d20afc9ff2e5000a8ba60440f9a34000917ffc9f88e00303aa210080d2220080d2480c80d2010000d4860000b4a00040f900f003d100001fd6000080d2\
    a80b80d2010000d4e01740f942d03bd5400400f9"⟩,
  ⟨"arm par-wait", [], 63, false, "e70340f9c70300b4ea1fa0d20afc9ff2e6000a8bc90440f9c3400091490000b5c350009162fcdf8822010034e00303aa010080d2e40303aa030080d2480c80d2010000d4e30304aa\
    f7ffff17690000b43ffd9f880a000014c00c40f9ea1fa0d2ea000a8b01000acb40414091000441cb21f87fd3e81a80d2010000d4"⟩,
  ⟨"arm guard-enter", [0], 63, false, "49d03bd52a0540f90b00c4d21f000beb00908b9a00001c8b00fc3f9100cc74924b0540d11f000beb00908b9a1f001ceb82000054LLLLLLLLa80b80d2TTTTTTTT0c00f8920d0080d2\
     4e0540f96e0000b44c0140f94d1d40f9eb0340f97f010ceb6b918c9a8c010bcb4c0100f90b0000f9eb0300911d2c01a9196802a91c1800f90c001ccb0e08a0d29f010eeb8c218e9a\
     6b010ccb7f010deb6b218d9a0b1c00f9135004a9155805a9176006a9ea0300f9AAAAAAAA0b0400f9200500f9"⟩,
  ⟨"arm guard-cells", [], 63, false, "49d03bd5290540f9ea0340f94b3148a90b0100b58b07c0d20c06c0d24dfd60d36d0000b50b00a8d20c00a6d24b3108a92d1940f92d010dcb6d010dcbbf010ceb8cb18d9a2b3108a9\
     3f4900f9"⟩,
  ⟨"arm dot-gguf", [6, 7, 24, 9, 28, 27], 31, false, "10e5004fbf0900f14000005410e4004ff1e5004fe703271ea50500b46210c1acbf2100f10001005446000e8bc000df3c011c314e00040c6f2184306e0084306e030000144120c03c\
     4020c13c25c0220e26c0224ea328604ec368604e05c0240e06c0244ea368604ec368604e63b8b14e63d8215e4500407da540e21e464540bcbf0d00f1e0000054a508261ea308231e\
     e728231e42000e8ba50400d1dfffff17a308231e4228204e8268204e4238704e42d8215e4504407da540e21ea508221e6328251ec308231ef2ffff17e000261e"⟩,
  ⟨"arm print-str", [0], 63, false, "020040f901200091080880d2200080d2010000d41f0000f16c0200541f2c00b181020054e50301aae60302aa200080d28000c0f2e00f1ff8e0030091210080d2020080d2030080d2040080d2280980d2010000d4ff430091e10305aae20306aaeaffff172100008b420000ebe8fcff54ff4300d1430180d2e3030039e1030091220080d2080880d2200080d2010000d41f0000f16c0200541f2c00b181020054e50301aae60302aa200080d28000c0f2e00f1ff8e0030091210080d2020080d2030080d2040080d2280980d2010000d4ff430091e10305aae20306aaeaffff172100008b420000ebe8fcff54ff430091"⟩,
  ⟨"arm print-u64", [0], 63, false, "ff8300d1e27f0091430180d243000039070080d20408c39a8580039ba5c00091420400d145000039e00304aa40ffffb5870000b4a50580d2420400d145000039e4830091840002cbe10302aae20304aa080880d2200080d2010000d41f0000f16c0200541f2c00b181020054e50301aae60302aa200080d28000c0f2e00f1ff8e0030091210080d2020080d2030080d2040080d2280980d2010000d4ff430091e10305aae20306aaeaffff172100008b420000ebe8fcff54ff830091"⟩,
  ⟨"arm print-i64", [0], 63, false, "ff8300d1e27f0091430180d243000039070080d21f0000f16a000054e00300cb270080d20408c39a8580039ba5c00091420400d145000039e00304aa40ffffb5870000b4a50580d2420400d145000039e4830091840002cbe10302aae20304aa080880d2200080d2010000d41f0000f16c0200541f2c00b181020054e50301aae60302aa200080d28000c0f2e00f1ff8e0030091210080d2020080d2030080d2040080d2280980d2010000d4ff430091e10305aae20306aaeaffff172100008b420000ebe8fcff54ff830091"⟩,
  ⟨"arm load-fn", [0, 9, 8], 63, false, "fd7bbfa9f353bfa9fa73bfa9f90f1ff813200091140040f9200080d29f0201f183070054612d8dd2616cacf2e18dccf2a12ce6f2620e40a93f0002eba10600547f0014eb68060054\
     f40303aa620e41a95f0005ebe10500547f0004eba1050054601240f9e10314aa620080d2430480d20302a0f204008092050080d2c81b80d2010000d4611240f91f0001eb400080d2\
     01040054020080d2636a623823682238420400915f0014eb83ffff54020080d22300028b237b0bd5424000915f0014eb83ffff549f3b03d5020080d22300028b23750bd542400091\
     5f0014eb83ffff549f3b03d5df3f03d5e00301aae10314aaa20080d2481c80d2010000d4e10300aa400080d2610000b5611640f920003fd6f90741f8fa73c1a8f353c1a8fd7bc1a8"⟩]

/-- The same for RISC-V, with `rv`, for `Rv.decode`. -/
def rvs : List FloatOp := [
  ⟨"rv add-f64", [3, 0], 63, false, "530005f2d38005f253800002530500e2"⟩,
  ⟨"rv sub-f64", [3, 0], 63, false, "530005f2d38005f25380000a530500e2"⟩,
  ⟨"rv mul-f64", [3, 0], 63, false, "530005f2d38005f253800012530500e2"⟩,
  ⟨"rv div-f64", [3, 0], 63, false, "530005f2d38005f25380001a530500e2"⟩,
  ⟨"rv lt-f64", [3, 0], 0, false, "530005f2d38005f2539500a2"⟩,
  ⟨"rv le-f64", [3, 0], 0, false, "530005f2d38005f2538500a2"⟩,
  ⟨"rv gt-f64", [3, 0], 0, false, "530005f2d38005f2531510a2"⟩,
  ⟨"rv ge-f64", [3, 0], 0, false, "530005f2d38005f2530510a2"⟩,
  ⟨"rv eq-f64", [3, 0], 0, false, "530005f2d38005f253a500a2"⟩,
  ⟨"rv ne-f64", [3, 0], 0, false, "530005f2d38005f253a500a213351500"⟩,
  ⟨"rv sqrt-f64", [0], 63, false, "530005f25300005a530500e2"⟩,
  ⟨"rv fma-f64", [0, 3, 6], 63, false, "530005f2d38005f2530106f243001012530500e2"⟩,
  ⟨"rv u64-to-f64", [0], 63, false, "530035d2530500e2"⟩,
  ⟨"rv f64-to-u8", [0], 7, false, "530005f2531530c2d32500a2b305b0403375b500930505001305f00f63f4a50013850500"⟩,
  ⟨"rv f64-to-u16", [0], 15, false, "530005f2531530c2d32500a2b305b0403375b50093050500370501001305f5ff63f4a50013850500"⟩,
  ⟨"rv f64-to-u32", [0], 31, false, "530005f2531530c2d32500a2b305b0403375b500930505009702000003b5c2006f00c000ffffffff0000000063f4a50013850500"⟩,
  ⟨"rv f64-to-u64", [0], 63, false, "530005f2531530c2d32500a2b305b0403375b500"⟩,
  ⟨"rv i64-to-f64", [0], 63, false, "530025d2530500e2"⟩,
  ⟨"rv f64-to-i8", [0], 7, true, "530005f2531520c2d32500a2b305b0403375b500930505001305f00763d4a5001385050093050500130500f86354b50013850500"⟩,
  ⟨"rv f64-to-i16", [0], 15, true, "530005f2531520c2d32500a2b305b0403375b50093050500378500001305f5ff63d4a50013850500930505009702000003b5c2006f00c0000080ffffffffffff6354b50013850500"⟩,
  ⟨"rv f64-to-i32", [0], 31, true, "530005f2531520c2d32500a2b305b0403375b500930505009702000003b5c2006f00c000ffffff7f0000000063d4a50013850500930505009702000003b5c2006f00c00000000080ffffffff6354b50013850500"⟩,
  ⟨"rv f64-to-i64", [0], 63, true, "530005f2531520c2d32500a2b305b0403375b500"⟩,
  ⟨"rv add-f32", [3, 0], 31, false, "530005f0d38005f053800000530500e0"⟩,
  ⟨"rv sub-f32", [3, 0], 31, false, "530005f0d38005f053800008530500e0"⟩,
  ⟨"rv mul-f32", [3, 0], 31, false, "530005f0d38005f053800010530500e0"⟩,
  ⟨"rv div-f32", [3, 0], 31, false, "530005f0d38005f053800018530500e0"⟩,
  ⟨"rv lt-f32", [3, 0], 0, false, "530005f0d38005f0539500a0"⟩,
  ⟨"rv le-f32", [3, 0], 0, false, "530005f0d38005f0538500a0"⟩,
  ⟨"rv gt-f32", [3, 0], 0, false, "530005f0d38005f0531510a0"⟩,
  ⟨"rv ge-f32", [3, 0], 0, false, "530005f0d38005f0530510a0"⟩,
  ⟨"rv eq-f32", [3, 0], 0, false, "530005f0d38005f053a500a0"⟩,
  ⟨"rv ne-f32", [3, 0], 0, false, "530005f0d38005f053a500a013351500"⟩,
  ⟨"rv sqrt-f32", [0], 31, false, "530005f053000058530500e0"⟩,
  ⟨"rv aes-mid", [0, 3], 63, false, "3305b536"⟩,
  ⟨"rv aes-end", [0, 3], 63, false, "3305b532"⟩,
  ⟨"rv clmul", [0, 3], 63, false, "3315b50a"⟩,
  ⟨"rv clmul-hi", [0, 3], 63, false, "3335b50a"⟩,
  ⟨"rv mul-hi", [0, 3], 63, false, "3335b502"⟩,
  ⟨"rv bit-len", [0], 63, false, "9305000093020002335355006306030013050300b385550093d21200e39602fe3305b500"⟩,
  ⟨"rv div-wide", [0, 3, 6], 63, false, "637ec50a634e0600131616001315150093d2f50333655500939515006ff09ffe135806029318060293d8080213d70502b3560503b3870603b307f54093d20602639a0200b3821603139307023363e300637a53009386f6ffb387070193d20702e38e02fc131505023305e500b382c60233055540939306021397050213570702b3560503b3870603b307f54093d20602639a0200b3821603139307023363e300637a53009386f6ffb387070193d20702e38e02fc338576006f0080001305f0ff"⟩,
  ⟨"rv fma-f32", [0, 3, 6], 31, false, "530005f0d38005f0530106f043001010530500e0"⟩,
  ⟨"rv u64-to-f32", [0], 31, false, "530035d0530500e0"⟩,
  ⟨"rv f32-to-u8", [0], 7, false, "530005f0531530c0d32500a0b305b0403375b500930505001305f00f63f4a50013850500"⟩,
  ⟨"rv f32-to-u16", [0], 15, false, "530005f0531530c0d32500a0b305b0403375b50093050500370501001305f5ff63f4a50013850500"⟩,
  ⟨"rv f32-to-u32", [0], 31, false, "530005f0531530c0d32500a0b305b0403375b500930505009702000003b5c2006f00c000ffffffff0000000063f4a50013850500"⟩,
  ⟨"rv f32-to-u64", [0], 63, false, "530005f0531530c0d32500a0b305b0403375b500"⟩,
  ⟨"rv i64-to-f32", [0], 31, false, "530025d0530500e0"⟩,
  ⟨"rv f32-to-i8", [0], 7, true, "530005f0531520c0d32500a0b305b0403375b500930505001305f00763d4a5001385050093050500130500f86354b50013850500"⟩,
  ⟨"rv f32-to-i16", [0], 15, true, "530005f0531520c0d32500a0b305b0403375b50093050500378500001305f5ff63d4a50013850500930505009702000003b5c2006f00c0000080ffffffffffff6354b50013850500"⟩,
  ⟨"rv f32-to-i32", [0], 31, true, "530005f0531520c0d32500a0b305b0403375b500930505009702000003b5c2006f00c000ffffff7f0000000063d4a50013850500930505009702000003b5c2006f00c00000000080ffffffff6354b50013850500"⟩,
  ⟨"rv f32-to-i64", [0], 63, true, "530005f0531520c0d32500a0b305b0403375b500"⟩,
  ⟨"rv f32-to-f64", [0], 63, false, "530005f053000042530500e2"⟩,
  ⟨"rv add-f64-lit", [0, 3], 63, false, "d30005f2538005f253800002530500e2"⟩,
  ⟨"rv sub-f64-lit", [0, 3], 63, false, "d30005f2538005f25380000a530500e2"⟩,
  ⟨"rv mul-f64-lit", [0, 3], 63, false, "d30005f2538005f253800012530500e2"⟩,
  ⟨"rv div-f64-lit", [0, 3], 63, false, "d30005f2538005f25380001a530500e2"⟩,
  ⟨"rv lt-f64-lit", [0, 3], 0, false, "d30005f2538005f2539500a2"⟩,
  ⟨"rv le-f64-lit", [0, 3], 0, false, "d30005f2538005f2538500a2"⟩,
  ⟨"rv gt-f64-lit", [0, 3], 0, false, "d30005f2538005f2531510a2"⟩,
  ⟨"rv ge-f64-lit", [0, 3], 0, false, "d30005f2538005f2530510a2"⟩,
  ⟨"rv eq-f64-lit", [0, 3], 0, false, "d30005f2538005f253a500a2"⟩,
  ⟨"rv ne-f64-lit", [0, 3], 0, false, "d30005f2538005f253a500a213351500"⟩,
  ⟨"rv add-f32-lit", [0, 3], 31, false, "d30005f0538005f053800000530500e0"⟩,
  ⟨"rv sub-f32-lit", [0, 3], 31, false, "d30005f0538005f053800008530500e0"⟩,
  ⟨"rv mul-f32-lit", [0, 3], 31, false, "d30005f0538005f053800010530500e0"⟩,
  ⟨"rv div-f32-lit", [0, 3], 31, false, "d30005f0538005f053800018530500e0"⟩,
  ⟨"rv lt-f32-lit", [0, 3], 0, false, "d30005f0538005f0539500a0"⟩,
  ⟨"rv le-f32-lit", [0, 3], 0, false, "d30005f0538005f0538500a0"⟩,
  ⟨"rv gt-f32-lit", [0, 3], 0, false, "d30005f0538005f0531510a0"⟩,
  ⟨"rv ge-f32-lit", [0, 3], 0, false, "d30005f0538005f0530510a0"⟩,
  ⟨"rv eq-f32-lit", [0, 3], 0, false, "d30005f0538005f053a500a0"⟩,
  ⟨"rv ne-f32-lit", [0, 3], 0, false, "d30005f0538005f053a500a013351500"⟩,
  ⟨"rv f64-to-f32", [0], 31, false, "530005f253001040530500e0"⟩,
  ⟨"rv os-spawn", [0, 3], 63, false, "83b2050013838500b3025300130e0000637e53008343030013031300b3eec301638a0e00138e03006ff09ffe1305f0ff6f0080109302050013830500130510019305000013060000930600\
     00130700009308c00d730000006310050a93d302026396030213850200930510001306000093088001730000001385020093052000130600009308800173000000371e00003301c141130e\
     0100833e030093038300b38ed30163f2d30303cf0300630e0f0023307e00130e8e0003cf030093831300e31c0ffe6ff01ffe23300e0083360d00939636003306dd00130606010335010093\
     0501009308d00d730000001305f0079308e00573000000130101ff9302f00f23205100930501001306000093060000930840107300000003650100130101011373f5076306030013050308\
     6f00c000135585001375f50f"⟩,
  ⟨"rv os-clock", [], 63, false, "130101ff9305010013051000930810077300000003350100833581001301010137d69a3b1b0606a03305c5023305b500"⟩,
  ⟨"rv os-exec", [0, 3], 63, false, "131535003306ad0083360d0093963600b306dd009386860013878600138505009385060093060700371700009308901173000000"⟩,
  ⟨"rv os-time", [], 63, false, "130101ff9305010013050000930810077300000003350100833581001301010137d69a3b1b0606a03305c5023305b500"⟩,
  ⟨"rv os-lock", [0], 63, false, "930560009308000273000000"⟩,
  ⟨"rv os-call", [0, 3, 6, 7, 8, 9, 10], 63, false, "9308050013850500930506001386060093060700138707009307080073000000"⟩,
  ⟨"rv os-seek", [0, 3], 63, false, "130600009308e00373000000"⟩,
  ⟨"rv os-cut", [0, 3], 63, false, "9308e00273000000"⟩,
  ⟨"rv os-nap", [0, 3], 63, false, "130101ff2330a1002334b1001305010093050000930850067300000013010101"⟩,
  ⟨"rv os-size", [0], 63, false, "130101f693050100930800057300000063460500033501036f0080001305f0ff1301010a"⟩,
  ⟨"rv os-sock", [], 63, false, "1305200093051000130600009308600c7300000093070500130101ff930610002330d10013850700930510001306200093060100130740009308000d730000001301010113850700"⟩,
  ⟨"rv os-serve", [3, 0], 63, false, "1303050093830500130101fe930610002330d1002334010023380100233c01001305d0009305010013060000930680009308600873000000130101021305030093850300130101ff2330a1\
     0023340100938705001385070093050100130600019308800c7300000013010101634a050013850700930500089308900c73000000"⟩,
  ⟨"rv os-dial", [3, 0], 63, false, "1303050093830500130101fe930610002330d1002334010023380100233c01001305d0009305010013060000930680009308600873000000130101021305030093850300130101ff2330a1\
     00233401001385050093050100130600019308b00c7300000013010101"⟩,
  ⟨"rv os-limit", [3, 0], 63, false, "13830500130101ff2330a1002334010013050300930510001306400193060100130700019308000d7300000013050300930510001306500193060100130700019308000d73000000130101\
     01"⟩,
  ⟨"rv os-take", [0], 63, false, "93050000130600009308a00c73000000"⟩,
  ⟨"rv dot-f32", [6, 7, 8], 31, false, "1378c7ff130101ff23300100233401009307000033b50701631405006f00c003939527003305b600072005003385b6008720050053f0001013f53700131525003305a1008720050053f000\
     0027200500938717006ff01ffc072001008720410053f0000027200100072081008720c10053f000008720010053f000002720010033b5e700631405006f000003939527003305b6000720\
     05003385b6008720050053f000108720010053f0000027200100938717006ff0dffc0365010013010101"⟩,
  ⟨"rv dot-f64", [6, 7, 8], 63, false, "137887ff530000f2d30000f2530100f2d30100f2530200f2d30200f2530300f2d30300f29307000063fa0709073e060087be0600537ede135370c003073e860087be8600537ede13d3f0c0\
     03073e060187be0601537ede135371c103073e860187be8601537ede13d3f1c103073e060287be0602537ede135372c203073e860287be8602537ede13d3f2c203073e060387be0603537e\
     de135373c303073e860387be8603537ede13d3f3c3031306060493860604938787006ff01ff753704002d3f0500253716102d3f1710253702002d3f030025370100263f2e702073e060087\
     be0600537ede135370c0031306860093868600938717006ff01ffe530500e2"⟩,
  ⟨"rv dot-i8", [6, 7, 8], 31, true, "130500009307000063f2e702b305f600838505003388f60003080800b38505033b05b500938717006ff01ffe"⟩,
  ⟨"rv dot-q8", [6, 7, 27, 2, 9], 31, false, "d30100f0638a070413080002130500008308060083820600b38858023b05150113061600938616001308f8ffe31208fe537005d087200f0007210300d3f0201053f00010d3f10100130f4f\
     00130343009387f7ff6ff01ffb538501e01315050213550502"⟩,
  ⟨"rv dot-q4", [6, 7, 27, 2, 9], 31, false, "d30100f0638a070613080001130500008348060093f2f800938282ff83830600b38272023b05550093d84800938888ff83830601b38878023b05150113061600938616001308f8ffe31408\
     fc93860601537005d087200f0007210300d3f0201053f00010d3f10100130f4f00130343009387f7ff6ff01ff9538501e01315050213550502"⟩,
  ⟨"rv axpby", [6, 7, 8, 0, 3], 63, false, "530105f0d38105f0630607020720060087a0060053702010d3f03010537010002720060013064600938646001307f7ff6ff09ffd"⟩,
  ⟨"rv vaxpby", [6, 7, 8, 0, 3], 63, false, "d38105f0630a0702072006000721050087a0060053702010d3f0301053701000272006001306460093864600130545001307f7ff6ff01ffd"⟩,
  ⟨"rv copy", [6, 7, 8], 63, false, "630e070007a006002720060013064600938646001307f7ff6ff09ffe"⟩,
  ⟨"rv move", [6, 7, 8], 63, false, "3305d640135535006360e5026300070403b506002330a60093868600130686001307f7ff6ff09ffe131537003306a600b386a600938686ff130686ff03b506002330a6001307f7ffe31607fe"⟩,
  ⟨"rv fill", [6, 8, 0], 63, false, "630a07002330a600130686001307f7ff6ff01fff"⟩,
  ⟨"rv box-take", [6, 7], 63, false, "8332820003b30209630e0300b383d20003b50300630805000333050023b063006f00000503b5020863140502370500403703003093d30202638a03001305f0001315250213033000\
     1313430223b4620803b38208330365406378c300LLLLLLLL9308d005TTTTTTTT3305c54023b0a208"⟩,
  ⟨"rv box-give", [3, 7], 63, false, "8332820003b302096310030213830209938382391303830023300300e36c73fe1303100023b86208b383d20003b3030023b0650023b0b300"⟩,
  ⟨"rv arr-new", [0, 3], 63, false, "13060500130e060063140e00130e1000935e5e0263880e00LLLLLLLL9308d005TTTTTTTT330ebe02130e8e00930e004063ecce01130efe00937e0eff13df1e00130f0f096f000003\
     130f8029939e1e0063f8ce01939e1e00130f8f006ff05fff930f803963f8ef01LLLLLLLL9308d005TTTTTTTT8332820003b30209630e0300b383e20103b503006308050003330500\
     23b063006f00000503b5020863140502370500403703003093d30202638a03001305f00013152502130330001313430223b4620803b38208330365406378d301LLLLLLLL9308d005\
     TTTTTTTT3305d54123b0a208"⟩,
  ⟨"rv arr-fill", [0, 6, 3], 63, false, "03370500637ee6021307f7ff3307c7403307b702b306b602b386a600938686003386b600630e070083c706002300f60093861600130616001307f7ff6ff09ffe"⟩,
  ⟨"rv arr-free", [0, 3], 63, false, "1307050083370500138e070063140e00130e1000935e5e0263880e00LLLLLLLL9308d005TTTTTTTT330ebe02130e8e00930e004063ecce01130efe00937e0eff13df1e00130f0f09\
     6f000003130f8029939e1e0063f8ce01939e1e00130f8f006ff05fff930f803963f8ef01LLLLLLLL9308d005TTTTTTTT8332820003b3020963100302138302099383823913038300\
     23300300e36c73fe1303100023b86208b383e20103b303002330670023b0e300"⟩,
  ⟨"rv arr-grow", [3, 0, 6], 63, false, "9306050003b70500833707001305000063f6d71c138e070063140e00130e1000935e5e0263880e00LLLLLLLL9308d005TTTTTTTT330ece02130e8e00930e004063ecce01130efe00\
     937e0eff13df1e00130f0f096f000003130f8029939e1e0063f8ce01939e1e00130f8f006ff05fff930f803963f8ef01LLLLLLLL9308d005TTTTTTTT13080f00138e060063140e00\
     130e1000935e5e0263880e00LLLLLLLL9308d005TTTTTTTT330ece02130e8e00930e004063ecce01130efe00937e0eff13df1e00130f0f096f000003130f8029939e1e0063f8ce01\
     939e1e00130f8f006ff05fff930f803963f8ef01LLLLLLLL9308d005TTTTTTTT630ee80d8332820003b30209630e0300b383e20103b50300630805000333050023b063006f000005\
     03b5020863140502370500403703003093d30202638a03001305f00013152502130330001313430223b4620803b38208330365406378d301LLLLLLLL9308d005TTTTTTTT3305d541\
     23b0a208338ec702130e8e00930e0700930f050003c30e0023806f00938e1e00938f1f00130efeffe3160efe23b0a5008332820003b3020963100302138302099383823913038300\
     23300300e36c73fe1303100023b86208b383020103b303002330670023b0e300130705002330d70013851700"⟩,
  ⟨"rv par-start", [6], 63, false, "93020600b7058000938505011308f0031307100003a60500631606002fa6e50c630c0606938505011308f8ffe31408fe938e850003be0e0063180e0413050000b715000013063000\
    930620021307f0ff930700009308e00d7300000093050000634c05022fbe0e14631a0e002fb6ae1ae31a06fe130e05006f000001b71500009308700d7300000093050e001308f00f\
    130710006ff01ff8138e050063060e0083338e0063900316130fb000131fbf02b7460000938626021307f0ff930700001305000093050f00130600009308e00d7300000063500502\
    930e1000939ebe02330fdf41e31e0ffc130f1000131f2f026f0000029308700d73000000935ebf02938ebe01130f1000331fdf016f00c003935eff01130610006378d60313050000\
    93158f00130600009308e00d73000000634805009308700d730000006f00c000135f1f006ff0dffc1305000093050f00130630009308e00d73000000635a0500135f1f00935ecf01\
    e3900efe6f004020935e2f00b303d501b70e0001b383d341130600019308900e73000000b70e00013385d301935e3f003305d541b7051000130600009308200e73000000b70eff00\
    3386d301935e1f003306d601b70e0001938e0efeb385d30123b4c50123bcc50013874501130610002320c70037152d00130505f013060000938605019308c00d7300000063420514\
    6304050863040e0023347e00b70e0001938e0effb386d30123b826fb23bc36fb23b046fd23b456fd23b866fd23bc76fd138806fb3308584023b406ff13060400033506002330a800\
    1306860013088800938282ffe39602fe970700009387071823b8f6fe130610000f00100323a0c60013850600930510001306100093082006730000006f008014b70e00013385d301\
    2330a500b70504002338b500930500009308400873000000b70e0001938e0effb386d30103a606000f003002130f10006302e6031385060093050000138706009306000093082006\
    73000000930607006ff05ffd03b906fb83b986fb03ba06fc83ba86fc03bb06fd83bb86fd03b486fe130104ff2330710003b6860033067640b70eff003306d641b70e0001b38dd301\
    13561600b38ccd4013561600338ccc00b70e1000b38ddd0183b706ff67800700b70e0001938e8effb38ed30103b50e00b3057540b70eff00b385d541370500013305750093de1500\
    3305d541939515009308700d7300000063060e000f00100323200e000335820003378500631e070013071000131757023387ed006376a700233407002334e200"⟩,
  ⟨"rv par-cells", [], 63, false, "83328200033301006306030233836240b703ff003303734013531300b7030100b383530023b472083303730023b062086f00c00103338102630c53008333030823b0720883338308\
    23b4720823b80208"⟩,
  ⟨"rv par-done", [], 63, false, "8333010063880304b70e0001938e0efeb387d30103b88700938607010f00100323a0060013850600930510001306100093082006730000006308080003b50700130505ed67000500\
    130500009308d00573000000033581022334a200"⟩,
  ⟨"rv par-wait", [], 63, false, "8333010063840308b70e0001938e0efe3388d301033e88009306080163140e009306480103a606000f00300263020602138506009305000013870600930600009308200673000000\
    930607006ff09ffd63080e000f00100323200e006f00000303358801b3057540b70eff00b385d541370500013305750093de15003305d541939515009308700d73000000"⟩,
  ⟨"rv guard-enter", [0], 63, false, "8332820013031000131363026374a300130503003305b501371300009303f3ff33057500b7f3ffff33757500338362406374a300130503006378b501LLLLLLLL9308d005TTTTTTTT\
     9303f0ff93d32300130e000083be820063860e0083b3020003be82030333010063f4630013830300b383634023b072002330650023388500233c250023308503233495032338b503\
     3303b541b70340006374730013830300330361406374c30113030e00233c6502233025052334350523384505233c5505233065072334750723305100AAAAAAAACCCCCCCC23346500\
     2334a200"⟩,
  ⟨"rv guard-cells", [], 63, false, "833282000333010083330308033e830863960302b7030040370e0030935e0302638a0e009303f00093932302130e3000131e4e02233073082334c30923b0720883be0203b38ed241\
     b38ed3416354de01138e0e0023b4c20923b80208"⟩,
  ⟨"rv dot-gguf", [6, 7, 2, 9, 27, 26], 31, false, "d30100f037088077530208f0638c0716034806008308160093988800b3e808011398180313584802d30008f0d3f04010b702800f63685800b702807f33685800d30008f0538108f0\
     d3802020130500009302800063825e06b305e601938505ff13080001130e80009302200063845e00130e000083c8050093f2f800b382c24183830600b38272023b05550093d84800\
     b388c84183830601b38878023b05150193851500938616001308f8ffe31408fc938606016f00c00293052600130800028388050083820600b38858023b0515019385150093861600\
     1308f8ffe31208fe537005d0072103009302300063805e02d3f0201053f00010d3f101003306e601130343009387f7ff6ff05ff053f0001013050000130800029386f6ff83820600\
     3b0555001308f8ffe31808fe93860602034826008308360093988800b3e808011398180313584802d30008f0d3f04010b702800f63685800b702807f33685800d30008f093980801\
     d38208f0d3805020d37205d0d3f0501053701000537001106ff09ff7538501e01315050213550502"⟩,
  ⟨"rv print-str", [0], 63, false, "0336050093058500930800041305100073000000634aa0041305b500631e05049382050013030600130510001315250213051500130101ff2330a100130501009305100013060000930600001307000093089004730000001301010193850200130603006ff05ffab385a5006376c5003306a6406ff05ff9130101ff9306a0002300d1009305010013061000930800041305100073000000634aa0041305b500631e05049382050013030600130510001315250213051500130101ff2330a100130501009305100013060000930600001307000093089004730000001301010193850200130603006ff05ffab385a5006376c5003306a6406ff05ff913010101"⟩,
  ⟨"rv print-u64", [0], 63, false, "130101fe1306f1019306a0002300d60093080000b377d5023355d502938707031306f6ff2300f600e31605fe638808009307d0021306f6ff2300f600130701023307c7409305060013060700930800041305100073000000634aa0041305b500631e05049382050013030600130510001315250213051500130101ff2330a100130501009305100013060000930600001307000093089004730000001301010193850200130603006ff05ffab385a5006376c5003306a6406ff05ff913010102"⟩,
  ⟨"rv print-i64", [0], 63, false, "130101fe1306f1019306a0002300d60093080000635605003305a04093081000b377d5023355d502938707031306f6ff2300f600e31605fe638808009307d0021306f6ff2300f600130701023307c7409305060013060700930800041305100073000000634aa0041305b500631e05049382050013030600130510001315250213051500130101ff2330a100130501009305100013060000930600001307000093089004730000001301010193850200130603006ff05ffab385a5006376c5003306a6406ff05ff913010102"⟩,
  ⟨"rv load-fn", [0, 9, 8], 63, false, "130101fc233011002334810023389100233c210123308103233491032338b103930485000339050013051000930500046360b90eb7551603938575649395c500938535f69395c500\
     938575639395c5009385b59603b60400639cc50a03b684006368c90a1309060003b604016392c70a03b68401631ec70803b504029305090013063000b7061000938626021307f0ff\
     930700009308e00d7300000083b5040293060500130520006394d50613860500938604001307090083c706002300f60013061600938616001307f7ffe31607fe1385050093050900\
     130650009308200e7300000093050500130520006392050203b50402b30525011306000093083010730000000f10000083b58402e780050083300100033481008334010103398101\
     033c0102833c8102833d010313010104"⟩]

/-- All of them: piece k is number k - 4 here. -/
def ops : List FloatOp := floats ++ arms ++ rvs

/-- The bytes that must come after a piece, for it jumps into them, by its name in `floats`. -/
def nexts : List (String × String) := [
  ("par-start", "5041554156415731c05050eb144531e44883ec104c892424e9"),
  ("par-done", "4883c410415f415e415d58e9"),
  ("par-wait", "4883c410"),
  ("arm par-start", "fc6bbea9f90301a9010080d2e107bfa904000014070080d2e70f1ff8JJJJJJJJ"),
  ("arm par-done", "fc6b41a9f91340f9ffc30091JJJJJJJJ"),
  ("arm par-wait", "ff430091"),
  ("rv par-start", "130101fd2338b101233c9101233081032334a10223300100233401006f00400193030000130101ff23307100JJJJJJJJ"),
  ("rv par-done", "833d0101833c8101033c010213010103AAAAAAAAKKKKKKKK"),
  ("rv par-wait", "13010101")]

/-- The pieces after which nothing is known of the memory but for the stack: it is as the world says. -/
def wilds : List String := ["box-take", "box-give", "arr-new", "arr-fill", "arr-free", "arr-grow", "hw-wait", "hw-user", "hw-start", "hw-hart", "hw-call", "os-call", "load-fn"].flatMap fun w => [w, "arm " ++ w, "rv " ++ w]
def wild (k : Nat) : Bool := match ops[k - 4]? with | some f => 4 ≤ k && wilds.contains f.name | none => false

/-- The highest bit of what piece k gives in rax, and whether it has a sign; 0 to 2 give 64 bits, 3 gives 32. -/
def pieceTop (k : Nat) : Nat × Bool :=
  if k < 4 then (if k = 3 then 31 else 63, false) else match ops[k - 4]? with | some f => (f.top, f.signed) | none => (63, false)
/-- The registers in which a piece of `pieces` is given its words. -/
def pieceRegs (k : Nat) : List Reg :=
  if k < 4 then (match k with | 0 | 2 => [0, 3] | 3 => [0] | _ => []) else match ops[k - 4]? with | some f => f.regs | none => []
/-- What it gives, where the world answers w: as many bits of w as the type of its answer has. -/
def pieceOut (k : Nat) (w : W) : W :=
  if (pieceTop k).2 then (w <<< (63 - (pieceTop k).1)).sshiftRight (63 - (pieceTop k).1) else w &&& BitVec.ofNat 64 (2 ^ ((pieceTop k).1 + 1) - 1)

/-! What the pieces for `dot` and for printing come to. That their instructions do so is proved in `Real.lean`. -/

/-- The machine that a piece is for, and what the piece does: a sum (the elements are i8, f32, f64, blocks of `q8`, of `q4`, of a GGUF file, among them those of `q2k`, of `q45k`, Q4_K and Q5_K, of `q6k` and of `q1k`, weights of one bit, of `q20`, Q2_0, by themselves), or new elements of an array (`axpby`, `vaxpby`, `copy`, `move`, `fill`), or a line for the standard output. -/
inductive Mach where
  | x86 | arm | rv
  deriving DecidableEq, Repr
inductive Job where
  | i8 | f32 | f64 | q8 | q4 | gguf | q2k | q45k | q6k | q1k | q20 | axpby | vaxpby | copy | move | fill | str | u64 | i64
  deriving DecidableEq, Repr
def jobs : List (String × Mach × Job) :=
  [("dot-i8", .x86, .i8), ("dot-f32", .x86, .f32), ("dot-f64", .x86, .f64), ("dot-q8", .x86, .q8), ("dot-q4", .x86, .q4), ("dot-gguf", .x86, .gguf), ("dot-q2k", .x86, .q2k), ("dot-q45k", .x86, .q45k), ("dot-q6k", .x86, .q6k), ("dot-q1k", .x86, .q1k), ("dot-q20", .x86, .q20), ("axpby", .x86, .axpby), ("arm axpby", .arm, .axpby), ("rv axpby", .rv, .axpby),
   ("vaxpby", .x86, .vaxpby), ("arm vaxpby", .arm, .vaxpby), ("rv vaxpby", .rv, .vaxpby), ("copy", .x86, .copy), ("arm copy", .arm, .copy), ("rv copy", .rv, .copy),
   ("move", .x86, .move), ("arm move", .arm, .move), ("rv move", .rv, .move), ("fill", .x86, .fill), ("arm fill", .arm, .fill), ("rv fill", .rv, .fill),
   ("print-str", .x86, .str), ("print-u64", .x86, .u64), ("print-i64", .x86, .i64),
   ("arm dot-i8", .arm, .i8), ("arm dot-f32", .arm, .f32), ("arm dot-f64", .arm, .f64), ("arm dot-q8", .arm, .q8), ("arm dot-q4", .arm, .q4), ("arm dot-gguf", .arm, .gguf),
   ("arm print-str", .arm, .str), ("arm print-u64", .arm, .u64), ("arm print-i64", .arm, .i64),
   ("rv dot-i8", .rv, .i8), ("rv dot-f32", .rv, .f32), ("rv dot-f64", .rv, .f64), ("rv dot-q8", .rv, .q8), ("rv dot-q4", .rv, .q4), ("rv dot-gguf", .rv, .gguf),
   ("rv print-str", .rv, .str), ("rv print-u64", .rv, .u64), ("rv print-i64", .rv, .i64)]
def jobOf (k : Nat) : Option (Mach × Job) := if k < 4 then none else (ops[k - 4]?).bind fun f => jobs.lookup f.name

/-- What it looks at, given these words: where, and how many bytes. The words are the addresses of the first elements of a and b and how many there are; for blocks the addresses of
their scales too, and the number of blocks; for a GGUF file at last the bytes of a block and its type. A string is its length, then its bytes. -/
def Job.reads (m : W → BitVec 8) : Job → List W → List (W × Nat)
  | .i8, [a, b, n] => [(a, n.toNat), (b, n.toNat)]
  | .f32, [a, b, n] => [(a, 4 * n.toNat), (b, 4 * n.toNat)]
  | .f64, [a, b, n] => [(a, 8 * n.toNat), (b, 8 * n.toNat)]
  | .q8, [a, b, sa, sb, n] => [(a, 32 * n.toNat), (b, 32 * n.toNat), (sa, 4 * n.toNat), (sb, 4 * n.toNat)]
  | .q4, [a, b, sa, sb, n] => [(a, 16 * n.toNat), (b, 32 * n.toNat), (sa, 4 * n.toNat), (sb, 4 * n.toNat)]
  | .gguf, [a, b, sb, n, _, ty] => [(a, (Vec.gsize ty.toNat).toNat * n.toNat), (b, 32 * n.toNat), (sb, 4 * n.toNat)]
  | .q2k, [a, b, sb, n] => [(a, 84 * n.toNat), (b, 256 * n.toNat), (sb, 32 * n.toNat)]
  | .q45k, [a, b, sb, n, h] => [(a, (h.toNat + 144) * n.toNat), (b, 256 * n.toNat), (sb, 32 * n.toNat)]
  | .q6k, [a, b, sb, n] => [(a, 210 * n.toNat), (b, 256 * n.toNat), (sb, 32 * n.toNat)]
  | .q20, [a, b, sb, n] => [(a, 18 * n.toNat), (b, 64 * n.toNat), (sb, 8 * n.toNat)]
  | .q1k, [a, b, sb, n] => [(a, 18 * n.toNat), (b, 128 * n.toNat), (sb, 16 * n.toNat)]
  | .axpby, [y, x, n, _, _] => [(y, 4 * n.toNat), (x, 4 * n.toNat)]
  | .vaxpby, [y, x, n, p, _] => [(y, 4 * n.toNat), (x, 4 * n.toNat), (p, 4 * n.toNat)]
  | .copy, [y, x, n] => [(y, 4 * n.toNat), (x, 4 * n.toNat)]
  | .move, [y, x, n] => [(y, 8 * n.toNat), (x, 8 * n.toNat)]
  | .fill, [y, n, _] => [(y, 8 * n.toNat)]
  | .str, [s] => [(s, 8), (s + 8, (Vec.ld m s 8).toNat)]
  | _, _ => []
/-- What else must hold of the words: the type of a GGUF file is 2, 3 or 8, and the block has its size; a string is shorter than 2^62; the elements that `axpby`, `vaxpby` and `copy` change and those that they only read
lie apart (its caller holds the first as nobody else does). -/
def Job.takes (m : W → BitVec 8) : Job → List W → Bool
  | .gguf, [_, _, _, _, size, ty] => (ty = 2 || ty = 3 || ty = 8) && size = Vec.gsize ty.toNat
  | .str, [s] => (Vec.ld m s 8).toNat < 2 ^ 62
  | .axpby, [y, x, n, _, _] => decide (4 * n.toNat ≤ (x - y).toNat) && decide (4 * n.toNat ≤ (y - x).toNat)
  | .copy, [y, x, n] => decide (4 * n.toNat ≤ (x - y).toNat) && decide (4 * n.toNat ≤ (y - x).toNat)
  | .vaxpby, [y, x, n, p, _] => (decide (4 * n.toNat ≤ (x - y).toNat) && decide (4 * n.toNat ≤ (y - x).toNat)) && (decide (4 * n.toNat ≤ (p - y).toNat) && decide (4 * n.toNat ≤ (y - p).toNat))
  | _, _ => true
/-- The sum. The two operands of some multiplications stand the other way round on some machines (`swap`), which can only change which NaN comes of two. `soft`: this processor
makes 32 bits of the scales of a GGUF file by a multiplication, not by its instruction; on x86-64 that is its own choice, on RISC-V it is always so. -/
def Job.sum (E : Vec.Env) (soft : Bool) (m : W → BitVec 8) : Mach → Job → List W → Option W
  | _, .i8, [a, b, n] => some ((Vec.dot8 m a b n.toNat).signExtend 64)
  | .rv, .f32, [a, b, n] => some (Vec.wide (Vec.dot32 E.add32 (fun x y => E.mul32 y x) (fun x y => E.mul32 y x) m a b n.toNat))
  | _, .f32, [a, b, n] => some (Vec.wide (Vec.dot32 E.add32 E.mul32 (fun x y => E.mul32 y x) m a b n.toNat))
  | _, .f64, [a, b, n] => some (Vec.dot64 E m a b n.toNat)
  | .x86, .q8, [a, b, sa, sb, n] => some (Vec.wide (Vec.dotq E (fun x y => E.mul32 y x) Vec.w8 32 m a b sa sb n.toNat))
  | _, .q8, [a, b, sa, sb, n] => some (Vec.wide (Vec.dotq E E.mul32 Vec.w8 32 m a b sa sb n.toNat))
  | .x86, .q4, [a, b, sa, sb, n] => some (Vec.wide (Vec.dotq E (fun x y => E.mul32 y x) (Vec.w4 8) 16 m a b sa sb n.toNat))
  | _, .q4, [a, b, sa, sb, n] => some (Vec.wide (Vec.dotq E E.mul32 (Vec.w4 8) 16 m a b sa sb n.toNat))
  | .x86, .gguf, [a, b, sb, n, _, ty] => some (Vec.wide (Vec.dotg E (if soft then Vec.soft E else E.htof) (fun x y => E.mul32 y x) ty.toNat m a b sb n.toNat))
  | .x86, .q2k, [a, b, sb, n] => some (Vec.wide (Vec.dotk E (if soft then Vec.soft E else E.htof) (fun x y => E.mul32 y x) m a b sb n.toNat))
  | .x86, .q45k, [a, b, sb, n, h] => some (Vec.wide (Vec.dotk5 E (if soft then Vec.soft E else E.htof) (fun x y => E.mul32 y x) h m a b sb n.toNat))
  | .x86, .q6k, [a, b, sb, n] => some (Vec.wide (Vec.dotk6 E (if soft then Vec.soft E else E.htof) (fun x y => E.mul32 y x) m a b sb n.toNat))
  | .x86, .q20, [a, b, sb, n] => some (Vec.wide (Vec.dotk20 E (if soft then Vec.soft E else E.htof) (fun x y => E.mul32 y x) m a b sb n.toNat))
  | .x86, .q1k, [a, b, sb, n] => some (Vec.wide (Vec.dotk1 E (if soft then Vec.soft E else E.htof) (fun x y => E.mul32 y x) m a b sb n.toNat))
  | .arm, .gguf, [a, b, sb, n, _, ty] => some (Vec.wide (Vec.dotg E E.htof E.mul32 ty.toNat m a b sb n.toNat))
  | .rv, .gguf, [a, b, sb, n, _, ty] => some (Vec.wide (Vec.dotg E (Vec.soft' E) E.mul32 ty.toNat m a b sb n.toNat))
  | _, _, _ => none
/-- The bytes that it changes: where, and how many. -/
def Job.writes : Job → List W → List (W × Nat)
  | .axpby, [y, _, n, _, _] => [(y, 4 * n.toNat)]
  | .vaxpby, [y, _, n, _, _] => [(y, 4 * n.toNat)]
  | .copy, [y, _, n] => [(y, 4 * n.toNat)]
  | .move, [y, _, n] => [(y, 8 * n.toNat)]
  | .fill, [y, n, _] => [(y, 8 * n.toNat)]
  | _, _ => []
/-- The memory after it. -/
def Job.makes (E : Vec.Env) (m : W → BitVec 8) : Job → List W → W → BitVec 8
  | .axpby, [y, x, n, a, b] => Vec.axpby E m y x (a.setWidth 32) (b.setWidth 32) n.toNat
  | .vaxpby, [y, x, n, p, b] => Vec.each (Vec.axf E (b.setWidth 32)) m y x p n.toNat
  | .copy, [y, x, n] => Vec.each Vec.cpf m y x x n.toNat
  | .move, [y, x, n] => Vec.moved m y x 0 n.toNat
  | .fill, [y, n, v] => Vec.filled m y v 0 n.toNat
  | _, _ => m
/-- The bytes that go to the standard output. -/
def Job.text (m : W → BitVec 8) : Job → List W → Option (List (BitVec 8))
  | .str, [s] => some ((List.range (Vec.ld m s 8).toNat).map (fun i => m (s + 8 + BitVec.ofNat 64 i)) ++ [10])
  | .u64, [x] => some (Vec.line x.toNat)
  | .i64, [x] => some (Vec.line x.toInt)
  | _, _ => none

/-- The 4 bytes at 0x7ffffc, where the loops for x86-64 keep what the processor can do. They are kept apart from the memory of a program, which
is `Mem`: that a loop writes there is not said in `step` (`Real.lean` says it). -/
def cell (x : W) : Bool := (x - 0x7ffffc).toNat < 4
def cells (k : Nat) : Bool := match jobOf k with | some (.x86, .i8) | some (.x86, .q8) | some (.x86, .q4) | some (.x86, .gguf) | some (.x86, .q2k) | some (.x86, .q45k) | some (.x86, .q6k) | some (.x86, .q1k) | some (.x86, .q20) => true | _ => false

/-- What piece k, if it is none of `wilds`, makes of the memory. -/
def Mem.made (m : Mem) (k : Nat) (as : List W) : W → BitVec 8 := match jobOf k with | some (_, j) => j.makes m.io.fp m as | none => m
/-- The memory after piece k, given these words, whose stack lies from lo up to hi. -/
def Mem.after (m : Mem) (k lo hi : Nat) (as : List W) : Mem :=
  if wild k then { m with byte := fun x => if lo ≤ x.toNat ∧ x.toNat < hi then m x else m.answer.2 x.toNat } else { m with byte := m.made k as }

/-- Piece k is run with these words; for one that prints, it is the bytes that are told. -/
def Mem.asked (m : Mem) (k : Nat) (as : List W) : Mem :=
  m.told (match (jobOf k).bind fun j => j.2.text m as with | some t => .print t | none => .piece k as)
/-- What it gives: the sum, or else an answer of which nothing is said. -/
def Mem.gives (m : Mem) (k : Nat) (as : List W) : W :=
  match (jobOf k).bind fun j => j.2.sum m.io.fp (m.answer.2 0 != 0) m j.1 as with | some w => w | none => m.answer.1

structure State where
  pc : Nat
  r : Reg → W
  fl : Option Flags
  mem : Mem

/-- Where the stack is: from lim up to top. -/
structure Stack where
  lim : Nat
  top : Nat

def guard : Nat := 1048576

/-- Does one of the n bytes from a on lie in the stack or its guard? -/
def Stack.owns (k : Stack) (a : W) (n : Nat) : Prop := ∃ i < n, k.lim ≤ (a + BitVec.ofNat 64 i).toNat + guard ∧ (a + BitVec.ofNat 64 i).toNat < k.top

open Classical in
/-- Piece i may be run with these words: what it looks at does not lie in the stack, nor at `cell`, and the stack does not lie there. -/
noncomputable def Stack.calm (k : Stack) (i : Nat) (m : W → BitVec 8) (as : List W) : Bool :=
  match jobOf i with
  | none => true
  | some (_, j) => j.takes m as && decide (cells i = true → 0x800000 ≤ k.lim) && decide (∀ p ∈ j.reads m as, ¬ k.owns p.1 p.2 ∧ (cells i = true → ∀ n < p.2, cell (p.1 + BitVec.ofNat 64 n) = false))

def Stack.faults (k : Stack) (a : W) : Bool := decide (a.toNat < k.lim) && decide (k.lim ≤ a.toNat + guard)
/-- Does one of n bytes from a on? -/
def Stack.faultsIn (k : Stack) (a : W) (n : Nat) : Bool := (List.range n).any fun i => k.faults (a + BitVec.ofNat 64 i)

/-- The numbers of the calls of the system on ARM and RISC-V, as those of x86-64; 600: one of which nothing is said. -/
def nrOf (w : W) : W :=
  if w = 63 then 0 else if w = 64 then 1 else if w = 57 then 3 else if w = 94 then 231 else if w = 61 then 217 else if w = 56 then 257
  else if w = 35 then 263 else if w = 80 then 5 else if w = 222 then 9 else if w = 216 then 25 else if w = 233 then 28 else 600

/-- The registers of a call of the system there (l), told as those of x86-64: the number in 11 (x8), the words in x0 to x5. -/
def sysReg (x : Reg) : Reg := if x = 7 then 0 else if x = 6 then 3 else if x = 2 then 6 else if x = 10 then 7 else if x = 8 then 8 else 9
def view (l : Bool) (r : Reg → W) : Reg → W := fun x => if l then (if x = 0 then nrOf (r 11) else r (sysReg x)) else r x

inductive Out where
  | next (s : State)
  | trap
  | fault
  /-- something this file does not say: no instruction, flags nobody knows, a division that the processor refuses -/
  | bad

def put (r : Reg → W) (d : Reg) (v : W) : Reg → W := fun x => if x = d then v else r x

def Addr.at (a : Addr) (r : Reg → W) : W :=
  (match a.index with | some (i, k) => r a.base + r i * BitVec.ofNat 64 k | none => r a.base) + a.disp

def Alu.run (o : Alu) (a b : W) : W :=
  match o with | .add => a + b | .sub | .cmp => a - b | .and | .test => a &&& b | .or => a ||| b | .xor => a ^^^ b
def Alu.flags (o : Alu) (a b : W) : Flags :=
  match o with | .add => .add a b | .sub | .cmp => .sub a b | _ => .logic (o.run a b)
def Alu.keeps : Alu → Bool | .cmp | .test => true | _ => false

def Sh.run (o : Sh) (a : W) (n : Nat) : W :=
  match o with | .shl => a <<< (n % 64) | .shr => a >>> (n % 64) | .sar => a.sshiftRight (n % 64)

/-- The high half of the product. -/
def mulhu (a b : W) : W := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)
def mulhs (a b : W) : W := BitVec.ofInt 64 (a.toInt * b.toInt / 2 ^ 64)

/-- w bytes made 64 bits wide. -/
def widen (w : Nat) (sx : Bool) (v : W) : W :=
  if sx then (v <<< (64 - 8 * w)).sshiftRight (64 - 8 * w) else v &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1)

/-- The number and the four words of a call of the system, from the registers. A mmap is to be read and written (3), at that place, and of no file
(0x4032, -1, 0) or, private to the program, of a file (0x4012): then its number is 521 and the last words are the file and where in it. For 25: as many
bytes as before, to the place in r8 (3). -/
def words (r : Reg → W) : Option (W × W × W × W × W) :=
  if r 0 = 9 then
    if r 2 = 3 ∧ r 10 = 0x4032 ∧ r 8 = -1 ∧ r 9 = 0 then some (9, r 7, r 6, r 2, r 10)
    else if r 2 = 3 ∧ r 10 = 0x4012 then some (521, r 7, r 6, r 8, r 9) else none
  else if r 0 = 25 then if r 2 = r 6 ∧ r 10 = 3 then some (25, r 7, r 6, r 2, r 8) else none
  else if r 0 = 521 then none
  else some (r 0, r 7, r 6, r 2, r 10)

def Bin.run (o : Bin) (a b : W) : W :=
  match o with
  | .add => a + b | .sub => a - b | .mul => a * b | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b
  | .mulhu => Code.mulhu a b | .mulhs => Code.mulhs a b
  | .udiv => a / b | .umod => a % b | .sdiv => a.sdiv b | .smod => a.srem b
  | .udivm => if b = 0 then -1 else a / b | .sdivm => if b = 0 then -1 else a.sdiv b
  | .shl => Sh.run .shl a b.toNat | .shr => Sh.run .shr a b.toNat | .sar => Sh.run .sar a b.toNat
  | .ins8 => (a &&& ~~~255#64) ||| b

/-- The registers that a piece of `pieces` leaves as they were. -/
def held (x : Reg) : Bool := x.val = 4 || x.val = 5 || 13 ≤ x.val && x.val ≤ 21

/-- Those that piece i leaves: the operations of x86-64 on numbers with a point and the instructions for AES and long numbers (4 to 76), and that from 64 bits to 32 (3), leave r8 to r11 too, for no instruction of theirs names them. -/
def keeps (i : Nat) (x : Reg) : Bool := held x || (3 ≤ i && i < 77 && 8 ≤ x.val && x.val ≤ 11)

/-- 76 is the last of these. -/
theorem keeps_last : (floats[72]?).map (·.name) = some "ne-f32-lit" := rfl

noncomputable def step (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) : Out :=
  match code s.pc with
  | none => .bad
  | some (i, nx) =>
    match i with
    | .nop => .next { s with pc := nx }
    | .mov d a => .next { s with pc := nx, r := put s.r d (s.r a) }
    | .xchg d a => .next { s with pc := nx, r := put (put s.r d (s.r a)) a (s.r d) }
    | .imm d v => .next { s with pc := nx, r := put s.r d v }
    | .lea d a => .next { s with pc := nx, r := put s.r d (a.at s.r) }
    | .load w sx d a =>
      if k.faults (a.at s.r) then .fault else .next { s with pc := nx, r := put s.r d (widen w sx (ld s.mem (a.at s.r) w)) }
    | .store w a x =>
      if k.faults (a.at s.r) then .fault else .next { s with pc := nx, mem := st s.mem (a.at s.r) w (s.r x) }
    | .alu o d a =>
      .next { s with pc := nx, r := if o.keeps then s.r else put s.r d (o.run (s.r d) (s.r a)), fl := some (o.flags (s.r d) (s.r a)) }
    | .alui o d v =>
      .next { s with pc := nx, r := if o.keeps then s.r else put s.r d (o.run (s.r d) v), fl := some (o.flags (s.r d) v) }
    | .zero d => .next { s with pc := nx, r := put s.r d 0, fl := some (.logic 0) }
    | .imul d a => .next { s with pc := nx, r := put s.r d (s.r d * s.r a), fl := none }
    | .mulu a => .next { s with pc := nx, r := put (put s.r 0 (s.r 0 * s.r a)) 2 (mulhu (s.r 0) (s.r a)), fl := none }
    | .muls a => .next { s with pc := nx, r := put (put s.r 0 (s.r 0 * s.r a)) 2 (mulhs (s.r 0) (s.r a)), fl := none }
    -- a division is of rdx:rax; here only of numbers of 64 bits
    | .divu a =>
      if s.r a = 0 ∨ s.r 2 ≠ 0 then .bad
      else .next { s with pc := nx, r := put (put s.r 0 (s.r 0 / s.r a)) 2 (s.r 0 % s.r a), fl := none }
    | .divs a =>
      if s.r a = 0 ∨ s.r 2 ≠ (s.r 0).sshiftRight 63 ∨ (s.r a = -1 ∧ s.r 0 = BitVec.intMin 64) then .bad
      else .next { s with pc := nx, r := put (put s.r 0 ((s.r 0).sdiv (s.r a))) 2 ((s.r 0).srem (s.r a)), fl := none }
    | .cqo => .next { s with pc := nx, r := put s.r 2 ((s.r 0).sshiftRight 63) }
    | .shi o d n => .next { s with pc := nx, r := put s.r d (o.run (s.r d) n), fl := none }
    | .shc o d => .next { s with pc := nx, r := put s.r d (o.run (s.r d) (s.r 1).toNat), fl := none }
    | .set c d =>
      match s.fl with
      | none => .bad
      | some f => .next { s with pc := nx, r := put s.r d ((s.r d &&& ~~~255#64) ||| (if c.holds f then 1 else 0)) }
    | .carry d =>
      match s.fl with
      | none => .bad
      | some f => .next { s with pc := nx, r := put s.r d (s.r d + (if Cc.b.holds f then 1 else 0)), fl := none }
    | .zx8 d a => .next { s with pc := nx, r := put s.r d (s.r a &&& 255#64) }
    | .zx32 d a => .next { s with pc := nx, r := put s.r d (s.r a &&& 0xffffffff#64) }
    | .push x =>
      if k.faults (s.r 4 - 8) then .fault else .next { s with pc := nx, r := put s.r 4 (s.r 4 - 8), mem := st s.mem (s.r 4 - 8) 8 (s.r x) }
    | .pop d =>
      if k.faults (s.r 4) then .fault else .next { s with pc := nx, r := put (put s.r 4 (s.r 4 + 8)) d (ld s.mem (s.r 4) 8) }
    | .jcc c t =>
      match s.fl with
      | none => .bad
      | some f => .next { s with pc := if c.holds f then t else nx }
    | .jmp t => .next { s with pc := t }
    | .call t =>
      if k.faults (s.r 4 - 8) then .fault
      else .next { s with pc := t, r := put s.r 4 (s.r 4 - 8), mem := st s.mem (s.r 4 - 8) 8 (BitVec.ofNat 64 nx) }
    | .callr x =>
      if k.faults (s.r 4 - 8) then .fault
      else .next { s with pc := (s.r x).toNat, r := put s.r 4 (s.r 4 - 8), mem := st s.mem (s.r 4 - 8) 8 (BitVec.ofNat 64 nx) }
    | .ret => if k.faults (s.r 4) then .fault else .next { s with pc := (ld s.mem (s.r 4) 8).toNat, r := put s.r 4 (s.r 4 + 8) }
    | .trap => .trap
    | .land => .trap
    -- rcx is then the place after it, r11 the flags, of which nothing is said here (it is told as an answer of the system)
    -- the tool knows neither register after it, so nothing rests on what is said of them here
    | .count => .next { s with pc := nx, r := put (put s.r 1 0) 2 0, fl := none }
    -- here too the tool does not know the register after it, so nothing rests on the 0
    | .lose d => .next { s with pc := nx, r := put s.r d 0 }
    | .args d => .next { s with pc := nx, r := put s.r d s.mem.io.args }
    | .fsload d o =>
      let a := s.mem.io.thread + o
      if k.faults a then .fault else .next { s with pc := nx, r := put s.r d (ld s.mem a 8) }
    | .slot n c =>
      if n ≠ 0 ∧ k.faults (s.r 4 - BitVec.ofNat 64 n) = true ∨ k.faults c = true then .fault
      else
        let mem := if n = 0 then s.mem else st s.mem (s.r 4 - BitVec.ofNat 64 n) 8 (s.r 22)
        .next { s with pc := if ld mem c 8 = 0 then nx else (ld mem c 8).toNat, r := put s.r 1 (ld mem c 8), mem, fl := none }
    | .absload d a => if k.faults a then .fault else .next { s with pc := nx, r := put s.r d (widen 8 false (ld s.mem a 8)) }
    | .test32 d => .next { s with pc := nx, fl := some { Flags.logic (s.r d &&& 0xffffffff#64) with sf := (s.r d).getLsbD 31 } }
    | .bin o d a b => .next { s with pc := nx, r := put s.r d (o.run (s.r a) (s.r b)) }
    | .bini o d a v => .next { s with pc := nx, r := put s.r d (o.run (s.r a) v) }
    | .flag f a b => .next { s with pc := nx, fl := some (f.flags (s.r a) (s.r b)) }
    | .flagi f a v => .next { s with pc := nx, fl := some (f.flags (s.r a) v) }
    | .ext n sx d a => .next { s with pc := nx, r := put s.r d (widen (n / 8) sx (s.r a)) }
    | .cset c d =>
      match s.fl with
      | none => .bad
      | some f => .next { s with pc := nx, r := put s.r d (if c.holds f then 1 else 0) }
    | .jca c t =>
      match s.fl with
      | none => .bad
      | some f => .next { s with pc := if c.holds f then t else nx }
    | .jz z a t => .next { s with pc := if (s.r a == 0) == z then t else nx }
    | .go t => .next { s with pc := t }
    | .gor a => .next { s with pc := (s.r a).toNat }
    | .back => .next { s with pc := (s.r 22).toNat }
    | .brk => .trap
    | .svc =>
      match words (view true s.r) with
      | none => .bad
      | some (nr, a, b, c, d) =>
        match s.mem.sys nr a b c d with
        | none => .bad
        | some (w, m) => .next { s with pc := nx, r := put s.r 0 w, mem := m }
    -- the answer is in rax; rsp, rbp, r13 to r15 and, for some, r8 to r11 (`keeps`) are as they were; it takes up to 256 bytes of the stack
    | .piece i =>
      if (s.r 4).toNat < k.lim + 256 then .fault else
      if k.top < (s.r 4).toNat ∨ k.calm i s.mem ((pieceRegs i).map s.r) = false then .bad else
      let m := s.mem.asked i ((pieceRegs i).map s.r)
      .next { pc := nx, fl := none
              r := fun x => if x = 0 then pieceOut i (m.gives i ((pieceRegs i).map s.r)) else if keeps i x then s.r x else m.io.left m.io.did (BitVec.ofNat 64 x.val)
              mem := { m with byte := fun x => if k.lim ≤ x.toNat ∧ x.toNat < (s.r 4).toNat then (m.io.left m.io.did x).setWidth 8 else m.after i k.lim k.top ((pieceRegs i).map s.r) x } }
    | .movs =>
      if k.faultsIn (s.r 7) (s.r 1).toNat || k.faultsIn (s.r 6) (s.r 1).toNat then .fault else
      .next { s with pc := nx, r := put (put (put s.r 7 (s.r 7 + s.r 1)) 6 (s.r 6 + s.r 1)) 1 0, mem := s.mem.move (s.r 1).toNat (s.r 7) (s.r 6) }
    | .sys =>
      match words s.r with
      | none => .bad
      | some (nr, a, b, c, d) =>
        match s.mem.sys nr a b c d with
        | none => .bad
        | some (w, m) => .next { s with pc := nx, r := put (put (put s.r 1 (BitVec.ofNat 64 nx)) 11 (m.io.left m.io.did 11)) 0 w, mem := m }

/-! ### The bytes -/

def ccOf : Nat → Option Cc
  | 0 => some .o | 1 => some .no | 2 => some .b | 3 => some .ae | 4 => some .e | 5 => some .ne | 6 => some .be | 7 => some .a
  | 8 => some .s | 9 => some .ns | 12 => some .l | 13 => some .ge | 14 => some .le | 15 => some .g | _ => none

def aluOf : Nat → Option Alu
  | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor | 7 => some .cmp | _ => none

/-- Stands for a byte that differs from place to place. -/
def any : Nat := 256
def hex (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | '_' :: '_' :: r => any :: go r
    | a :: b :: r => (d a * 16 + d b) :: go r
    | _ => []
  go s.toList
where d (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

/-- Pieces that kic writes as they are, known by their bytes: what they do is not looked at. It is taken for granted that each of them gives
an answer in rax and changes no memory of the program but the 256 bytes under its stack: 0 `os-spawn` (fork, dup3, execve, wait4), 1 `os-clock` (clock_gettime), 2 `os-exec`
(execveat), 3 the bits of an f64 to those of the f32 next to it (cvtsd2ss);
from 4 on `ops`. -/
def pieces : List (List Nat) :=
  [hex "488b0b488d53084801d14531c94839ca7314440fb61248ffc24d89d04d09c874114d89d1ebe748c7c0ffffffffe9dd0000004989c14989dab8390000000f054885\
    c00f858c0000004c89ca48c1ea2075224c89cfbe0100000031d2b8240100000f054c89cfbe0200000031d2b8240100000f054881ec001000004889e7498d720849\
    8b124801f24839d67317803e0074124889374883c7088a0e48ffc684c975f7ebe448c70700000000488b042500008000488b08488d54c810488b3c244889e6b83b\
    0000000f05bf7f000000b8e70000000f054889c74883ec10c70424ff0000004889e631d24531d2b83d0000000f058b04244883c41089c183e17f74088d81800000\
    00eb08c1e80825ff000000", hex "4883ec104889e3b801000000b9e4000000565741524889f24989fa4889de4889c789c80f05415a5f5e488b0424488b5c24084883c410be00ca000048baffff0000\
    ffffffff4821d6ba00009a3b4809d64889c2480fafd64801da4889d0",
   hex "488b142500008000488b0a4c8d54ca10498d72f8488d14c24889df41b800100000b8420100000f05", hex "66480f6ec0f20f5ac0660f7ec0"] ++ ops.map fun f => hex f.code

/-- The pieces that begin with the byte c, with what must come after them and their numbers; the longer ones first, for some begin as others do. -/
def piecesOf : Array (List (List Nat × List Nat × Nat)) :=
  let all := (pieces.take (4 + floats.length)).zipIdx.map fun (bs, k) => (bs, if k < 4 then [] else (((ops[k - 4]?).bind fun f => nexts.lookup f.name).map hex).getD [], k)
  (Array.range 256).map fun c => (all.filter fun (bs, _) => bs.head? == some c).mergeSort fun a b => a.1.length ≥ b.1.length

/-- What `(guard n m e)` has around e (examples/guard.s), with `_` where a digit differs from place to place (the line a stop tells, a distance).
`guardStep` counts a call or a round of a loop, `guardLeave` ends the guard, `guardPar` stands before `par-start` (in a guard no thread is taken). What is said of them is that they lose rcx, rdx and the flags
(`count`): that they change nothing else and nothing in the memory of the program, and that the program is stopped only where the
steps, or the stack of the guard, are used up, is taken for granted, and so is what comes after a stop (`guardLand`, a stop here): that `guardEnter` keeps all that is
needed for going on at the error of the guard as if e had not been there. -/
def guardStep : String := "64488b0c250800000048ff09790748837908007506483b6138730cbf______00b8e7000000cc90"
def guardLeave : String := "64488b0c2508000000488b11488b0c244801116448890c2508000000"
def guardPar : String := "64488b0c2508000000488b5108480b91a80300000f8524030000"
def guardLand : String := "bf0000010064488b0c2508000000488b11b8030000004885d27814b804000000483b61387209c1ef1083e7018d4701488b6118488b69104c8b69204c8b71284c8b793031f648\
     8971084885d2480f48d6488b0c244801116448890c25080000004883c410"
def guardEnter : String := "64488b0c250800000048ba00000000002000004839d0480f47c24c01f84805ff0f0000482500f0ffff488d9100f0ffff4839d0480f47c24c39f8730cbf______00b83c000000cc90\
     48beffffffffffffff3f4531c048837908007407488b314c8b4138488b14244839f2480f47d64829d648893148891048896810488960184c8968204c8970284c8978304c89fa4829\
     c248c7c60000c0ff4839f2480f4fd64801e24c39c2490f42d04889503848890c24488d15________48895008644889042508000000"

/-- After a guard whose value holds memory of the heap: what was taken in it stays taken. One of the pieces that are told by `count`. -/
def guardOut : String := "64488b0c2508000000488b9180000000488b0c2448899180000000"

/-- The words of 4 bytes of a piece for AArch64 or RISC-V, each as a mask and what it leaves: eight equal letters stand for a word of which a part
differs from place to place, `ls` says what they are. -/
def wordsOf (ls : List (Char × Nat × Nat)) (s : String) : List (Nat × Nat) := go s.toList
where go : List Char → List (Nat × Nat)
    | a :: b :: c :: d :: e :: f :: g :: h :: r =>
      ((ls.lookup a).getD (2 ^ 32 - 1, match hex (String.ofList [g, h, e, f, c, d, a, b]) with | [x, y, z, w] => ((x * 256 + y) * 256 + z) * 256 + w | _ => 0)) :: go r
    | _ => []
/-- Do the words from q on look so? -/
def fits (get : Nat → Option Nat) (q : Nat) (ws : List (Nat × Nat)) : Bool :=
  let rec go : Nat → List (Nat × Nat) → Bool
    | _, [] => true
    | q, (m, v) :: r => (match get q with | some u => u &&& m == v | none => false) && go (q + 4) r
  go q ws
/-- The pieces of `ops` from the number lo up to hi, by the first of their bytes, the longer ones first: their words, those that must come after them, and their numbers. -/
def wordPieces (ls : List (Char × Nat × Nat)) (lo hi : Nat) : Array (List (List (Nat × Nat) × List (Nat × Nat) × Nat)) :=
  let all := ops.zipIdx.filterMap fun (f, k) => if k < lo || hi ≤ k then none else some (wordsOf ls f.code, ((nexts.lookup f.name).map (wordsOf ls)).getD [], k + 4)
  (Array.range 256).map fun c => (all.filter fun (ws, _) => match ws with | (_, v) :: _ => v % 256 == c | [] => false).mergeSort fun a b => a.1.length ≥ b.1.length

/-- Do the bytes from i on look so? The digits of the bytes, two for each. -/
def looks (b : ByteArray) (i : Nat) (h : List Char) : Bool :=
  let rec go : Nat → List Char → Bool
    | _, [] => true
    | j, '_' :: '_' :: r => go (j + 1) r
    | j, x :: y :: r => (match b[j]? with | some v => v.toNat == hex.d x * 16 + hex.d y && go (j + 1) r | none => false)
    | _, _ => false
  go i h

def shOf : Nat → Option Sh | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

/-- A jump by a table, as kic writes it for a `match` over numbers:
`lea rcx, [t]; cmp rax, n; mov edx, n; cmovb rdx, rax; movsxd rdx, [rcx + rdx * 4]; add rdx, rcx; jmp rdx`, and the table t right after it: n + 1 words of 4 bytes, each how
far its place is from t, the last for every rax from n on. The bytes at p, if they are that: n and t. -/
def tableAt (b : ByteArray) (base p : Nat) : Option (Nat × Nat) := do
  if p < base then none
  let i := p - base
  if !(looks b i "488d0d190000004881f8".toList && looks b (i + 14) "ba".toList && looks b (i + 19) "480f42d0486314914801caffe2".toList) then none
  let imm (i n : Nat) : Option Nat := (List.range n).foldrM (fun j v => do return v * 256 + ((← b[i + j]?).toNat)) 0
  let n ← imm (i + 10) 4
  if n = 0 || n ≥ 2 ^ 21 || (← imm (i + 15) 4) ≠ n then none
  return (n, p + 32)

/-- The words of that table, those that are not as the last one is, with their numbers: in the order of the places they lead to, as the arms of the `match` stand. -/
def tableOf (b : ByteArray) (base n t : Nat) : Option (List (Nat × Nat) × Nat) := do
  let word (k : Nat) : Option Nat := [3, 2, 1, 0].foldlM (fun v j => do return v * 256 + (← b[t - base + 4 * k + j]?).toNat) 0
  let d ← word n
  let ws ← (List.range n).mapM fun k => do return (k, ← word k)
  return ((ws.filter (·.2 ≠ d)).mergeSort (·.2 ≤ ·.2), d)

/-- What a jump by a table does, as instructions one after another, at places p + 2^48 s that no program has: for each number k of the table that has a place of its own
`cmp rax, k`, a jump on to the next if it is not that, and else what the instructions of the processor leave: rcx = t, rdx = the word, `add rdx, rcx`, and the jump there. After
them the same with the last word, for every other rax. After it comes what follows the table. The registers and the flags are left as the processor leaves them. -/
def tableStep (b : ByteArray) (base p s n t : Nat) : Option (Ins × Nat) := do
  let at' (s : Nat) : Nat := p + 2 ^ 48 * s
  let (ws, d) ← tableOf b base n t
  let k := s / 6
  if k > ws.length then none
  let v := (ws[k]?).getD (n, d)
  let off : W := (BitVec.ofNat 32 v.2).signExtend 64
  let go := Int.ofNat t + off.toInt
  if go < 0 then none
  match s % 6 with
  | 0 => return (if k = ws.length then .nop else .alui .cmp 0 (BitVec.ofNat 64 v.1), at' (s + 1))
  | 1 => return (if k = ws.length then .nop else .jcc .ne (at' (s + 5)), at' (s + 1))
  | 2 => return (.imm 1 (BitVec.ofNat 64 t), at' (s + 1))
  | 3 => return (.imm 2 off, at' (s + 1))
  | 4 => return (.alu .add 2 1, at' (s + 1))
  | _ => return (.jmp go.toNat, if k = ws.length then t + 4 * (n + 1) else at' (s + 1))

/-- The comparisons < <= > >= of numbers with a point that a jump follows at once: the code of the piece without its last 6 bytes, `seta cl` or `setae cl; movzx eax, cl`, and then
`jbe` or `jb`, or `ja` or `jae`. Each with the byte of that jump, the number of the piece, and whether it is taken where the comparison does not hold: where one of the two is no number, ucomisd
says below, so it does not hold. -/
def fjumps : List (List Nat × Nat × Bool) :=
  (pieces.zipIdx.drop 4).flatMap fun (bs, k) =>
    let name := ((ops[k - 4]?).map (·.name)).getD ""
    if !(["lt-f", "le-f", "gt-f", "ge-f"].any fun w => name.startsWith w) then [] else
    let n := bs.length - 6
    let c := (bs[n + 1]?).getD 0 - 0x10
    [(bs.take n ++ [0x0f, Nat.xor c 1], k, true), (bs.take n ++ [0x0f, c], k, false)]

/-- The one that stands at p: its piece, which way, where it goes and where the code goes on. -/
def fjumpAt (b : ByteArray) (base p : Nat) : Option (Nat × Bool × Nat × Nat) := do
  if p < base || b[p - base]? != some 0x66 then none
  let i := p - base
  let (bs, k, no) ← fjumps.find? fun (bs, _, _) => bs.zipIdx.all fun (x, j) => (b[i + j]?).map UInt8.toNat == some x
  let n ← (List.range 4).foldrM (fun j v => do return v * 256 + ((← b[i + bs.length + j]?).toNat)) 0
  let nx := p + bs.length + 4
  let t := Int.ofNat nx + (BitVec.ofNat 32 n).toInt
  if t < 0 then none else return (k, no, t.toNat, nx)

/-- What it does, one thing after another, at places p + 2^48 s as for a table: the piece, whose answer is in rax; on, if the jump is not taken; else rax is lost (the processor has left an operand there), and the
jump; where it is not taken rax is lost too. -/
def fjumpStep (p s k : Nat) (no : Bool) (t nx : Nat) : Option (Ins × Nat) :=
  let at' (s : Nat) : Nat := p + 2 ^ 48 * s
  match s with
  | 0 => some (.piece k, at' 1)
  | 1 => some (.jz (!no) 0 (at' 4), at' 2)
  | 2 => some (.lose 0, at' 3)
  | 3 => some (.jmp t, at' 4)
  | 4 => some (.lose 0, nx)
  | _ => none

/-- The instruction that begins at p (the file is loaded at base, its bytes are b), and where the next one begins. -/
def decode (b : ByteArray) (base : Nat) (p : Nat) : Option (Ins × Nat) := do
  let s := p / 2 ^ 48
  if let some (n, t) := tableAt b base (p % 2 ^ 48) then return ← tableStep b base (p % 2 ^ 48) s n t
  -- cmp r, [a], an index and the length of its array: a load into register 32, which no processor has, and a comparison with it
  let q : Nat := p % 2 ^ 48
  if base ≤ q && b[q - base + 1]? == some 0x3b then
    if let some (r, a) := (do
        let x := (← b[q - base]?).toNat
        let m := (← b[q - base + 2]?).toNat
        if (x = 0x48 || x = 0x49 || x = 0x4c || x = 0x4d) && m < 0x40 && m % 8 ≠ 4 && m % 8 ≠ 5 then some ((Fin.ofNat 33 (m / 8 + (if 0x4c ≤ x then 8 else 0)) : Reg), (Fin.ofNat 33 (m % 8 + (if x % 2 = 1 then 8 else 0)) : Reg)) else none) then
      return ← match s with
        | 0 => some (.load 8 false 32 { base := a, index := none, disp := 0 }, q + 2 ^ 48)
        | 1 => some (.alu .cmp r 32, q + 3)
        | _ => none
  if let some (k, no, t, nx) := fjumpAt b base (p % 2 ^ 48) then return ← fjumpStep (p % 2 ^ 48) s k no t nx
  if s > 0 then none
  if p < base then none
  let at' (i : Nat) : Option Nat := (b[i]?).map UInt8.toNat
  let imm (i n : Nat) : Option Nat := (List.range n).foldrM (fun j v => do return v * 256 + (← at' (i + j))) 0
  let simm (i n : Nat) : Option W := do return (BitVec.ofNat (8 * n) (← imm i n)).signExtend 64
  let reg (n : Nat) : Reg := Fin.ofNat 33 n
  -- mov rcx, [c]; test rcx, rcx; jz 1f; jmp rcx; 1:
  if at' (p - base) == some 0x48 then
    if looks b (p - base) "488b0c25".toList && looks b (p - base + 8) "4885c97402ffe1".toList then return (.slot 0 (← simm (p - base + 4) 4), p + 15)
  if at' (p - base) == some 0x64 then
    if looks b (p - base) guardStep.toList then return (.count, p + guardStep.length / 2)
    if looks b (p - base) guardPar.toList then return (.count, p + guardPar.length / 2)
    if looks b (p - base) guardLeave.toList then return (.count, p + guardLeave.length / 2)
    if looks b (p - base) guardOut.toList then return (.count, p + guardOut.length / 2)
    if looks b (p - base) guardEnter.toList then return (.piece (floats.findIdx (·.name == "guard-enter") + 4), p + guardEnter.length / 2)
  if at' (p - base) == some 0xbf && looks b (p - base) guardLand.toList then return (.land, p + guardLand.length / 2)
  for (bs, more, k) in piecesOf.getD (← at' (p - base)) [] do
    if (bs ++ more).zipIdx.all fun (x, i) => at' (p - base + i) == some x || x == any then return (.piece k, p + bs.length)
  let mut i := p - base
  let mut c ← at' i
  let mut opsize := false
  if c = 0x66 then opsize := true; i := i + 1; c ← at' i
  let mut rex := 0
  if 0x40 ≤ c && c ≤ 0x4f then rex := c; i := i + 1; c ← at' i
  let wide := rex / 8 % 2 = 1
  let rr := rex / 4 % 2 * 8
  let rx := rex / 2 % 2 * 8
  let rb := rex % 2 * 8
  -- the byte after the opcode at j: the register field, then a register or an address, and where it ends
  let modrm (j : Nat) : Option (Nat × (Reg ⊕ Addr) × Nat) := do
    let m ← at' j
    let g := m / 8 % 8
    if m / 64 = 3 then return (g, .inl (reg (m % 8 + rb)), j + 1)
    let mut j := j + 1
    let mut a : Addr := { base := reg (m % 8 + rb), index := none, disp := 0 }
    if m % 8 = 4 then
      let s ← at' j
      j := j + 1
      if s % 8 = 5 && m / 64 = 0 then none
      a := { base := reg (s % 8 + rb), index := if s / 8 % 8 + rx = 4 then none else some (reg (s / 8 % 8 + rx), 2 ^ (s / 64)), disp := 0 }
    else if m % 8 = 5 && m / 64 = 0 then none
    if m / 64 = 1 then return (g, .inr { a with disp := ← simm j 1 }, j + 1)
    if m / 64 = 2 then return (g, .inr { a with disp := ← simm j 4 }, j + 4)
    return (g, .inr a, j)
  let done (x : Ins) (j : Nat) : Option (Ins × Nat) := some (x, base + j)
  let jump (j n : Nat) : Option Nat := do
    let t := (Int.ofNat (base + j + n)) + (← simm j n).toInt
    if t < 0 then none else return t.toNat
  -- mov r, fs:[o]
  if c = 0x64 then
    let r ← at' (i + 1)
    let m ← at' (i + 3)
    if (r = 0x48 || r = 0x4c) && (← at' (i + 2)) = 0x8b && m / 64 = 0 && m % 8 = 4 && (← at' (i + 4)) = 0x25 then
      return ← done (.fsload (reg (m / 8 % 8 + (if r = 0x4c then 8 else 0))) (← simm (i + 5) 4)) (i + 9)
    none
  if c = 0xf3 && rex = 0 && (← at' (i + 1)) = 0xa4 then return ← done .movs (i + 2)
  if opsize then
    -- mov word [a], r
    if c = 0x89 then
      let (g, .inr a, j) ← modrm (i + 1) | none
      return ← done (.store 2 a (reg (g + rr))) j
    none
  if c = 0x0f then
    let d ← at' (i + 1)
    if d = 0x05 then return ← done .sys (i + 2)
    if d = 0x1f then
      let (_, _, j) ← modrm (i + 2)
      return ← done .nop j
    if 0x80 ≤ d && d ≤ 0x8f then return ← done (.jcc (← ccOf (d - 0x80)) (← jump (i + 2) 4)) (i + 6)
    if 0x90 ≤ d && d ≤ 0x9f then
      let (_, .inl r, j) ← modrm (i + 2) | none
      -- without a prefix 4 to 7 are ah to bh
      if rex = 0 && r.val ≥ 4 then none
      return ← done (.set (← ccOf (d - 0x90)) r) j
    if d = 0xaf && wide then
      let (g, .inl r, j) ← modrm (i + 2) | none
      return ← done (.imul (reg (g + rr)) r) j
    if d = 0xb6 || d = 0xb7 || ((d = 0xbe || d = 0xbf) && wide) then
      let (g, x, j) ← modrm (i + 2)
      match x with
      | .inl r => if d = 0xb6 && !(rex = 0 && r.val ≥ 4) then return ← done (.zx8 (reg (g + rr)) r) j else none
      | .inr a => return ← done (.load (if d % 2 = 0 then 1 else 2) (d ≥ 0xbe) (reg (g + rr)) a) j
    none
  if 0x50 ≤ c && c ≤ 0x57 then return ← done (.push (reg (c - 0x50 + rb))) (i + 1)
  if 0x58 ≤ c && c ≤ 0x5f then return ← done (.pop (reg (c - 0x58 + rb))) (i + 1)
  if 0x70 ≤ c && c ≤ 0x7f then return ← done (.jcc (← ccOf (c - 0x70)) (← jump (i + 1) 1)) (i + 2)
  if 0xb8 ≤ c && c ≤ 0xbf then
    if wide then return ← done (.imm (reg (c - 0xb8 + rb)) (BitVec.ofNat 64 (← imm (i + 1) 8))) (i + 9)
    return ← done (.imm (reg (c - 0xb8 + rb)) (BitVec.ofNat 64 (← imm (i + 1) 4))) (i + 5)
  if c = 0x90 && rex = 0 then return ← done .nop (i + 1)
  if c = 0xc3 then return ← done .ret (i + 1)
  if c = 0xcc then return ← done .trap (i + 1)
  if c = 0xe8 then return ← done (.call (← jump (i + 1) 4)) (i + 5)
  if c = 0xe9 then return ← done (.jmp (← jump (i + 1) 4)) (i + 5)
  if c = 0xeb then return ← done (.jmp (← jump (i + 1) 1)) (i + 2)
  if c = 0x99 && wide then return ← done .cqo (i + 1)
  -- xor of a register of 32 bits with itself; stores of 1 and 4 bytes; load of 4 bytes
  if !wide then
    let (g, x, j) ← modrm (i + 1)
    let r := reg (g + rr)
    match c, x with
    | 0x31, .inl d => if d = r then return ← done (.zero d) j else none
    | 0x89, .inr a => return ← done (.store 4 a r) j
    | 0x89, .inl d => return ← done (.zx32 d r) j
    | 0x85, .inl d => if d = r then return ← done (.test32 d) j else none
    | 0xff, .inl d => if g = 2 then return ← done (.callr d) j else none
    | 0x8b, .inr a => return ← done (.load 4 false r a) j
    | 0x88, .inr a => if rex = 0 && g ≥ 4 then none else return ← done (.store 1 a r) j
    | _, _ => none
  -- with rax and a number
  if c % 8 = 5 && c < 0x40 then return ← done (.alui (← aluOf (c / 8)) 0 (← simm (i + 1) 4)) (i + 5)
  -- lea r, [rip + disp]: an address in the file
  if c = 0x8d then
    let m ← at' (i + 1)
    if m / 64 = 0 && m % 8 = 5 then return ← done (.imm (reg (m / 8 % 8 + rr)) (BitVec.ofNat 64 (base + i + 6) + (← simm (i + 2) 4))) (i + 6)
  -- mov r, [address]
  if c = 0x8b then
    let m ← at' (i + 1)
    if m / 64 = 0 && m % 8 = 4 && (← at' (i + 2)) = 0x25 then return ← done (.absload (reg (m / 8 % 8 + rr)) (← simm (i + 3) 4)) (i + 7)
  let (g, x, j) ← modrm (i + 1)
  let r := reg (g + rr)
  match c, x with
  | 0x89, .inl d => done (.mov d r) j
  | 0x89, .inr a => done (.store 8 a r) j
  | 0x8b, .inl d => done (.mov r d) j
  | 0x8b, .inr a => done (.load 8 false r a) j
  | 0x63, .inr a => done (.load 4 true r a) j
  | 0x8d, .inr a => done (.lea r a) j
  | 0x87, .inl d => done (.xchg d r) j
  | 0x85, .inl d => done (.alu .test d r) j
  | 0x81, .inl d => done (.alui (← aluOf g) d (← simm j 4)) (j + 4)
  | 0x83, .inl d => if g = 2 then (do if (← simm j 1) = 0 then done (.carry d) (j + 1) else none) else done (.alui (← aluOf g) d (← simm j 1)) (j + 1)
  | 0xc7, .inl d => if g = 0 then done (.imm d (← simm j 4)) (j + 4) else none
  | 0xc1, .inl d => done (.shi (← shOf g) d (← at' j)) (j + 1)
  | 0xd1, .inl d => done (.shi (← shOf g) d 1) j
  | 0xd3, .inl d => done (.shc (← shOf g) d) j
  | 0xf7, .inl d =>
    match g with
    | 0 => done (.alui .test d (← simm j 4)) (j + 4)
    | 4 => done (.mulu d) j | 5 => done (.muls d) j | 6 => done (.divu d) j | 7 => done (.divs d) j
    | _ => none
  | _, .inl d => if c % 8 = 1 && c < 0x40 then done (.alu (← aluOf (c / 8)) d r) j else none
  | _, _ => none

end Ki.Code
