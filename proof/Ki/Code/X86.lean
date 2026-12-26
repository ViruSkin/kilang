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
  /-- a piece of code of `pieces`, with the words it was given -/
  | piece (k : Nat) (args : List W)
  deriving Repr

/-- What was asked so far, the last first, and what the system answers after it: a number, and the bytes of a `read`. Nothing is said of the
answers. `thread`: where fs points, the words of the thread; it stays. `left`: what a piece of `pieces` leaves in the registers and the
places of the stack that it used for itself. -/
structure Io where
  thread : W
  did : List Event
  os : List Event → W × (Nat → BitVec 8)
  left : List Event → W → W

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

/-- The bytes from a on up to a 0, not more than the system takes for the name of a file. -/
def Mem.text (m : Mem) (a : W) : List (BitVec 8) := (m.bytes a 4096).takeWhile (· != 0)

/-- n bytes in whole pages. -/
def pages (n : W) : Nat := (n.toNat + 4095) / 4096 * 4096

/-- The calls of the system: 1 write, 0 read, 3 close, 231 exit, 217 getdents64, 257 openat,
263 unlinkat, 9 mmap; of others nothing is said. 9 is asked for as in `step`: new pages
of zeros in place of what is at a. Where they are there the answer is a, and with any other answer nothing has changed. The system writes no more than it says and
than it was given room for. That `exit` does not come back is not said: the program would go on. -/
def Mem.sys (m : Mem) (nr a b c d : W) : Option (W × Mem) :=
  if nr = 1 then let m := m.told (.write a (m.bytes b c.toNat)); some (m.answer.1, m)
  else if nr = 0 then let m := m.told (.read a c); some (m.answer.1, m.fill b (min c.toNat m.answer.1.toNat) m.answer.2)
  else if nr = 3 then let m := m.told (.close a); some (m.answer.1, m)
  else if nr = 231 then let m := m.told (.exit a); some (m.answer.1, m)
  else if nr = 217 then let m := m.told (.dents a c); some (m.answer.1, m.fill b (min c.toNat m.answer.1.toNat) m.answer.2)
  else if nr = 257 then let m := m.told (.openat a (m.text b) c d); some (m.answer.1, m)
  else if nr = 263 then let m := m.told (.unlinkat a (m.text b) c); some (m.answer.1, m)
  else if nr = 9 then let m := m.told (.pages a b); some (m.answer.1, if m.answer.1 = a then m.fill a (pages b) fun _ => 0 else m)
  else none

/-- rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7, r8 to r15. -/
abbrev Reg := Fin 16

structure Flags where
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving Repr

def Flags.add (a b : W) : Flags :=
  { cf := decide (2 ^ 64 ≤ a.toNat + b.toNat), zf := a + b == 0, sf := (a + b).msb, of := decide ((a + b).toInt ≠ a.toInt + b.toInt) }
def Flags.sub (a b : W) : Flags :=
  { cf := decide (a.toNat < b.toNat), zf := a - b == 0, sf := (a - b).msb, of := decide ((a - b).toInt ≠ a.toInt - b.toInt) }
def Flags.logic (r : W) : Flags := { cf := false, zf := r == 0, sf := r.msb, of := false }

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
  /-- load of 8 bytes from the address a -/
  | absload (d : Reg) (a : W)
  /-- `test` of the low half of d with itself -/
  | test32 (d : Reg)
  /-- piece k of `pieces`, all of it -/
  | piece (k : Nat)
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
above 2^63, turns it (`cvtsi2sd`) and doubles it. To a whole number (`cvttsd2si`) cuts towards 0; NaN gives 0, and past the ends of the type
its nearest number: for the narrow types by a comparison with each end and `cmov`. The names with `-lit`: the same with a in rax and b in rbx, for a
that is written out: b is computed first. -/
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
  ⟨"f64-to-u8", [0], 7, false, "66480f6ec0660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f\
     2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c0488d6424f048890424b8ff000000488b1c24488d6424104839c34889c1\
     480f42cb4889c8"⟩,
  ⟨"f64-to-u16", [0], 15, false, "66480f6ec0660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f\
     2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c0488d6424f048890424b8ffff0000488b1c24488d6424104839c34889c1\
     480f42cb4889c8"⟩,
  ⟨"f64-to-u32", [0], 31, false, "66480f6ec0660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f\
     2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c0488d6424f048890424b8ffffffff488b1c24488d6424104839c34889c1\
     480f42cb4889c8"⟩,
  ⟨"f64-to-u64", [0], 63, false, "66480f6ec0660f57d2660f2ec27a40763e48b9000000000000e04366480f6ed1660f2ec27307f2480f2cc0eb240f28d8f20f5cdaf2480f\
     2cc34883f8017007480fbaf83feb0b48c7c0ffffffffeb0231c0"⟩,
  ⟨"i64-to-f64", [0], 63, false, "f2480f2ac066480f7ec0"⟩,
  ⟨"f64-to-i8", [0], 7, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c0488d6424f048890424b87f000000488b1c24488d\
     6424104839c34889c1480f4ccb4889c8488d6424f04889042448c7c080ffffff488b1c24488d6424104839c34889c1480f4fcb4889c8"⟩,
  ⟨"f64-to-i16", [0], 15, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c0488d6424f048890424b8ff7f0000488b1c24488d\
     6424104839c34889c1480f4ccb4889c8488d6424f04889042448c7c00080ffff488b1c24488d6424104839c34889c1480f4fcb4889c8"⟩,
  ⟨"f64-to-i32", [0], 31, true, "66480f6ec0f2480f2cc04883f8017113660f57d2660f2ec27a07760748ffc8eb0231c0488d6424f048890424b8ffffff7f488b1c24488d\
     6424104839c34889c1480f4ccb4889c8488d6424f04889042448c7c000000080488b1c24488d6424104839c34889c1480f4fcb4889c8"⟩,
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
  ⟨"fma-f32", [0, 3, 6], 31, false, "660f6ec0660f6ecb660f6ed6c4e271a9c2660f7ec0"⟩,
  ⟨"u64-to-f32", [0], 31, false, "4885c07807f3480f2ac0eb174889c148d1e989c283e2014809d1f3480f2ac1f30f58c0660f7ec0"⟩,
  ⟨"f32-to-u8", [0], 7, false, "660f6ec00f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480f\
     baf83feb0b48c7c0ffffffffeb0231c0488d6424f048890424b8ff000000488b1c24488d6424104839c34889c1480f42cb4889c8"⟩,
  ⟨"f32-to-u16", [0], 15, false, "660f6ec00f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480f\
     baf83feb0b48c7c0ffffffffeb0231c0488d6424f048890424b8ffff0000488b1c24488d6424104839c34889c1480f42cb4889c8"⟩,
  ⟨"f32-to-u32", [0], 31, false, "660f6ec00f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480f\
     baf83feb0b48c7c0ffffffffeb0231c0488d6424f048890424b8ffffffff488b1c24488d6424104839c34889c1480f42cb4889c8"⟩,
  ⟨"f32-to-u64", [0], 63, false, "660f6ec00f57d20f2ec27a397637b90000005f660f6ed10f2ec27307f3480f2cc0eb240f28d8f30f5cdaf3480f2cc34883f8017007480f\
     baf83feb0b48c7c0ffffffffeb0231c0"⟩,
  ⟨"i64-to-f32", [0], 31, false, "f3480f2ac0660f7ec0"⟩,
  ⟨"f32-to-i8", [0], 7, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c0488d6424f048890424b87f000000488b1c24488d642410\
     4839c34889c1480f4ccb4889c8488d6424f04889042448c7c080ffffff488b1c24488d6424104839c34889c1480f4fcb4889c8"⟩,
  ⟨"f32-to-i16", [0], 15, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c0488d6424f048890424b8ff7f0000488b1c24488d642410\
     4839c34889c1480f4ccb4889c8488d6424f04889042448c7c00080ffff488b1c24488d6424104839c34889c1480f4fcb4889c8"⟩,
  ⟨"f32-to-i32", [0], 31, true, "660f6ec0f3480f2cc04883f80171110f57d20f2ec27a07760748ffc8eb0231c0488d6424f048890424b8ffffff7f488b1c24488d642410\
     4839c34889c1480f4ccb4889c8488d6424f04889042448c7c000000080488b1c24488d6424104839c34889c1480f4fcb4889c8"⟩,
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
  ⟨"ne-f32-lit", [0, 3], 0, false, "660f6ec8660f6ec30f2ec80f95c10f9ac208d10fb6c1"⟩]

/-- The highest bit of what piece k gives in rax, and whether it has a sign; 0 to 2 give 64 bits, 3 gives 32. -/
def pieceTop (k : Nat) : Nat × Bool :=
  if k < 4 then (if k = 3 then 31 else 63, false) else match floats[k - 4]? with | some f => (f.top, f.signed) | none => (63, false)
/-- The registers in which a piece of `pieces` is given its words. -/
def pieceRegs (k : Nat) : List Reg :=
  if k < 4 then (match k with | 0 | 2 => [0, 3] | 3 => [0] | _ => []) else match floats[k - 4]? with | some f => f.regs | none => []
/-- What it gives, where the world answers w: as many bits of w as the type of its answer has. -/
def pieceOut (k : Nat) (w : W) : W :=
  if (pieceTop k).2 then (w <<< (63 - (pieceTop k).1)).sshiftRight (63 - (pieceTop k).1) else w &&& BitVec.ofNat 64 (2 ^ ((pieceTop k).1 + 1) - 1)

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

def Stack.faults (k : Stack) (a : W) : Bool := decide (a.toNat < k.lim) && decide (k.lim ≤ a.toNat + guard)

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

def step (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) : Out :=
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
    -- rcx is then the place after it, r11 the flags, of which nothing is said here (it is told as an answer of the system)
    | .fsload d o =>
      let a := s.mem.io.thread + o
      if k.faults a then .fault else .next { s with pc := nx, r := put s.r d (ld s.mem a 8) }
    | .absload d a => if k.faults a then .fault else .next { s with pc := nx, r := put s.r d (widen 8 false (ld s.mem a 8)) }
    | .test32 d => .next { s with pc := nx, fl := some { Flags.logic (s.r d &&& 0xffffffff#64) with sf := (s.r d).getLsbD 31 } }
    -- the answer is in rax; rsp, rbp and r13 to r15 are as they were; it takes up to 64 bytes of the stack
    | .piece i =>
      if (s.r 4).toNat < k.lim + 64 then .fault else
      let m := s.mem.told (.piece i ((pieceRegs i).map s.r))
      .next { pc := nx, fl := none
              r := fun x => if x = 0 then pieceOut i m.answer.1 else if x = 4 ∨ x = 5 ∨ 13 ≤ x.val then s.r x else m.io.left m.io.did (BitVec.ofNat 64 x.val)
              mem := { m with byte := fun x => if k.lim ≤ x.toNat ∧ x.toNat < (s.r 4).toNat then (m.io.left m.io.did x).setWidth 8 else m x } }
    -- for 9: to be read and written (3), at that place, of no file (0x4032, -1, 0)
    | .sys =>
      if s.r 0 = 9 ∧ ¬ (s.r 2 = 3 ∧ s.r 10 = 0x4032 ∧ s.r 8 = -1 ∧ s.r 9 = 0) then .bad else
      match s.mem.sys (s.r 0) (s.r 7) (s.r 6) (s.r 2) (s.r 10) with
      | none => .bad
      | some (w, m) => .next { s with pc := nx, r := put (put (put s.r 1 (BitVec.ofNat 64 nx)) 11 (m.io.os []).1) 0 w, mem := m }

/-! ### The bytes -/

def ccOf : Nat → Option Cc
  | 0 => some .o | 1 => some .no | 2 => some .b | 3 => some .ae | 4 => some .e | 5 => some .ne | 6 => some .be | 7 => some .a
  | 8 => some .s | 9 => some .ns | 12 => some .l | 13 => some .ge | 14 => some .le | 15 => some .g | _ => none

def aluOf : Nat → Option Alu
  | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor | 7 => some .cmp | _ => none

/-- Pieces that kic writes as they are, known by their bytes: what they do is not looked at. It is taken for granted that each of them gives
an answer in rax and changes no memory of the program but the 64 bytes under its stack: 0 `os-spawn` (fork, dup3, execve, wait4), 1 `os-clock` (clock_gettime), 2 `os-exec`
(execveat), 3 the bits of an f64 to those of the f32 next to it (cvtsd2ss);
from 4 on `floats`. -/
def pieces : List (List Nat) :=
  let hex (s : String) : List Nat :=
    let rec go : List Char → List Nat
      | a :: b :: r => (d a * 16 + d b) :: go r
      | _ => []
    go s.toList
  [hex "488b0b488d53084801d14531c94839ca7314440fb61248ffc24d89d04d09c874114d89d1ebe748c7c0ffffffffe9dd0000004989c14989dab8390000000f054885\
    c00f858c0000004c89ca48c1ea2075224c89cfbe0100000031d2b8240100000f054c89cfbe0200000031d2b8240100000f054881ec001000004889e7498d720849\
    8b124801f24839d67317803e0074124889374883c7088a0e48ffc684c975f7ebe448c70700000000488b042500008000488b08488d54c810488b3c244889e6b83b\
    0000000f05bf7f000000b8e70000000f054889c74883ec10c70424ff0000004889e631d24531d2b83d0000000f058b04244883c41089c183e17f74088d81800000\
    00eb08c1e80825ff000000", hex "4883ec104889e3b801000000b9e4000000565741524889f24989fa4889de4889c789c80f05415a5f5e488b0424488b5c24084883c410be00ca000048baffff0000\
    ffffffff4821d6ba00009a3b4809d64889c2480fafd64801da4889d0",
   hex "488b142500008000488b0a4c8d54ca10498d72f8488d14c24889df41b800100000b8420100000f05", hex "66480f6ec0f20f5ac0660f7ec0"] ++ floats.map fun f => hex f.code
where d (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

/-- The pieces that begin with the byte c, with their numbers; the longer ones first, for some begin as others do. -/
def piecesOf : Array (List (List Nat × Nat)) :=
  (Array.range 256).map fun c => (pieces.zipIdx.filter fun (bs, _) => bs.head? == some c).mergeSort fun a b => a.1.length ≥ b.1.length

def shOf : Nat → Option Sh | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

/-- The instruction that begins at p (the file is loaded at base, its bytes are b), and where the next one begins. -/
def decode (b : ByteArray) (base : Nat) (p : Nat) : Option (Ins × Nat) := do
  if p < base then none
  let at' (i : Nat) : Option Nat := (b[i]?).map UInt8.toNat
  let imm (i n : Nat) : Option Nat := (List.range n).foldrM (fun j v => do return v * 256 + (← at' (i + j))) 0
  let simm (i n : Nat) : Option W := do return (BitVec.ofNat (8 * n) (← imm i n)).signExtend 64
  let reg (n : Nat) : Reg := Fin.ofNat 16 n
  for (bs, k) in piecesOf.getD (← at' (p - base)) [] do
    if bs.zipIdx.all fun (x, i) => at' (p - base + i) == some x then return (.piece k, p + bs.length)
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
  | 0x83, .inl d => done (.alui (← aluOf g) d (← simm j 1)) (j + 1)
  | 0xc7, .inl d => if g = 0 then done (.imm d (← simm j 4)) (j + 4) else none
  | 0xc1, .inl d => done (.shi (← shOf g) d (← at' j)) (j + 1)
  | 0xd3, .inl d => done (.shc (← shOf g) d) j
  | 0xf7, .inl d =>
    match g with
    | 4 => done (.mulu d) j | 5 => done (.muls d) j | 6 => done (.divu d) j | 7 => done (.divs d) j
    | _ => none
  | _, .inl d => if c % 8 = 1 && c < 0x40 then done (.alu (← aluOf (c / 8)) d r) j else none
  | _, _ => none

end Ki.Code
