import Ki.Code.X86
/-!
A machine for the loops of `dot`: registers of 64 bits, vector registers of up to 256, memory. This file is to be read, as `X86.lean`: `Ki/Code/Dot*.lean`
have for each loop the list of its instructions, the bytes of each beside what it does, told with the words of this file; that those bytes, one
after another, are the piece that `ki-check code` looks for is checked there, and what the loop comes to is proved.

An instruction is what it makes of the state. `pc` is counted from the first byte of the piece.
-/
namespace Ki.Vec
/-- `fl`: the two numbers compared last, if nothing else touched the flags since. -/
structure State where
  pc : Nat
  r : Nat → W
  v : Nat → BitVec 256
  fl : Option (W × W)
  mem : W → BitVec 8

abbrev Step := State → State

/-- Lane i of x, if it is cut into lanes of w bits: the lowest is 0. -/
def lane (w : Nat) (x : BitVec 256) (i : Nat) : BitVec w := x.extractLsb' (i * w) w
/-- The vector whose lanes of w bits are f 0 to f (n - 1); 0 above them. -/
def mk (w : Nat) : Nat → (Nat → BitVec w) → BitVec 256
  | 0, _ => 0
  | n + 1, f => mk w n f ||| (f n).setWidth 256 <<< (n * w)

/-- Element i of a list: which lane goes where. -/
def pick : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => pick l i

/-- The memory with the 4 bytes of x from a on. -/
def st4 (m : W → BitVec 8) (a : W) (x : BitVec 32) : W → BitVec 8 := fun q => if (q - a).toNat < 4 then (x >>> (8 * (q - a).toNat)).setWidth 8 else m q

/-- The same with 8 bytes. -/
def st8 (m : W → BitVec 8) (a : W) (x : W) : W → BitVec 8 := fun q => if (q - a).toNat < 8 then (x >>> (8 * (q - a).toNat)).setWidth 8 else m q

def put {α} (f : Nat → α) (d : Nat) (x : α) : Nat → α := fun q => if q = d then x else f q

/-- The state after an instruction of n bytes that puts x in register d; it may touch the flags. -/
def State.set (s : State) (n d : Nat) (x : W) : State := { s with pc := s.pc + n, r := put s.r d x, fl := none }
/-- The same, the flags as they were. -/
def State.keep (s : State) (n d : Nat) (x : W) : State := { s with pc := s.pc + n, r := put s.r d x }
def State.vec (s : State) (n d : Nat) (x : BitVec 256) : State := { s with pc := s.pc + n, v := put s.v d x }
def State.cmp (s : State) (n : Nat) (a b : W) : State := { s with pc := s.pc + n, fl := some (a, b) }
/-- A jump to t if c holds of what was compared; without that, nowhere. -/
def State.jump (s : State) (n t : Nat) (c : W → W → Bool) : State := match s.fl with
  | some (a, b) => { s with pc := if c a b then t else s.pc + n }
  | none => { s with pc := 1000000 }

def low (x : W) : BitVec 32 := x.setWidth 32
/-- The low half of a vector register, all that the instructions without AVX and those of ARM read. -/
def half (x : BitVec 256) : BitVec 256 := (x.setWidth 128).setWidth 256
/-- What an instruction without AVX leaves in d: the upper half stays. -/
def State.sse (s : State) (n d : Nat) (x : BitVec 256) : State := s.vec n d ((x.setWidth 128).setWidth 256 ||| (s.v d >>> 128) <<< 128)

def State.store4 (s : State) (n : Nat) (a : W) (x : BitVec 32) : State := { s with pc := s.pc + n, mem := st4 s.mem a x }
def State.store8 (s : State) (n : Nat) (a : W) (x : W) : State := { s with pc := s.pc + n, mem := st8 s.mem a x }
/-- Was the first of the two compared the lesser (without sign)? -/
def State.less (s : State) : Bool := match s.fl with | some (a, b) => a.ult b | none => false
/-- `setb`: the lowest byte of d becomes 1 or 0. -/
def State.setb (s : State) (n d : Nat) : State := s.keep n d ((s.r d >>> 8) <<< 8 ||| if s.less then 1 else 0)
/-- `cpuid`: rax, rbx, rcx, rdx are the answer to what stood in eax and ecx. `xgetbv`: eax and edx. -/
def State.cpuid (s : State) (E : Env) (n : Nat) : State :=
  let q := E.cpu (wide (low (s.r 0))) (wide (low (s.r 1)))
  { s with pc := s.pc + n, r := put (put (put (put s.r 0 (wide (q 0))) 3 (wide (q 1))) 1 (wide (q 2))) 2 (wide (q 3)) }
def State.xgetbv (s : State) (E : Env) (n : Nat) : State := { s with pc := s.pc + n, r := put (put s.r 0 (wide (E.cpu 1000 0 0))) 2 (wide (E.cpu 1000 0 1)) }

/-- `pmaddwd`: n lanes of 32 bits, each the sum of the products of two lanes of 16, as numbers with a sign. `paddd`: the sums of the lanes of 32. -/
def madd (n : Nat) (x y : BitVec 256) : BitVec 256 := mk 32 n fun i =>
  (lane 16 x (2 * i)).signExtend 32 * (lane 16 y (2 * i)).signExtend 32 + (lane 16 x (2 * i + 1)).signExtend 32 * (lane 16 y (2 * i + 1)).signExtend 32
def addd (n : Nat) (x y : BitVec 256) : BitVec 256 := mk 32 n fun i => lane 32 x i + lane 32 y i

/-- `vphaddd` over h halves of 128 bits: in each the sums of neighbours in x, two, then those in y. -/
def hadd (h : Nat) (x y : BitVec 256) : BitVec 256 := mk 32 (4 * h) fun i =>
  let z := if i % 4 < 2 then x else y
  lane 32 z (i / 4 * 4 + i % 2 * 2) + lane 32 z (i / 4 * 4 + i % 2 * 2 + 1)
/-- `vpmaddubsw`: x without a sign times y with one, two by two, cut to what 16 bits hold. -/
def maddub (x y : BitVec 256) : BitVec 256 := mk 16 16 fun i =>
  let z : Int := (lane 8 x (2 * i)).toNat * (lane 8 y (2 * i)).toInt + (lane 8 x (2 * i + 1)).toNat * (lane 8 y (2 * i + 1)).toInt
  BitVec.ofInt 16 (max (-32768) (min 32767 z))
/-- psadbw: of every 8 bytes the sum of how far x and y are from each other, in a lane of 64 bits. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f n + f n
def psad (x y : BitVec 256) : BitVec 256 := mk 64 4 fun i =>
  BitVec.ofNat 64 (nsum (fun j => ((lane 8 x (8 * i + j)).toNat - (lane 8 y (8 * i + j)).toNat) + ((lane 8 y (8 * i + j)).toNat - (lane 8 x (8 * i + j)).toNat)) 8)
/-- `dec`: of the flags only that for zero is told, as of a comparison with 0; no instruction in the lists reads another after it. -/
def State.dec (s : State) (n d : Nat) : State := (s.keep n d (s.r d - 1)).cmp 0 (s.r d - 1) 0

/-- The lists of instructions: where each begins, its bytes, what it does. -/
abbrev Code := List (Nat × String × Step)
def Code.at (c : Code) (p : Nat) : Option Step := (c.find? fun x => Nat.beq x.1 p).map (·.2.2)
/-- Are they one after another, from p on, up to e? -/
def Code.fits : Code → Nat → Nat → Bool
  | [], p, e => p == e
  | (q, h, _) :: c, p, e => p == q && fits c (p + h.length / 2) e
def Code.bytes (c : Code) : String := String.join (c.map (·.2.1))

/-- n steps; where there is no instruction the machine stays. -/
def run (c : Code) : Nat → State → State
  | 0, s => s
  | n + 1, s => match c.at s.pc with | some f => run c n (f s) | none => s

end Ki.Vec
