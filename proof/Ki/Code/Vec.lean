import Ki.Code.X86
/-!
A machine for the loops of `dot`: registers of 64 bits, vector registers of up to 256, memory. This file is to be read, as `X86.lean`: `Ki/Code/Dot*.lean`
have for each loop the list of its instructions, the bytes of each beside what it does, told with the words of this file; that those bytes, one
after another, are the piece that `ki-check code` looks for is checked there, and what the loop comes to is proved.

An instruction is what it makes of the state. `pc` is counted from the first byte of the piece.
-/
namespace Ki.Vec
abbrev W := BitVec 64

/-- What nothing is said of: the answers of the processor to what it is asked (`cpuid`, `xgetbv`), and the operations on numbers with a point. -/
structure Env where
  cpu : W → W → Nat → BitVec 32
  add32 : BitVec 32 → BitVec 32 → BitVec 32
  mul32 : BitVec 32 → BitVec 32 → BitVec 32
  add64 : BitVec 64 → BitVec 64 → BitVec 64
  mul64 : BitVec 64 → BitVec 64 → BitVec 64
  /-- A whole number of 32 bits with a sign to f32; f16 to f32. -/
  itof : BitVec 32 → BitVec 32
  htof : BitVec 16 → BitVec 32
/-- One of them: it is good for looking at the bytes of a list of instructions, which do not depend on it. -/
def Env.any : Env := ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a, fun a => a, fun _ => 0⟩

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

/-- The n bytes of memory from a on, as a number, the lowest first. -/
def ld (m : W → BitVec 8) (a : W) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | n + 1 => ((m (a + BitVec.ofNat 64 n)) ++ ld m a n).cast (by omega)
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
def wide (x : BitVec 32) : W := x.setWidth 64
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

/-! What the loops are for. -/

/-- The product of the elements j of a and b, in 32 bits. -/
def term (m : W → BitVec 8) (a b : W) (j : Nat) : BitVec 32 := (m (a + BitVec.ofNat 64 j)).signExtend 32 * (m (b + BitVec.ofNat 64 j)).signExtend 32
/-- The sum of the products of the first n elements from a and from b on. -/
def dot8 (m : W → BitVec 8) (a b : W) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => dot8 m a b n + term m a b n

/-- Element j of an array of numbers of 64 bits from a on. -/
def elem64 (m : W → BitVec 8) (a : W) (j : Nat) : BitVec 64 := ld m (a + BitVec.ofNat 64 (8 * j)) 8
/-- The sum in lane k of w: f k + f (w + k) + f (2 w + k) + …, q of them, one by one, from z on. -/
def lanes {α} (add : α → α → α) (z : α) (f : Nat → α) (w k : Nat) : Nat → α
  | 0 => z
  | q + 1 => add (lanes add z f w k q) (f (w * q + k))
/-- x + f i + f (i + 1) + …, n of them, one by one. -/
def rest {α} (add : α → α → α) (x : α) (f : Nat → α) (i : Nat) : Nat → α
  | 0 => x
  | n + 1 => add (rest add x f i n) (f (i + n))
/-- `dot` over f64, as SPEC.md has it: eight lanes, their sum, what is left over one by one. -/
def dot64 (E : Env) (m : W → BitVec 8) (a b : W) (n : Nat) : BitVec 64 :=
  let f j := E.mul64 (elem64 m a j) (elem64 m b j)
  let s k := lanes E.add64 0 f 8 k (n / 8)
  let h := E.add64 (E.add64 (E.add64 (s 0) (s 4)) (E.add64 (s 2) (s 6))) (E.add64 (E.add64 (s 1) (s 5)) (E.add64 (s 3) (s 7)))
  rest E.add64 h f (8 * (n / 8)) (n - 8 * (n / 8))

def elem32 (m : W → BitVec 8) (a : W) (j : Nat) : BitVec 32 := ld m (a + BitVec.ofNat 64 (4 * j)) 4
/-- `dot` over f32, as SPEC.md has it: four lanes, their sum, what is left over one by one. The machines do not all give the operands in one order: `mul` is the
product in the lanes, `mulr` that of what is left over. IEEE 754 has the same number either way (only which NaN comes of two may differ). -/
def dot32 (add mul mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b : W) (n : Nat) : BitVec 32 :=
  let s k := lanes add 0 (fun j => mul (elem32 m a j) (elem32 m b j)) 4 k (n / 4)
  rest add (add (add (s 1) (s 0)) (add (s 3) (s 2))) (fun j => mulr (elem32 m a j) (elem32 m b j)) (4 * (n / 4)) (n - 4 * (n / 4))

/-- The sum of whole numbers in 32 bits. -/
def isum (f : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => isum f n + f n
/-- g 0 + g 1 + …, n of them, one by one, from 0 on. -/
def blocks {α} (add : α → α → α) (z : α) (g : Nat → α) : Nat → α
  | 0 => z
  | n + 1 => add (blocks add z g n) (g n)
/-- Element t of a block of 32 numbers of 8 bits from p on. -/
def w8 (m : W → BitVec 8) (p : W) (t : Nat) : BitVec 32 := (m (p + BitVec.ofNat 64 t)).signExtend 32
/-- Element t of a block of 32 numbers of 4 bits, 16 bytes from p on: the lower halves first, then the upper ones; less z. -/
def w4 (z : BitVec 32) (m : W → BitVec 8) (p : W) (t : Nat) : BitVec 32 :=
  (if t < 16 then m (p + BitVec.ofNat 64 t) &&& 15#8 else m (p + BitVec.ofNat 64 (t - 16)) >>> 4).setWidth 32 - z
/-- The sum of the products of a block. -/
def bsum (w : (W → BitVec 8) → W → Nat → BitVec 32) (m : W → BitVec 8) (p q : W) : BitVec 32 := isum (fun t => w m p t * w8 m q t) 32
/-- `dot` over blocks with scales, as SPEC.md has it: `w` reads a block of a, `size` is how many bytes it has. `mulr` is `mul`, or `mul` with its operands the other way round. -/
def dotq (E : Env) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (w : (W → BitVec 8) → W → Nat → BitVec 32) (size : W) (m : W → BitVec 8) (a b sa sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => mulr (E.mul32 (ld m (sa + BitVec.ofNat 64 k * 4) 4) (ld m (sb + BitVec.ofNat 64 k * 4) 4))
    (E.itof (bsum w m (a + BitVec.ofNat 64 k * size) (b + BitVec.ofNat 64 k * 32)))) n

/-! The blocks of a GGUF file. `cvt` makes a number of 32 bits of one of 16: the processor's instruction (`htof`), or `soft`, `soft'`, that do it with a multiplication. -/

/-- The number of 16 bits without its sign, made 32 bits: u · 2¹¹² where that is not above the largest, else an infinity or no number. -/
def mag (E : Env) (h : BitVec 16) : BitVec 32 :=
  if ((h &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 then E.mul32 ((h &&& 0x7fff#16).setWidth 32 <<< 13) 0x77800000#32 else (h &&& 0x7fff#16).setWidth 32 <<< 13 ||| 0x7f800000#32
def sgn (h : BitVec 16) : BitVec 32 := h.signExtend 32 &&& 0x80000000#32
def soft (E : Env) (h : BitVec 16) : BitVec 32 := mag E h ||| sgn h
def soft' (E : Env) (h : BitVec 16) : BitVec 32 := mag E h &&& 0x7fffffff#32 ||| sgn h

/-- How many bytes a block has: 2 is Q4_0, 3 Q4_1, 8 Q8_0. -/
def gsize : Nat → W
  | 2 => 18
  | 3 => 20
  | _ => 34
/-- What a block adds, as SPEC.md has it: (d · scale) · s, for Q4_1 scale · (d · s + m · u). -/
def gval (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (t : Nat) (m : W → BitVec 8) (a b sb : W) : BitVec 32 :=
  match t with
  | 2 => mulr (E.mul32 (cvt (ld m a 2)) (ld m sb 4)) (E.itof (bsum (w4 8) m (a + 2) b))
  | 3 => mulr (ld m sb 4) (E.add32 (mulr (cvt (ld m a 2)) (E.itof (bsum (w4 0) m (a + 4) b))) (E.mul32 (cvt (ld m (a + 2) 2)) (E.itof (isum (w8 m b) 32))))
  | _ => mulr (E.mul32 (cvt (ld m a 2)) (ld m sb 4)) (E.itof (bsum w8 m (a + 2) b))
def dotg (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (t : Nat) (m : W → BitVec 8) (a b sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => gval E cvt mulr t m (a + BitVec.ofNat 64 k * gsize t) (b + BitVec.ofNat 64 k * 32) (sb + BitVec.ofNat 64 k * 4)) n

end Ki.Vec
