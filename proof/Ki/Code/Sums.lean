/-!
What the loops of `dot` add up, and what a line of a number is, in words that know nothing of a machine: functions of the bytes in the memory. This file is to be read:
`X86.lean` says with it what the pieces for `dot` and for printing come to, `Low.lean` what the source means by them.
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

/-- The n bytes of memory from a on, as a number, the lowest first. -/
def ld (m : W → BitVec 8) (a : W) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | n + 1 => ((m (a + BitVec.ofNat 64 n)) ++ ld m a n).cast (by omega)
def wide (x : BitVec 32) : W := x.setWidth 64

/-- The memory with the 4 bytes of x from a on. -/
def st4 (m : W → BitVec 8) (a : W) (x : BitVec 32) : W → BitVec 8 := fun q => if (q - a).toNat < 4 then (x >>> (8 * (q - a).toNat)).setWidth 8 else m q

/-! What the loops are for. -/

/-- `axpby` over f32, as SPEC.md has it: the first of n elements from y on becomes itself times a plus that at x times b, each product and the sum rounded; then the next. -/
def axpby (E : Env) (m : W → BitVec 8) (y x : W) (a b : BitVec 32) : Nat → W → BitVec 8
  | 0 => m
  | n + 1 => axpby E (st4 m y (E.add32 (E.mul32 (ld m y 4) a) (E.mul32 (ld m x 4) b))) (y + 4) (x + 4) a b n

/-- The first of n elements from y on becomes f of itself and of those at x and p; then the next. -/
def each (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (y x p : W) : Nat → W → BitVec 8
  | 0 => m
  | n + 1 => each f (st4 m y (f (ld m y 4) (ld m x 4) (ld m p 4))) (y + 4) (x + 4) (p + 4) n
/-- `vaxpby`, as SPEC.md has it: an element times its own number of the third array plus that of the second times b, each product and the sum rounded. -/
def axf (E : Env) (b u v w : BitVec 32) : BitVec 32 := E.add32 (E.mul32 u w) (E.mul32 v b)
/-- `copy`: the element of the second array. -/
def cpf (_ v _ : BitVec 32) : BitVec 32 := v
/-- `move`: the elements of 8 bytes a to b - 1 from y on are those that stood at the same places from x on, wherever the two parts lie. -/
def moved (m : W → BitVec 8) (y x : W) (a b : Nat) : W → BitVec 8 := fun q => if 8 * a ≤ (q - y).toNat ∧ (q - y).toNat < 8 * b then m (x + (q - y)) else m q
/-- `fill`: the elements of 8 bytes a to b - 1 from y on are v. -/
def filled (m : W → BitVec 8) (y v : W) (a b : Nat) : W → BitVec 8 := fun q => if 8 * a ≤ (q - y).toNat ∧ (q - y).toNat < 8 * b then (v >>> (8 * ((q - y).toNat % 8))).setWidth 8 else m q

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

/-! The blocks of Q2_K, the type 10 of GGUF: 256 numbers in 84 bytes, 8 parts of 32. 16 bytes from the first on: of half h of part c the byte 2 c + h, below its scale, above its
least value; then the numbers, 2 bits each; at 80 and at 82 the scale d and the scale of the least values, 16 bits each. -/

/-- Number t of part c. -/
def kq (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 32 := ((m (a + BitVec.ofNat 64 (16 + 32 * (c / 4) + t)) >>> (2 * (c % 4))) &&& 3#8).setWidth 32
/-- The scale of the half where it lies, and its least value. -/
def kscale (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 32 := (m (a + BitVec.ofNat 64 (2 * c + t / 16)) &&& 15#8).setWidth 32
def kleast (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 32 := (m (a + BitVec.ofNat 64 (2 * c + t / 16)) >>> 4).setWidth 32
/-- What part c adds, as SPEC.md has it: scale · (d · s + m · u). -/
def kval (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (c : Nat) : BitVec 32 :=
  mulr (ld m sb 4) (E.add32 (mulr (cvt (ld m (a + 80) 2)) (E.itof (isum (fun t => kscale m a c t * kq m a c t * w8 m b t) 32)))
    (mulr (cvt (ld m (a + 82) 2)) (E.itof (isum (fun t => - (kleast m a c t * w8 m b t)) 32))))
def dotk (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => kval E cvt mulr m (a + BitVec.ofNat 64 (k / 8) * 84) (b + BitVec.ofNat 64 k * 32) (sb + BitVec.ofNat 64 k * 4) (k % 8)) (8 * n)

/-! Blocks of Q4_K (144 bytes, h = 0) and Q5_K (176 bytes, h = 32): two numbers of 16 bits, 12 bytes with 8 scales and 8 least values of 6 bits each, for Q5_K 32 bytes with the fifth
bits, then 128 bytes of halves; 256 numbers in 8 parts of 32. -/
/-- Number t of part c: its half byte, and for Q5_K 16 more if bit c of byte t of the fifth bits is set. -/
def k5q (h : W) (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 8 :=
  ((m (a + h + BitVec.ofNat 64 (16 + 32 * (c / 2) + t)) >>> (4 * (c % 2))) &&& 15#8) ||| (((m (a + BitVec.ofNat 64 (16 + t)) >>> c) <<< 4) &&& ((h >>> 1).setWidth 8 &&& 16#8))
/-- The scale of part c and its least value. -/
def k5scale (m : W → BitVec 8) (a : W) (c : Nat) : BitVec 8 :=
  if c < 4 then m (a + BitVec.ofNat 64 (4 + c)) &&& 63#8 else (m (a + BitVec.ofNat 64 (8 + c)) &&& 15#8) ||| ((m (a + BitVec.ofNat 64 c) >>> 6) <<< 4)
def k5least (m : W → BitVec 8) (a : W) (c : Nat) : BitVec 8 :=
  if c < 4 then m (a + BitVec.ofNat 64 (8 + c)) &&& 63#8 else (m (a + BitVec.ofNat 64 (8 + c)) >>> 4) ||| ((m (a + BitVec.ofNat 64 (4 + c)) >>> 6) <<< 4)
def k5val (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (h : W) (m : W → BitVec 8) (a b sb : W) (c : Nat) : BitVec 32 :=
  mulr (ld m sb 4) (E.add32 (mulr (cvt (ld m a 2)) (E.itof ((k5scale m a c).setWidth 32 * isum (fun t => (k5q h m a c t).setWidth 32 * w8 m b t) 32)))
    (mulr (cvt (ld m (a + 2) 2)) (E.itof (- ((k5least m a c).setWidth 32 * isum (w8 m b) 32)))))
def dotk5 (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (h : W) (m : W → BitVec 8) (a b sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => k5val E cvt mulr h m (a + BitVec.ofNat 64 (k / 8) * (h + 144)) (b + BitVec.ofNat 64 k * 32) (sb + BitVec.ofNat 64 k * 4) (k % 8)) (8 * n)

/-! Blocks of Q6_K, 210 bytes: 128 bytes with the low halves of 256 numbers, 64 with their high 2 bits, 16 scales of 8 bits with a sign, one for each 16 numbers, and a number of 16
bits; 8 parts of 32. -/
/-- Number t of part c, 0 to 63: it stands for itself less 32. -/
def k6q (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 8 :=
  ((m (a + BitVec.ofNat 64 (64 * (c / 4) + 32 * (c % 2) + t)) >>> (4 * (c % 4 / 2))) &&& 15#8) ||| (((m (a + BitVec.ofNat 64 (128 + 32 * (c / 4) + t)) >>> (2 * (c % 4))) <<< 4) &&& 48#8)
def k6val (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (c : Nat) : BitVec 32 :=
  mulr (ld m sb 4) (mulr (cvt (ld m (a + 208) 2)) (E.itof (isum (fun t => (m (a + BitVec.ofNat 64 (192 + (2 * c + t / 16)))).signExtend 32 * (((k6q m a c t).setWidth 32 - 32#32) * w8 m b t)) 32)))
def dotk6 (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => k6val E cvt mulr m (a + BitVec.ofNat 64 (k / 8) * 210) (b + BitVec.ofNat 64 k * 32) (sb + BitVec.ofNat 64 k * 4) (k % 8)) (8 * n)

/-! Blocks of weights of one bit, 18 bytes: a number of 16 bits, their scale, then 128 bits, the lowest of a byte first: 1 stands for 1, 0 for -1; 4 parts of 32. -/
/-- Bit t of part c, twice: it stands for itself less 1. -/
def k1q (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 8 := ((m (a + BitVec.ofNat 64 (2 + (4 * c + t / 8))) >>> (t % 8)) &&& 1#8) <<< 1
def k1val (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (c : Nat) : BitVec 32 :=
  mulr (ld m sb 4) (mulr (cvt (ld m a 2)) (E.itof (isum (fun t => ((k1q m a c t).setWidth 32 - 1#32) * w8 m b t) 32)))
def dotk1 (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => k1val E cvt mulr m (a + BitVec.ofNat 64 (k / 4) * 18) (b + BitVec.ofNat 64 k * 32) (sb + BitVec.ofNat 64 k * 4) (k % 4)) (4 * n)

/-! Blocks of Q2_0, 18 bytes: a number of 16 bits, their scale, then 64 numbers of 2 bits, the lowest of a byte first: each stands for itself less 1; 2 parts of 32. -/
/-- Number t of part c: it stands for itself less 1. -/
def k20q (m : W → BitVec 8) (a : W) (c t : Nat) : BitVec 8 := (m (a + BitVec.ofNat 64 (2 + (8 * c + t / 4))) >>> (2 * (t % 4))) &&& 3#8
def k20val (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (c : Nat) : BitVec 32 :=
  mulr (ld m sb 4) (mulr (cvt (ld m a 2)) (E.itof (isum (fun t => ((k20q m a c t).setWidth 32 - 1#32) * w8 m b t) 32)))
def dotk20 (E : Env) (cvt : BitVec 16 → BitVec 32) (mulr : BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (a b sb : W) (n : Nat) : BitVec 32 :=
  blocks E.add32 0 (fun k => k20val E cvt mulr m (a + BitVec.ofNat 64 (k / 2) * 18) (b + BitVec.ofNat 64 k * 32) (sb + BitVec.ofNat 64 k * 4) (k % 2)) (2 * n)

/-- The digits of n, as the characters 0 to 9. -/
def digits (n : Nat) : List (BitVec 8) := if n < 10 then [BitVec.ofNat 8 (48 + n)] else digits (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)]
/-- The line for a number: minus if it is below 0, its digits, the end of the line. -/
def line (i : Int) : List (BitVec 8) := (if i < 0 then [45] else []) ++ digits i.natAbs ++ [10]

end Ki.Vec
