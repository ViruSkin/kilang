import Ki.Code.X86
/-!
AArch64: what its words mean. This file is to be read, after `X86.lean`: the machine is the one that is told there, and `words` says which of its
small steps a word of 4 bytes is made of. The first of them stands at the address p of the word, the next at p + 1, and so on: no word of a
program lies there, for they all lie at multiples of 4. After the last the machine is at p + 4.

The registers: x0 to x7 are 0, 3, 6, 7, 8, 9, 10, 12, as where kic keeps the same on x86-64; sp 4, x29 5, x25 13, x26 14, x28 15, x16 1, x17 2, x8 11,
x19 to x24 16 to 21, x30 22, the others from 23 on; 32 is a register of this file, for what a word needs on its way.
-/
namespace Ki.Code.Arm

def regs : Array Reg := #[0, 3, 6, 7, 8, 9, 10, 12, 11, 23, 24, 25, 26, 27, 28, 29, 1, 2, 30, 16, 17, 18, 19, 20, 21, 13, 14, 31, 15, 5, 22, 32]
/-- Register n where 31 is the stack pointer. -/
def xs (n : Nat) : Reg := if n = 31 then 4 else regs.getD n 32
/-- Register n where 31 is no register: what is written there is lost. -/
def xz (n : Nat) : Reg := regs.getD n 32
/-- To read register n where 31 stands for 0. -/
def zero (n : Nat) : List Ins := if n = 31 then [.imm 32 0] else []

def conds : Array Ca := #[.eq, .ne, .hs, .lo, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le]

/-- The number that n bits of v from i on stand for; with signs. -/
def bits (v i n : Nat) : Nat := v / 2 ^ i % 2 ^ n
def sbits (v i n : Nat) : Int := let b := bits v i n; if b < 2 ^ (n - 1) then b else (b : Int) - 2 ^ n
def goes (p : Nat) (d : Int) : Option Nat := let t := (p : Int) + 4 * d; if t < 0 then none else some t.toNat

/-- The mask that a logical operation has in it (64 bits): `ones` ones, turned right by r, over and over. -/
def mask (n r s : Nat) : Option W :=
  let size := if n = 1 then 64 else if s < 32 then 32 else if s < 48 then 16 else if s < 56 then 8 else if s < 60 then 4 else if s < 62 then 2 else 0
  if size = 0 then none else
  let ones := s % size + 1
  let r := r % size
  if ones = size then none else
  let v := 2 ^ ones - 1
  let v := (v / 2 ^ r) + (v % 2 ^ r) * 2 ^ (size - r)
  some (BitVec.ofNat 64 ((List.range (64 / size)).foldl (fun a i => a + v * 2 ^ (size * i)) 0))

/-- The words of which a part differs from place to place (`wordsOf`). -/
def letters : List (Char × Nat × Nat) := [
  -- the line that a stop tells: movz x0, and brk; adr x11; b
  ('L', 0xffe0001f, 0xd2800000), ('T', 0xffe0001f, 0xd4200000), ('A', 0x9f00001f, 0x1000000b), ('J', 0xfc000000, 0x14000000)]
def words : String → List (Nat × Nat) := wordsOf letters
/-- The pieces of `ops` for this machine. -/
def pieces : Array (List (List (Nat × Nat) × List (Nat × Nat) × Nat)) := wordPieces letters floats.length (floats.length + arms.length)

/-- What the word v at p does. -/
def word (p v : Nat) : Option (List Ins) := do
  let d := bits v 0 5; let n := bits v 5 5; let m := bits v 16 5
  let wide := bits v 31 1 = 1
  if v = 0xd503201f || v = 0xd5033bbf then return [.nop] -- and dmb ish
  if v = 0xd4000001 then return [.svc]
  if v / 2 ^ 21 = 0xd4200000 / 2 ^ 21 && d = 0 then return [.brk]
  if v = 0xd65f03c0 then return [.back]
  -- ldr d, [x27]
  if v / 32 = 0xf9400360 / 32 && d ≠ 31 then return [.args 32, .load 8 false (xz d) { base := 32, index := none, disp := 0 }]
  -- mov d, x27; add d, x27, a, lsl 3
  if v / 32 = 0xaa1b03e0 / 32 && d ≠ 31 then return [.args (xz d)]
  if v / 2 ^ 21 = 0xf8600000 / 2 ^ 21 && n = 27 && bits v 10 6 = 30 && m ≠ 31 && d ≠ 31 then
    return [.args 32, .load 8 false (xz d) { base := 32, index := some (xz m, 8), disp := 0 }]
  if v / 65536 = 0x8b1b && bits v 10 6 = 0 && d ≠ 31 && n ≠ 31 then return [.args 32, .bin .add (xz d) (xz n) 32]
  -- blr
  if v / 1024 = 0xd63f0000 / 1024 && d = 0 then return [.mov 32 (xz n), .imm 22 (BitVec.ofNat 64 (p + 4)), .gor 32]
  -- b, bl
  if bits v 26 6 = 5 then return [.jmp (← goes p (sbits v 0 26))]
  if bits v 26 6 = 37 then return [.imm 22 (BitVec.ofNat 64 (p + 4)), .go (← goes p (sbits v 0 26))]
  if bits v 24 8 = 0x54 && bits v 4 1 = 0 then return [.jca (← conds[bits v 0 4]?) (← goes p (sbits v 5 19))]
  -- cbz, cbnz; tbz, tbnz
  if bits v 25 7 = 0x1a && d ≠ 31 then return [.ext 32 false 32 (xz d), .jz (bits v 24 1 = 0) 32 (← goes p (sbits v 5 19))]
  if bits v 25 7 = 0x5a then return zero d ++ [.jz (bits v 24 1 = 0) (xz d) (← goes p (sbits v 5 19))]
  if bits v 25 6 = 0x1b then
    return zero d ++ [.bini .and 32 (xz d) (BitVec.ofNat 64 (2 ^ (bits v 31 1 * 32 + bits v 19 5))), .jz (bits v 24 1 = 0) 32 (← goes p (sbits v 5 14))]
  -- adr
  if bits v 31 1 = 0 && bits v 24 5 = 0x10 then
    return [.imm (xz d) (BitVec.ofInt 64 ((p : Int) + sbits v 5 19 * 4 + bits v 29 2))]
  -- movz, movn
  if wide && bits v 23 6 = 0x25 then
    let w := BitVec.ofNat 64 (bits v 5 16 * 2 ^ (16 * bits v 21 2))
    let gap := BitVec.ofNat 64 (0xffff * 2 ^ (16 * bits v 21 2))
    if bits v 29 2 = 2 then return [.imm (xz d) w]
    if bits v 29 2 = 0 then return [.imm (xz d) (~~~w)]
    if bits v 29 2 = 3 then return [.bini .and (xz d) (xz d) (~~~gap), .bini .or (xz d) (xz d) w]
    none
  -- add, sub with a number
  if wide && bits v 23 6 = 0x22 then
    let w := BitVec.ofNat 64 (bits v 10 12 * 2 ^ (12 * bits v 22 1))
    let sub := bits v 30 1 = 1
    if bits v 29 1 = 0 then return if w = 0 then [.mov (xs d) (xs n)] else [.bini (if sub then .sub else .add) (xs d) (xs n) w]
    return .flagi (if sub then .sub else .add) (xs n) w :: if d = 31 then [] else [.bini (if sub then .sub else .add) (xz d) (xs n) w]
  -- add, sub of registers, the second moved left or right
  if wide && bits v 24 5 = 0x0b && bits v 21 1 = 0 && bits v 22 2 ≠ 3 then
    let move : Bin := if bits v 22 2 = 0 then .shl else if bits v 22 2 = 1 then .shr else .sar
    let sub := bits v 30 1 = 1
    let k := bits v 10 6
    if n = 31 && m = 31 then none
    let (pre, b) := if k = 0 then (zero n ++ zero m, xz m) else ([Ins.bini move 32 (xz m) (BitVec.ofNat 64 k)], 32)
    if k ≠ 0 && (n = 31 || m = 31) then none
    let flags : List Ins := if bits v 29 1 = 1 then [.flag (if sub then .sub else .add) (xz n) b] else []
    return pre ++ flags ++ if d = 31 then [] else [.bin (if sub then .sub else .add) (xz d) (xz n) b]
  -- and, orr, eor, ands of registers; with bit 21 the second turned
  if wide && bits v 24 5 = 0x0a && bits v 22 2 = 0 then
    let k := bits v 10 6
    let op := bits v 29 2
    let turn := bits v 21 1 = 1
    if op = 1 && n = 31 && k = 0 && !turn then return if m = 31 then [.imm (xz d) 0] else [.mov (xz d) (xz m)]
    if m = 31 && op = 1 && !turn && n ≠ 31 then return [.mov (xz d) (xz n)]
    if n = 31 && !(op = 1 && k = 0) || m = 31 then none
    let o : Bin := if op = 1 then .or else if op = 2 then .xor else .and
    let pre : List Ins := if k ≠ 0 then [.bini .shl 32 (xz m) (BitVec.ofNat 64 k)] else []
    let b := if k ≠ 0 then 32 else xz m
    let pre := if turn then pre ++ [.bini .xor 32 b (-1)] else pre
    let b := if turn then 32 else b
    if n = 31 then return pre ++ [.mov (xz d) b]
    let r := if d = 31 then 32 else xz d
    return pre ++ [.bin o r (xz n) b] ++ if op = 3 then [.flagi .logic r 0] else []
  -- with a mask
  if wide && bits v 23 6 = 0x24 then
    let w ← mask (bits v 22 1) (bits v 16 6) (bits v 10 6)
    let op := bits v 29 2
    let o : Bin := if op = 1 then .or else if op = 2 then .xor else .and
    if n = 31 && op ≠ 1 then none
    if n = 31 then return [.imm (xs d) w]
    if op = 3 then return [.bini o (xz d) (xz n) w, .flagi .logic (xz d) 0]
    return [.bini o (xs d) (xz n) w]
  -- ubfm, sbfm: moves to the right and left, and the low bits
  if bits v 23 6 = 0x26 && (bits v 29 2 = 2 || bits v 29 2 = 0) then
    let r := bits v 16 6; let s := bits v 10 6
    let sx := bits v 29 2 = 0
    if n = 31 then none
    if !wide then
      if r = 0 && (s = 7 || s = 15) && !sx then return [.ext (s + 1) false (xz d) (xz n)]
      if !sx && s = 31 then return [.ext 32 false (xz d) (xz n), .bini .shr (xz d) (xz d) (BitVec.ofNat 64 r)]
      if !sx && s + 1 = r then return [.bini .shl (xz d) (xz n) (BitVec.ofNat 64 (31 - s)), .ext 32 false (xz d) (xz d)]
      none
    if r = 0 && (s = 7 || s = 15 || s = 31) then return [.ext (s + 1) sx (xz d) (xz n)]
    if s = 63 && r = 0 then return [.mov (xz d) (xz n)]
    if s = 63 then return [.bini (if sx then .sar else .shr) (xz d) (xz n) (BitVec.ofNat 64 r)]
    if !sx && s + 1 = r then return [.bini .shl (xz d) (xz n) (BitVec.ofNat 64 (63 - s))]
    -- the bits from r to s on
    if r ≤ s then return [.bini .shl (xz d) (xz n) (BitVec.ofNat 64 (63 - s)), .bini (if sx then .sar else .shr) (xz d) (xz d) (BitVec.ofNat 64 (63 - s + r))]
    none
  -- madd, msub, umulh, smulh
  if wide && bits v 24 7 = 0x1b then
    let a := bits v 10 5
    if n = 31 || m = 31 then none
    if bits v 21 3 = 0 then
      let sub := bits v 15 1 = 1
      if a = 31 && sub then none
      if a = 31 then return [.bin .mul (xz d) (xz n) (xz m)]
      return [.bin .mul 32 (xz n) (xz m), .bin (if sub then .sub else .add) (xz d) (xz a) 32]
    if bits v 21 3 = 6 && a = 31 && bits v 15 1 = 0 then return [.bin .mulhu (xz d) (xz n) (xz m)]
    if bits v 21 3 = 2 && a = 31 && bits v 15 1 = 0 then return [.bin .mulhs (xz d) (xz n) (xz m)]
    none
  -- udiv, sdiv: by 0 the answer is 0; lslv, lsrv, asrv: the count modulo 64
  if wide && bits v 21 10 = 0xd6 && n ≠ 31 && m ≠ 31 then
    match bits v 10 6 with
    | 2 => return [.bin .udiv (xz d) (xz n) (xz m)]
    | 3 => return [.bin .sdiv (xz d) (xz n) (xz m)]
    | 8 => return [.bin .shl (xz d) (xz n) (xz m)]
    | 9 => return [.bin .shr (xz d) (xz n) (xz m)]
    | 10 => return [.bin .sar (xz d) (xz n) (xz m)]
    | _ => none
  -- mov of 32 bits
  if !wide && v / 2 ^ 21 = 0x2a000000 / 2 ^ 21 && n = 31 && bits v 10 6 = 0 && m ≠ 31 then return [.ext 32 false (xz d) (xz m)]
  -- cset
  if wide && bits v 21 10 = 0xd4 && bits v 10 2 = 1 && n = 31 && m = 31 then
    let c := bits v 12 4
    return [.cset (← conds[if c % 2 = 0 then c + 1 else c - 1]?) (xz d)]
  -- loads and stores of one register: 1, 2, 4, 8 bytes
  if bits v 27 3 = 7 && bits v 26 1 = 0 then
    let w := 2 ^ bits v 30 2
    let op := bits v 22 2
    -- 0 a store, 1 a load with zeros, 2 with the sign to 64 bits
    if op = 3 || op = 2 && w = 8 then none
    let mv (a : Addr) : List Ins := if op = 0 then zero d ++ [.store w a (xz d)] else [.load w (op = 2) (xz d) a]
    if bits v 24 2 = 1 then return mv { base := xs n, index := none, disp := BitVec.ofNat 64 (bits v 10 12 * w) }
    if bits v 24 2 = 0 && bits v 21 1 = 0 then
      let o := BitVec.ofInt 64 (sbits v 12 9)
      match bits v 10 2 with
      | 0 => return mv { base := xs n, index := none, disp := o }
      | 1 => if d = n then none else return mv { base := xs n, index := none, disp := 0 } ++ [.bini .add (xs n) (xs n) o]
      | 3 => if d = n then none else return .bini .sub (xs n) (xs n) (-o) :: mv { base := xs n, index := none, disp := 0 }
      | _ => none
    -- [n, m] and [n, m, lsl k]
    if bits v 24 2 = 0 && bits v 21 1 = 1 && bits v 10 2 = 2 && bits v 13 3 = 3 && m ≠ 31 then
      return mv { base := xs n, index := some (xz m, if bits v 12 1 = 1 then w else 1), disp := 0 }
    none
  -- stp, ldp of 8 bytes: after, at, before
  if bits v 25 7 = 0x54 then
    let e := bits v 10 5
    let o := BitVec.ofInt 64 (sbits v 15 7 * 8)
    if d = 31 || e = 31 then none
    let two (o : W) : List Ins := if bits v 22 1 = 0 then
        [.store 8 { base := xs n, index := none, disp := o } (xz d), .store 8 { base := xs n, index := none, disp := o + 8 } (xz e)]
      else [.load 8 false (xz d) { base := xs n, index := none, disp := o }, .load 8 false (xz e) { base := xs n, index := none, disp := o + 8 }]
    if n = d || n = e then none
    match bits v 23 2 with
    | 1 => return two 0 ++ [.bini .add (xs n) (xs n) o]
    | 2 => return two o
    | 3 => return .bini .sub (xs n) (xs n) (-o) :: two 0
    | _ => none
  none

/-- What is written as it is around a `guard` and told by `count` (see `guardStep` in `X86.lean`): the step, what stands before `par`, the end of a guard, and what
is kept of the memory of the heap. -/
def counts : List (List (Nat × Nat)) := [
  words "50d03bd5100640f9110240f9310600f1110200f965000054110640f9910000b5111e40f9ff6331eb82000054LLLLLLLLc80b80d2TTTTTTTT",
  words "50d03bd5100640f911d641f9100640f9100211aad01900b5",
  words "50d03bd5100640f9110240f9f00340f9100240f93102108bf00340f9110200f951d03bd5300600f9",
  words "50d03bd5100640f9114240f9f00340f9114200f9"]
/-- `guardLand`: where a computation that is stopped goes on. -/
def land : List (Nat × Nat) := words "310080d249d03bd52a0540f94b0140f9600080d2eb00f8b7800080d24c1d40f9ff632ceb6300005431024092200600915d3141a99f010091596942a95c1940f9535144a9555945a9576146a95f0500f9\
  7f0100f16ba19f9aea0741f84c0140f98c010b8b4c0100f92a0500f9"
/-- A copy, as `rep movsb` of x86-64, 8 bytes at a time where that comes to the same: x16 bytes from x2 on go to x3 on, by way of x17. The last word, which is
an instruction by itself, makes x17 0. -/
def copy : List (Nat × Nat) := words "710002cb31fe43d3f10000b411fe43d3b10000b4518440f8718400f8102200d1fbffff17b00000b45114403871140038100600d1fcffff17110080d2"

/-- Does the step leave x27 as it is? It holds where the arguments of the program lie, from the start on. -/
def keeps : Ins → Bool
  | .mov d _ | .imm d _ | .load _ _ d _ | .bin _ d _ _ | .bini _ d _ _ | .ext _ _ d _ | .cset _ d | .args d => d ≠ 31
  | .nop | .svc | .brk | .back | .gor _ | .jmp _ | .go _ | .jca .. | .jz .. | .flag .. | .flagi .. | .store .. => true
  | _ => false

/-- The step that stands at p (the file is loaded at base, its bytes are b), and where the next one stands. -/
def decode (b : ByteArray) (base : Nat) (p : Nat) : Option (Ins × Nat) := do
  let q := p / 4 * 4
  if q < base then none
  let get (q : Nat) : Option Nat := do
    let i := q - base
    return (← b[i]?).toNat + (← b[i + 1]?).toNat * 256 + (← b[i + 2]?).toNat * 65536 + (← b[i + 3]?).toNat * 16777216
  let v ← get q
  if p = q then
    -- str x30, [sp, #-16]!; add sp, sp, #16; movz x16, #; movk x16, #, lsl 16; ldr x16, [x16]; cbz x16, 1f; br x16; 1:
    if v = 0xf81f0ffe && fits get q [(0xffffffff, 0xf81f0ffe), (0xffffffff, 0x910043ff), (0xffe0001f, 0xd2800010), (0xffe0001f, 0xf2a00010), (0xffffffff, 0xf9400210),
        (0xffffffff, 0xb4000050), (0xffffffff, 0xd61f0200)] then
      return (.slot 16 (BitVec.ofNat 64 (bits (← get (q + 8)) 5 16 + 65536 * bits (← get (q + 12)) 5 16)), q + 28)
    for ws in counts do if fits get q ws then return (.count, q + 4 * ws.length)
    if fits get q land then return (.land, q + 4 * land.length)
    if fits get q copy then return (.movs, q + 4 * (copy.length - 1))
    for (ws, more, k) in pieces.getD (v % 256) [] do
      if fits get q ws && fits get (q + 4 * ws.length) more then return (.piece k, q + 4 * ws.length)
    -- mrs d, tpidr_el0; ldr d, [d, o]
    if v / 32 = 0xd53bd040 / 32 then
      let u ← get (q + 4)
      let d := bits v 0 5
      if d ≠ 27 && bits u 22 10 = 0x3e5 && bits u 0 5 = d && bits u 5 5 = d then return (.fsload (xz d) (BitVec.ofNat 64 (bits u 10 12 * 8)), q + 8)
      none
    -- a number: movz or movn, and the movk after it to the same register
    if bits v 0 5 ≠ 27 && bits v 31 1 = 1 && bits v 23 6 = 0x25 && (bits v 29 2 = 2 || bits v 29 2 = 0) then
      let w := bits v 5 16 * 2 ^ (16 * bits v 21 2)
      let mut x := if bits v 29 2 = 2 then w else 2 ^ 64 - 1 - w
      let mut q := q + 4
      for _ in [0, 1, 2] do
        if let some u := get q then
          if bits u 23 9 = 0x1e5 && bits u 0 5 = bits v 0 5 then
            let i := 16 * bits u 21 2
            x := x - bits x i 16 * 2 ^ i + bits u 5 16 * 2 ^ i
            q := q + 4
          else break
      return (.imm (xz (bits v 0 5)) (BitVec.ofNat 64 x), q)
  let ms ← word q v
  if !ms.all keeps then none
  let i := p - q
  return (← ms[i]?, if i + 1 < ms.length then p + 1 else q + 4)

end Ki.Code.Arm
