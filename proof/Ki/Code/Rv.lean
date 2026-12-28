import Ki.Code.X86
/-!
RISC-V (rv64ima): what its words mean. This file is to be read, after `X86.lean` and `Arm.lean`: the machine is the one that is told there, and `word`
says which of its small steps a word of 4 bytes is made of. The first of them stands at the address p of the word, the next at p + 1, and so on.
After the last the machine is at p + 4.

The registers: a0 to a7 are 0, 3, 6, 7, 8, 9, 10, 12, as where kic keeps the same on x86-64; sp 4, s0 5, s8 13, s9 14, s11 15, t0 1, t1 2,
s2 to s7 16 to 21, ra 22, the others from 23 on; 11 (where AArch64 has the number of a call of the system) and 32 are registers of this file, for
what a word needs on its way. s10 holds where the arguments of the program lie, from the start on, and is never written. tp holds where the
block of the thread lies; what a program does with it is one of the loads from there.

Two things are taken as they stand in the file, not from the memory: the word of 8 bytes that `auipc t0, 0; ld d, 12(t0); j 12` reads, for it lies
between the instructions, and those are not written either.
-/
namespace Ki.Code.Rv

def regs : Array Reg := #[32, 22, 4, 30, 30, 1, 2, 23, 5, 24, 0, 3, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21, 13, 14, 31, 15, 25, 26, 27, 28]
def x (n : Nat) : Reg := regs.getD n 32
/-- To read register n, where 0 stands for 0. -/
def zero (n : Nat) : List Ins := if n = 0 then [.imm 32 0] else []

def bits (v i n : Nat) : Nat := v / 2 ^ i % 2 ^ n
/-- A number of n bits, with its sign. -/
def signed (b n : Nat) : Int := if b < 2 ^ (n - 1) then b else (b : Int) - 2 ^ n
def goes (p : Nat) (d : Int) : Option Nat := let t := (p : Int) + d; if t < 0 then none else some t.toNat

/-- The numbers in a word: of 12 bits (I), of a store (S), of a branch (B), of a jump (J), the high 20 bits (U). -/
def immI (v : Nat) : Int := signed (bits v 20 12) 12
def immS (v : Nat) : Int := signed (bits v 25 7 * 32 + bits v 7 5) 12
def immB (v : Nat) : Int := signed (bits v 31 1 * 4096 + bits v 7 1 * 2048 + bits v 25 6 * 32 + bits v 8 4 * 2) 13
def immJ (v : Nat) : Int := signed (bits v 31 1 * 1048576 + bits v 12 8 * 4096 + bits v 20 1 * 2048 + bits v 21 10 * 2) 21
def immU (v : Nat) : Int := signed (bits v 12 20) 20 * 4096

/-- The words of which a part differs from place to place (`wordsOf`). -/
def letters : List (Char × Nat × Nat) := [
  -- the line that a stop tells: lui a0, and ebreak; auipc t1; addi t1, t1; jal zero; jalr zero, t1
  ('L', 0xfff, 0x537), ('T', 0xffffffff, 0x100073), ('A', 0xfff, 0x317), ('C', 0xfffff, 0x30313), ('J', 0xfff, 0x6f), ('K', 0xfffff, 0x30067)]
def words : String → List (Nat × Nat) := wordsOf letters
/-- The pieces of `ops` for this machine. -/
def pieces : Array (List (List (Nat × Nat) × List (Nat × Nat) × Nat)) := wordPieces letters (floats.length + arms.length) ops.length

/-- What the word v at p does. -/
def word (p v : Nat) : Option (List Ins) := do
  let op := bits v 0 7
  let d := bits v 7 5; let f := bits v 12 3; let n := bits v 15 5; let m := bits v 20 5; let g := bits v 25 7
  let i := BitVec.ofInt 64 (immI v)
  if v = 0x73 then return [.mov 11 12, .svc]
  if v = 0x100073 then return [.mov 11 12, .brk]
  if v = 0x8067 then return [.back]
  -- fence: the order of what the threads see, of which nothing is said here
  if op = 0x0f && f = 0 then return [.nop]
  -- tp: the block of the thread
  if op = 0x03 && f = 3 && n = 4 && d ≠ 0 && d ≠ 4 then return [.fsload (x d) i]
  if d = 4 && op ≠ 0x23 && op ≠ 0x63 then none
  if op = 0x13 || op = 0x03 || op = 0x67 || op = 0x1b then if n = 4 then none
  if op = 0x33 || op = 0x3b || op = 0x23 || op = 0x63 then if n = 4 || m = 4 then none
  match op with
  -- lui, auipc
  | 0x37 => if d = 0 then none else return [.imm (x d) (BitVec.ofInt 64 (immU v))]
  | 0x17 => if d = 0 then none else return [.imm (x d) (BitVec.ofInt 64 (p + immU v))]
  -- jal, jalr
  | 0x6f =>
    let t ← goes p (immJ v)
    if d = 0 then return [.jmp t]
    if d = 1 then return [.imm 22 (BitVec.ofNat 64 (p + 4)), .go t]
    none
  | 0x67 => if f = 0 && d = 1 && n ≠ 0 then return [if immI v = 0 then .mov 32 (x n) else .bini .add 32 (x n) i, .imm 22 (BitVec.ofNat 64 (p + 4)), .gor 32] else none
  -- the branches
  | 0x63 =>
    let t ← goes p (immB v)
    if m = 0 && n ≠ 0 then
      match f with
      | 0 => return [.jz true (x n) t]
      | 1 => return [.jz false (x n) t]
      | 4 => return [.flagi .logic (x n) 0, .jca .lt t]
      | 5 => return [.flagi .logic (x n) 0, .jca .ge t]
      | _ => none
    if n = 0 && m = 0 then none
    let c : Ca ← match f with | 0 => some .eq | 1 => some .ne | 4 => some .lt | 5 => some .ge | 6 => some .lo | 7 => some .hs | _ => none
    return zero n ++ [.flag .sub (x n) (x m), .jca c t]
  -- loads, stores
  | 0x03 =>
    if d = 0 || n = 0 || f = 7 then none
    return [.load (2 ^ (f % 4)) (f < 3) (x d) { base := x n, index := none, disp := i }]
  | 0x23 => if n = 0 || 3 < f then none else return zero m ++ [.store (2 ^ f) { base := x n, index := none, disp := BitVec.ofInt 64 (immS v) } (x m)]
  -- with a number
  | 0x13 =>
    if d = 0 then return [.nop]
    if n = 0 then if f = 0 then return [.imm (x d) i] else none
    let k := bits v 20 6; let top := bits v 26 6
    match f with
    | 0 => return if immI v = 0 then [.mov (x d) (x n)] else if immI v < 0 then [.bini .sub (x d) (x n) (-i)] else [.bini .add (x d) (x n) i]
    | 1 => if top = 0 then return if k = 0 then [.mov (x d) (x n)] else [.bini .shl (x d) (x n) (BitVec.ofNat 64 k)] else none
    | 2 => return [if immI v = 0 then .flagi .logic (x n) 0 else .flagi .sub (x n) i, .cset .lt (x d)]
    -- less than 1 is 0
    | 3 => return if immI v = 1 then [.flagi .logic (x n) 0, .cset .eq (x d)] else [.flagi .sub (x n) i, .cset .lo (x d)]
    | 4 => return [.bini .xor (x d) (x n) i]
    | 5 => if top = 0 then return [.bini .shr (x d) (x n) (BitVec.ofNat 64 k)] else if top = 16 then return [.bini .sar (x d) (x n) (BitVec.ofNat 64 k)] else none
    | 6 => return [.bini .or (x d) (x n) i]
    | 7 => return [.bini .and (x d) (x n) i]
    | _ => none
  -- of 32 bits, with a number
  | 0x1b =>
    if d = 0 || n = 0 then none
    let k := BitVec.ofNat 64 m
    if f = 0 then return if immI v = 0 then [.ext 32 true (x d) (x n)] else [.bini .add (x d) (x n) i, .ext 32 true (x d) (x d)]
    if f = 1 && g = 0 then return [.bini .shl (x d) (x n) k, .ext 32 true (x d) (x d)]
    if f = 5 && g = 0 then return [.ext 32 false (x d) (x n), .bini .shr (x d) (x d) k, .ext 32 true (x d) (x d)]
    if f = 5 && g = 32 then return [.ext 32 true (x d) (x n), .bini .sar (x d) (x d) k]
    none
  -- of registers
  | 0x33 =>
    if d = 0 || n = 0 && m = 0 then none
    let two (o : Bin) : Option (List Ins) := some (zero n ++ zero m ++ [.bin o (x d) (x n) (x m)])
    match g, f with
    | 0, 0 => two .add
    | 32, 0 => two .sub
    | 0, 1 => two .shl
    | 0, 2 => return zero n ++ zero m ++ [.flag .sub (x n) (x m), .cset .lt (x d)]
    | 0, 3 => return if n = 0 then [.flagi .logic (x m) 0, .cset .ne (x d)] else zero m ++ [.flag .sub (x n) (x m), .cset .lo (x d)]
    | 0, 4 => two .xor
    | 0, 5 => two .shr
    | 32, 5 => two .sar
    | 0, 6 => two .or
    | 0, 7 => two .and
    | 1, 0 => two .mul
    | 1, 1 => two .mulhs
    | 1, 3 => two .mulhu
    -- by 0 the quotient is all ones here
    | 1, 4 => two .sdivm
    | 1, 5 => two .udivm
    -- the rest: what is left of the first; by 0 all of it
    | 1, 6 => if n = 0 || m = 0 then none else return [.bin .sdiv 32 (x n) (x m), .bin .mul 32 32 (x m), .bin .sub (x d) (x n) 32]
    | 1, 7 => if n = 0 || m = 0 then none else return [.bin .udiv 32 (x n) (x m), .bin .mul 32 32 (x m), .bin .sub (x d) (x n) 32]
    | _, _ => none
  | 0x3b =>
    if d = 0 || n = 0 || m = 0 || f ≠ 0 then none
    let o : Bin ← if g = 0 then some .add else if g = 32 then some .sub else if g = 1 then some .mul else none
    return [.bin o (x d) (x n) (x m), .ext 32 true (x d) (x d)]
  | _ => none

/-- What is written as it is around a `guard` and told by `count` (see `guardStep` in `X86.lean`): the step, what stands before `par`, the end of a guard, and what
is kept of the memory of the heap. -/
def counts : List (List (Nat × Nat)) := [
  words "8332820003b302001303f3ff23b062006356030003b382006316030003b3820363786100LLLLLLLL9308e005TTTTTTTT",
  words "8332820003b3823683b28200b3e26200638402006f00c024",
  words "8332820003b302008332010083b2020033035300833201001301010123b0620023345200",
  words "8332820003b302088332010023b06208"]
/-- `guardLand`: where a computation that is stopped goes on. -/
def land : List (Nat × Nat) := words "370500108332820003b302009353c50193f3130013053000634a03001305400003be82036364c1011385130003b4020103b1820103bc020283bc820283bd020303b9020483b9820403ba020583ba8205\
  03bb020683bb820623b402006354030013030000833201001301010183b30200b383630023b0720023345200"
/-- A copy, as `rep movsb` of x86-64, 8 bytes at a time where that comes to the same: t0 bytes from a2 on go to a3 on, by way of t1. The last word, which is
an instruction by itself, makes t1 0. -/
def copy : List (Nat × Nat) := words "3363d600137373006312030213d33200630e03000333060023b066001306860093868600938282ff6ff05ffe638e0200034306002380660013061600938616009382f2ff6ff09ffe13030000"

/-- Does the step leave s10 as it is? It holds where the arguments of the program lie, from the start on. -/
def keeps : Ins → Bool
  | .mov d _ | .imm d _ | .load _ _ d _ | .fsload d _ | .bin _ d _ _ | .bini _ d _ _ | .ext _ _ d _ | .cset _ d | .args d => d ≠ 31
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
  let op := bits v 0 7; let d := bits v 7 5
  if p = q then
    -- addi sp, sp, -48; sd ra, 0(sp); addi sp, sp, 48; lui t0, hi; ld t0, lo(t0); beqz t0, 1f; jr t0; 1:
    if v = 0xfd010113 && fits get q [(0xffffffff, 0xfd010113), (0xffffffff, 0x00113023), (0xffffffff, 0x03010113), (0xfff, 0x2b7), (0xfffff, 0x2b283),
        (0xffffffff, 0x00028463), (0xffffffff, 0x00028067)] then
      return (.slot 48 (BitVec.ofInt 64 (signed (bits (← get (q + 12)) 12 20 * 4096) 32 + signed (bits (← get (q + 16)) 20 12) 12)), q + 28)
    for ws in counts do if fits get q ws then return (.count, q + 4 * ws.length)
    if fits get q land then return (.land, q + 4 * land.length)
    if fits get q copy then return (.movs, q + 4 * (copy.length - 1))
    for (ws, more, k) in pieces.getD (v % 256) [] do
      if fits get q ws && fits get (q + 4 * ws.length) more then return (.piece k, q + 4 * ws.length)
    -- mv d, s10; ld d, o(s10)
    if v = 0xd0013 + d * 128 && d ≠ 0 && d ≠ 4 && d ≠ 26 then return (.args (x d), q + 4)
    -- mv d, tp; ld d, o(d)
    if v = 0x20013 + d * 128 && d ≠ 0 && d ≠ 4 && d ≠ 26 then
      let u ← get (q + 4)
      if bits u 0 7 = 0x03 && bits u 12 3 = 3 && bits u 7 5 = d && bits u 15 5 = d then return (.fsload (x d) (BitVec.ofInt 64 (immI u)), q + 8)
      none
  -- an address: auipc d; addi d, d, o
  if p = q && op = 0x17 && d ≠ 0 && d ≠ 4 && d ≠ 26 then
    if let some u := get (q + 4) then
      if bits u 0 7 = 0x13 && bits u 12 3 = 0 && bits u 7 5 = d && bits u 15 5 = d then
        return (.imm (x d) (BitVec.ofInt 64 (q + immU v + immI u)), q + 8)
  -- a number: lui d; addi d, d, o
  if p = q && op = 0x37 && d ≠ 0 && d ≠ 4 && d ≠ 26 then
    if let some u := get (q + 4) then
      if bits u 0 7 = 0x13 && bits u 12 3 = 0 && bits u 7 5 = d && bits u 15 5 = d then
        return (.imm (x d) (BitVec.ofInt 64 (immU v + immI u)), q + 8)
  -- a call of what lies far, or a jump there: auipc r; jalr d, o(r)
  if op = 0x17 && (d = 1 || d = 6) then
    let u ← get (q + 4)
    if bits u 0 7 = 0x67 && bits u 12 3 = 0 && bits u 15 5 = d && (bits u 7 5 = 1 && d = 1 || bits u 7 5 = 0 && d = 6) then
      let far := BitVec.ofInt 64 (q + immU v)
      let t ← goes q (immU v + immI u)
      if p = q then return (.imm (x d) (if d = 1 then BitVec.ofNat 64 (q + 8) else far), q + 1)
      if p = q + 1 then return (if d = 1 then .go t else .jmp t, q + 8)
      none
  -- a word of 8 bytes that lies in the code: auipc t0, 0; ld d, 12(t0); j 12
  if v = 0x297 then
    if let (some u, some j) := (get (q + 4), get (q + 8)) then
      let r := bits u 7 5
      if bits u 0 7 = 0x03 && bits u 12 3 = 3 && bits u 15 5 = 5 && immI u = 12 && j = 0x00c0006f && r ≠ 0 && r ≠ 4 && r ≠ 26 then
        let lo ← get (q + 12); let hi ← get (q + 16)
        if p = q then return (.imm 1 (BitVec.ofNat 64 q), q + 1)
        if p = q + 1 then return (.imm (x r) (BitVec.ofNat 64 (lo + hi * 4294967296)), q + 20)
        none
  -- ld d, o(s10); add d, a, s10
  if op = 0x03 && bits v 12 3 = 3 && bits v 15 5 = 26 && d ≠ 0 && d ≠ 4 && d ≠ 26 then
    if p = q then return (.args 32, q + 1)
    if p = q + 1 then return (.load 8 false (x d) { base := 32, index := none, disp := BitVec.ofInt 64 (immI v) }, q + 4)
    none
  if op = 0x33 && bits v 12 3 = 0 && bits v 25 7 = 0 && bits v 15 5 = 26 && d ≠ 0 && d ≠ 4 && d ≠ 26 then
    let m := bits v 20 5
    if m = 0 || m = 26 then none
    if p = q then return (.args 32, q + 1)
    if p = q + 1 then return (.bin .add (x d) (x m) 32, q + 4)
    none
  let ms ← word q v
  if !ms.all keeps then none
  let i := p - q
  return (← ms[i]?, if i + 1 < ms.length then p + 1 else q + 4)

end Ki.Code.Rv
