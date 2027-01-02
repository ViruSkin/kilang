import Ki.Code.Low
import Std.Data.HashMap
import Std.Data.HashSet
/-!
The checker of the machine code. It goes through a function of `Low` and through its machine code side by side, with terms in place of
values: `Sym` is a state of the processor told in terms, `walk` follows an expression. The machine is moved only as far as the
expression asks for: up to the next jump on a condition, call, or use of memory that is not the frame.

Where the two ways of an `ite` meet again, what differs gets a new name (`merge`). A loop is followed once, with new names for its
variables. The places guessed (where ways meet, which slot holds which variable of a loop) need no trust: a wrong guess is refused.
Nothing in this file is to be trusted: `Ki.Code.Checked` shows that what `checkCode` takes is right.
-/
namespace Ki.Code

/-- `sym n t`: the value named n; it is a number of type t as `canon` gives it. `cc`: 1 if the condition holds of the flags of the
operation on a and b, else 0. `ext t a` is `t.canon a`. -/
inductive Tm where
  | sym (n : Nat) (t : IntTy)
  | lit (w : W)
  | bin (o : Bin) (a b : Tm)
  | cc (c : Cc) (k : Fk) (a b : Tm)
  | ext (t : IntTy) (a : Tm)
  deriving Repr, DecidableEq, Inhabited, Hashable

abbrev Names := Nat → W

def Tm.eval (ρ : Names) : Tm → W
  | .sym n _ => ρ n
  | .lit w => w
  | .bin o a b => o.run (a.eval ρ) (b.eval ρ)
  | .cc c k a b => if c.holds (k.flags (a.eval ρ) (b.eval ρ)) then 1 else 0
  | .ext t a => t.canon (a.eval ρ)

def tu64 : IntTy := ⟨63, false⟩
def tu8 : IntTy := ⟨7, false⟩
def truth : IntTy := ⟨0, false⟩

/-! ### What is known of values -/

/-- Each number of type a, as `canon` gives it, is one of type b too. -/
def _root_.Ki.IntTy.into (a b : IntTy) : Bool :=
  b.top == 63 || a == b ||
  (a.top < 63 && b.top < 63 && (if a.signed then b.signed && a.top ≤ b.top else if b.signed then a.top < b.top else a.top ≤ b.top))

/-- Each number of type a is one of type b. -/
def _root_.Ki.IntTy.fits (a b : IntTy) : Bool :=
  if a.signed then b.signed && a.top ≤ b.top else if b.signed then a.top < b.top else a.top ≤ b.top

/-- `canon a t`: a is a number of type t as `canon` gives it. `divs a b`: a can be divided by b, with signs. -/
inductive Fact where
  | canon (a : Tm) (t : IntTy)
  | nz (a : Tm)
  | divs (a b : Tm)
  deriving Repr, DecidableEq, Inhabited

/-- The types of Ki: of 64, 32, 16, 8 bits and one. -/
def _root_.Ki.IntTy.fine (t : IntTy) : Bool := t.top == 63 || t.top == 31 || t.top == 15 || t.top == 7 || t.top == 0

def canonT (F : List Fact) (t : IntTy) : Tm → Bool
  | .sym n u => u.into t || t.top == 63 || F.contains (.canon (.sym n u) t)
  | .lit w => t.canon w == w
  | .cc c k a b => t.top == 63 || (t.top < 63 && (t.top ≥ 1 || !t.signed)) || F.contains (.canon (.cc c k a b) t)
  | .ext u a => t.top == 63 || u.into t || F.contains (.canon (.ext u a) t)
  | .bin o a b => t.top == 63 || F.contains (.canon (.bin o a b) t) ||
      (match o with
      | .and => canonT F t a && canonT F t b
      | .or | .xor => canonT F t a && canonT F t b
      | .shr | .udiv => !t.signed && canonT F t a
      | .sar => canonT F t a
      | _ => false)

/-! ### Making terms -/

def swapped (a b : Tm) : Bool := decide (hash b < hash a)

def mkExt (F : List Fact) (t : IntTy) (a : Tm) : Tm :=
  if canonT F t a then a else
  match a with
  | .lit w => .lit (t.canon w)
  | .ext u x => if u.top < 63 && t.top ≤ u.top then .ext t x else .ext t a
  | .bin .ins8 _ x => if t = tu8 then (if canonT F t x then x else .ext t x) else .ext t a
  | _ => .ext t a

def sumT (a b : Tm) : Tm := if swapped a b then .bin .add b a else .bin .add a b

/-- A sum: the number in it comes last. -/
def mkAdd (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit y => .lit (x + y)
  | .bin .add x (.lit c), .lit d => if c + d = 0 then x else .bin .add x (.lit (c + d))
  | a, .lit d => if d = 0 then a else .bin .add a (.lit d)
  | .lit d, .bin .add x (.lit c) => if c + d = 0 then x else .bin .add x (.lit (c + d))
  | .lit d, b => if d = 0 then b else .bin .add b (.lit d)
  | .bin .add x (.lit c), .bin .add y (.lit d) => if c + d = 0 then sumT x y else .bin .add (sumT x y) (.lit (c + d))
  | .bin .add x (.lit c), b => .bin .add (sumT x b) (.lit c)
  | a, .bin .add y (.lit d) => .bin .add (sumT a y) (.lit d)
  | a, b => sumT a b

def mkMinus (a b : Tm) : Tm := match b with | .lit d => mkAdd a (.lit (-d)) | b => .bin .sub a b

/-- Is the shift by c of a number of type u blind to what lies above it? -/
def mkShl (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit c => .lit (Bin.run .shl x c)
  | .ext u x, .lit c => if 64 ≤ c.toNat + u.bits && c.toNat < 64 then .bin .shl x (.lit c) else .bin .shl a b
  | a, b => .bin .shl a b

/-- d times a: by a power of 2 that is a shift. -/
def mkTimes (a : Tm) (d : W) : Tm :=
  if d = 1 then a else if d = 1#64 <<< d.toNat.log2 ∧ d.toNat.log2 < 64 then mkShl a (.lit (BitVec.ofNat 64 d.toNat.log2)) else .bin .mul a (.lit d)

def mkMul (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit y => .lit (x * y)
  | a, .lit d => mkTimes a d
  | .lit d, b => mkTimes b d
  | a, b => if swapped a b then .bin .mul b a else .bin .mul a b

def mkAnd (F : List Fact) (a b : Tm) : Tm :=
  if a = b then a else
  match a, b with
  | .lit x, .lit y => .lit (x &&& y)
  | a, .lit d => if d = 0xff then mkExt F ⟨7, false⟩ a else if d = 0xffff then mkExt F ⟨15, false⟩ a
      else if d = 0xffffffff then mkExt F ⟨31, false⟩ a else .bin .and a (.lit d)
  | .lit d, b => if d = 0xff then mkExt F ⟨7, false⟩ b else if d = 0xffff then mkExt F ⟨15, false⟩ b
      else if d = 0xffffffff then mkExt F ⟨31, false⟩ b else .bin .and b (.lit d)
  | a, b => if swapped a b then .bin .and b a else .bin .and a b

/-- The type whose numbers are the low 64 - c bits. -/
def low (c : W) (signed : Bool) : Option IntTy :=
  if c = 56 then some ⟨7, signed⟩ else if c = 48 then some ⟨15, signed⟩ else if c = 32 then some ⟨31, signed⟩ else none

def mkShr (F : List Fact) (o : Bin) (signed : Bool) (a b : Tm) : Tm :=
  match a, b with
  -- the low bits of y were made 0 already
  | .bin .shl (.bin .shr y (.lit e)) (.lit c), .lit d =>
    if o = .shr ∧ c = d ∧ e = d then .bin .shr y (.lit d) else
    if c = d then match low c signed with | some t => mkExt F t (.bin .shr y (.lit e)) | none => .bin o a b else .bin o a b
  | .bin .shl x (.lit c), .lit d =>
    if c = d then match low c signed with | some t => mkExt F t x | none => .bin o a b else .bin o a b
  | .lit x, .lit c => .lit (o.run x c)
  | a, b => .bin o a b

def Cc.neg : Cc → Cc
  | .o => .no | .no => .o | .b => .ae | .ae => .b | .e => .ne | .ne => .e | .be => .a | .a => .be
  | .s => .ns | .ns => .s | .l => .ge | .ge => .l | .le => .g | .g => .le

/-- Is the word known not to be 0? -/
def nzT (F : List Fact) (a : Tm) : Bool := match a with | .lit w => w != 0 | a => F.any fun f => f == .nz a || (match f with | .divs _ b => b == a | _ => false)

def mkXor (a b : Tm) : Tm :=
  match a, b with
  -- 0 and 1 changed for each other
  | .cc c k x y, .lit w => if w = 1 then .cc c.neg k x y else .bin .xor a b
  | a, b => if swapped a b then .bin .xor b a else .bin .xor a b

def mkBin (F : List Fact) (o : Bin) (a b : Tm) : Tm :=
  match o with
  | .add => mkAdd a b
  | .sub => mkMinus a b
  | .mul => mkMul a b
  | .and => mkAnd F a b
  | .shl => mkShl a b
  | .shr => mkShr F .shr false a b
  | .sar => mkShr F .sar true a b
  | .or => if swapped a b then .bin .or b a else .bin .or a b
  | .xor => mkXor a b
  | .udivm => .bin (if nzT F b then .udiv else .udivm) a b
  | .sdivm => .bin (if nzT F b then .sdiv else .sdivm) a b
  | .mulhu => if swapped a b then .bin .mulhu b a else .bin .mulhu a b
  | .mulhs => if swapped a b then .bin .mulhs b a else .bin .mulhs a b
  | o => .bin o a b

def mkLogic0 (c : Cc) (a : Tm) : Tm :=
  match c, a with
  | .ne, .cc c' k' x y => .cc c' k' x y
  | .e, .cc c' k' x y => .cc c'.neg k' x y
  -- a difference is 0 where the two are the same
  | .e, .bin .sub x y => .cc .e .sub x y
  | .ne, .bin .sub x y => .cc .ne .sub x y
  | .e, .bin .add x (.lit d) => .cc .e .sub x (.lit (-d))
  | .ne, .bin .add x (.lit d) => .cc .ne .sub x (.lit (-d))
  | c, a => .cc c .logic a (.lit 0)

/-- What is taken from 0 is 0 where it is 0 itself. -/
def mkLogic (c : Cc) (a : Tm) : Tm :=
  match a with
  | .bin .sub x y => if x = .lit 0 ∧ (c = .e ∨ c = .ne) then mkLogic0 c y else mkLogic0 c (.bin .sub x y)
  | a => mkLogic0 c a

def mkSum (c : Cc) (a b : Tm) : Tm := if swapped a b then .cc c .add b a else .cc c .add a b

/-- A term and the number in it. -/
def Tm.split : Tm → Tm × W
  | .bin .add p (.lit c) => (p, c)
  | .lit c => (.lit 0, c)
  | p => (p, 0)

/-- What was added to b to make a. -/
def sumOf (a b : Tm) : Option Tm :=
  let (p, c) := a.split
  let (q, d) := b.split
  if p = q then some (.lit (c - d)) else
  match a with
  | .bin .add _ _ =>
    if q = .lit 0 then some (mkAdd p (.lit (c - d))) else
    match p with
    | .bin .add u v => if u = q then some (mkAdd v (.lit (c - d))) else if v = q then some (mkAdd u (.lit (c - d))) else none
    | _ => none
  | _ => none

/-- A machine without flags asks whether a sum, or a difference, with signs is too large so: is it less than the first of the two just
where the second is less than 0 (or, of a difference, more than 0)? The two are told. -/
def over (a b : Tm) : Option (Fk × Tm × Tm) :=
  match a, b with
  | .cc .l .logic q _, .cc .l .sub u v => if u = mkAdd v q then some (.add, v, q) else none
  | .cc .g .logic q _, .cc .l .sub u v => if u = mkMinus v q then some (.sub, v, q) else none
  | .cc .g .logic q _, .cc .l .logic v _ => if v = mkMinus (.lit 0) q then some (.sub, .lit 0, q) else none
  | _, _ => none

/-- 0 against a, said of a against 0. -/
def Cc.zero : Cc → Option Cc
  | .b => some .ne | .ae => some .e | .l => some .g | .ge => some .le | .e => some .e | .ne => some .ne | _ => none
/-- The same of the two the other way round. -/
def Cc.turn : Cc → Option Cc
  | .a => some .b | .be => some .ae | .g => some .l | .le => some .ge | _ => none

/-- Is a the same as b (c is e), or not (ne)? A number on both sides is taken together. -/
def mkEq (c : Cc) (a b : Tm) : Tm :=
  match b with
  | .lit d => let (p, x) := a.split; if d - x = 0 then mkLogic c p else .cc c .sub p (.lit (d - x))
  -- 1 is the same as a condition where it holds
  | .cc c' k x y => if a = .lit 1 then .cc (if c = .e then c' else c'.neg) k x y else .cc c .sub a (.cc c' k x y)
  | b => .cc c .sub a b

/-- What is added to b to make a: a number that is neither 0 nor the least. -/
def stepOf (a b : Tm) : Option W :=
  let (p, c) := a.split
  let (q, d) := b.split
  if p = q ∧ c - d ≠ 0 ∧ c - d ≠ 0x8000000000000000 then some (c - d) else none

/-- Is b + k, with signs, less than b (c is l), or not (ge)? Where k is known that says whether the sum, or the difference, is too large. -/
def mkStep (c : Cc) (b : Tm) (k : W) : Tm :=
  if 0 < k.toInt then mkSum (if c = .l then .o else .no) b (.lit k)
  else if k = -1 then mkEq (if c = .l then .ne else .e) b (.lit 0x8000000000000000)
  else .cc (if c = .l then .no else .o) .sub b (.lit (-k))

def mkLess (c : Cc) (a b : Tm) : Tm :=
  match (if a = .lit 0 then c.zero else none) with
  | some d => mkLogic d b
  | none =>
    if c = .b ∨ c = .ae then (match sumOf a b with | some q => mkSum c b q | none => .cc c .sub a b)
    else if c = .e then (match over a b with | some (.add, p, q) => mkSum .no p q | some (.sub, p, q) => .cc .no .sub p q | _ => mkEq c a b)
    else if c = .ne then (match over a b with | some (.add, p, q) => mkSum .o p q | some (.sub, p, q) => .cc .o .sub p q | _ => mkEq c a b)
    -- 1 can be taken from all but the least
    else if c = .no ∧ b = .lit 1 then mkEq .ne a (.lit 0x8000000000000000)
    else if c = .o ∧ b = .lit 1 then mkEq .e a (.lit 0x8000000000000000)
    else if c = .l ∨ c = .ge then (match stepOf a b with | some k => mkStep c b k | none => .cc c .sub a b)
    else .cc c .sub a b

/-- A difference to 0 has the flags of the word itself. -/
def mkSub (c : Cc) (a b : Tm) : Tm :=
  if b = .lit 0 then mkLogic (match c with | .be => .e | .a => .ne | c => c) a else mkLess c a b

def mkCc (_F : List Fact) (c : Cc) (k : Fk) (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit y => .lit (if c.holds (k.flags x y) then 1 else 0)
  | a, b => match k with
    | .logic => mkLogic c a
    | .add => if c = .e ∨ c = .ne then mkLogic c (mkAdd a b) else mkSum c a b
    | .sub => match c.turn with | some d => mkSub d b a | none => mkSub c a b

/-- The condition of x86-64 that says the same of flags made by k. -/
def Ca.on : Ca → Fk → Option Cc
  | .eq, _ => some .e | .ne, _ => some .ne
  | .hs, .sub => some .ae | .hs, .add => some .b
  | .lo, .sub => some .b | .lo, .add => some .ae
  | .mi, _ => some .s | .pl, _ => some .ns
  | .vs, _ => some .o | .vc, _ => some .no
  | .hi, .sub => some .a | .ls, .sub => some .be
  | .ge, _ => some .ge | .lt, _ => some .l | .gt, _ => some .g | .le, _ => some .le
  | _, _ => none

/-- The condition c of the flags of a and b. -/
def mkCa (F : List Fact) (c : Ca) (k : Fk) (a b : Tm) : Option Tm := (c.on k).map fun c => mkCc F c k a b

/-- 1 if a is not 0, else 0. -/
def truthy (F : List Fact) (a : Tm) : Tm := mkCc F .ne .logic a (.lit 0)
def falsy (F : List Fact) (a : Tm) : Tm := mkCc F .e .logic a (.lit 0)

/-! ### The processor, in terms -/

/-- The type of what piece k gives. -/
def pieceTy (k : Nat) : IntTy := ⟨(pieceTop k).1, (pieceTop k).2⟩

/-- `n`: the names from n on are free. `frame`: words of 8 bytes in the stack, by their distance from where the stack pointer was at the
entry. `low`: down to there the stack is known to be there. What is not known is `none` or left out. -/
structure Sym where
  pc : Nat
  regs : List (Option Tm)
  fl : Option (Fk × Tm × Tm)
  frame : List (Int × Tm)
  low : Int
  n : Nat
  facts : List Fact
  /-- after `set`: the low byte of the register is that of the term; for the next instruction only -/
  byte : Option (Reg × Tm) := none
  deriving Inhabited, Repr

def Sym.reg (σ : Sym) (r : Reg) : Option Tm := (σ.regs[r.val]?).join
def Sym.set (σ : Sym) (r : Reg) (v : Option Tm) : Sym := { σ with regs := σ.regs.set r.val v }

/-- The distance from the stack pointer at the entry (name 0), if the term tells one. -/
def Tm.off : Tm → Option Int
  | .sym 0 _ => some 0
  | .bin .add (.sym 0 _) (.lit w) => some w.toInt
  | _ => none

def Sym.addr (σ : Sym) (a : Addr) : Option Tm := do
  let b ← σ.reg a.base
  match a.index with
  | none => return mkAdd b (.lit a.disp)
  | some (i, k) => return mkAdd (mkAdd b (mkMul (← σ.reg i) (.lit (BitVec.ofNat 64 k)))) (.lit a.disp)

def Sym.slot (σ : Sym) (o : Int) : Option Tm := (σ.frame.find? fun x => x.1 == o).map (·.2)

/-- Is o a place of the stack that may be touched from here on: not so far below what is known that it could be past the guard? -/
def Sym.near (σ : Sym) (o : Int) : Bool := decide (σ.low - guard ≤ o)
def Sym.touch (σ : Sym) (o : Int) : Sym := { σ with low := min σ.low o }

/-- Write 8 bytes of the stack. Not the word at the entry (0), nor above: that belongs to the caller. -/
def Sym.poke (σ : Sym) (o : Int) (v : Option Tm) : Option Sym :=
  if o ≤ -8 && σ.near o then
    let rest := σ.frame.filter fun x => decide (x.1 + 8 ≤ o) || decide (o + 8 ≤ x.1)
    some { σ.touch o with frame := match v with | some v => (o, v) :: rest | none => rest }
  else none

inductive Ev where
  | go (σ : Sym)
  | br (c : Tm) (yes no : Sym)
  | trap (σ : Sym)
  /-- l: the place to return to is in register 22, not in the stack -/
  | ret (l : Bool) (σ : Sym)
  | call (l : Bool) (t : Nat) (nx : Nat) (σ : Sym)
  | callr (l : Bool) (t : Tm) (nx : Nat) (σ : Sym)
  | fsload (d : Reg) (o : W) (nx : Nat) (σ : Sym)
  | args (d : Reg) (nx : Nat) (σ : Sym)
  | piece (k nx : Nat) (σ : Sym)
  | load (w : Nat) (sx : Bool) (d : Reg) (a : Tm) (σ : Sym)
  | store (w : Nat) (a v : Tm) (σ : Sym)
  /-- l: with the registers and the numbers of ARM -/
  | sys (l : Bool) (nx : Nat) (σ : Sym)
  | movs (nx : Nat) (σ : Sym)
  deriving Inhabited, Repr

def Sh.bin : Sh → Bin | .shl => .shl | .shr => .shr | .sar => .sar
def Alu.bin : Alu → Bin | .add => .add | .sub | .cmp => .sub | .and | .test => .and | .or => .or | .xor => .xor

def aluFlags (F : List Fact) (o : Alu) (a b : Tm) : Fk × Tm × Tm :=
  match o with
  | .add => (.add, a, b)
  | .sub | .cmp => (.sub, a, b)
  | o => (.logic, mkBin F o.bin a b, .lit 0)

def Tm.isLit : Tm → Bool | .lit _ => true | _ => false

/-- The register 0, where the machine looks at a value, holds w if it holds a, once that is known to be w. The others keep the name: a loop around may
ask for it (a copy of a parameter that it never changes). -/
def Sym.known (σ : Sym) (a : Tm) (w : W) : Sym :=
  { σ with regs := σ.regs.zipIdx.map fun (r, i) => if r = some a ∧ a.isLit = false ∧ i = 0 then some (.lit w) else r }

def two (f : Tm → Tm → Tm) (a b : Option Tm) : Option Tm := match a, b with | some a, some b => some (f a b) | _, _ => none

/-- w bytes of a word, made 64 bits wide. -/
def mkWiden (F : List Fact) (w : Nat) (sx : Bool) (v : Tm) : Option Tm :=
  if w = 8 then some v else if w = 1 ∨ w = 2 ∨ w = 4 then some (mkExt F ⟨8 * w - 1, sx⟩ v) else none


/-- The state with the registers of a call of the system as x86-64 has them (`view`). -/
def Sym.view (σ : Sym) (l : Bool) : Sym :=
  if !l then σ else { σ with
    regs := (List.finRange 33).map fun (r : Reg) =>
      if r = 0 then match σ.reg 11 with | some (.lit w) => some (.lit (nrOf w)) | _ => none
      else σ.reg (sysReg r) }

def Sym.step (code : Nat → Option (Ins × Nat)) (σ : Sym) : Option Ev :=
  match code σ.pc with
  | none => none
  | some (i, nx) =>
    let σ' := { σ with pc := nx, byte := none }
    let F := σ.facts
    match i with
    | .nop => some (.go σ')
    | .mov d a => some (.go (σ'.set d (σ.reg a)))
    | .xchg d a => some (.go ((σ'.set d (σ.reg a)).set a (σ.reg d)))
    | .imm d v => some (.go (σ'.set d (some (.lit v))))
    | .lea d a => some (.go (σ'.set d (σ.addr a)))
    | .load w sx d a =>
      match σ.addr a with
      | none => none
      | some p =>
        match p.off with
        | some o => if σ.near o then match σ.slot o with
            | some v => match mkWiden F w sx v with
              | some v => some (.go ((σ'.touch o).set d (some v)))
              | none => none
            | none => some (.go ((σ'.touch o).set d none))
          else none
        | none => some (.load w sx d p σ')
    | .store w a x =>
      match σ.addr a with
      | none => none
      | some p =>
        match p.off with
        | some o => if w = 8 then (σ'.poke o (σ.reg x)).map .go else none
        | none => match σ.reg x with
          | some v => some (.store w p v σ')
          | none => none
    | .alu o d a =>
      let r := two (mkBin F o.bin) (σ.reg d) (σ.reg a)
      let fl := match σ.reg d, σ.reg a with | some x, some y => some (aluFlags F o x y) | _, _ => none
      some (.go { (if o.keeps then σ' else σ'.set d r) with fl })
    | .alui o d v =>
      let r := two (mkBin F o.bin) (σ.reg d) (some (.lit v))
      let fl := match σ.reg d with | some x => some (aluFlags F o x (.lit v)) | _ => none
      some (.go { (if o.keeps then σ' else σ'.set d r) with fl })
    | .zero d => some (.go { σ'.set d (some (.lit 0)) with fl := none })
    | .imul d a => some (.go { σ'.set d (two (mkBin F .mul) (σ.reg d) (σ.reg a)) with fl := none })
    | .mulu a =>
      some (.go { (σ'.set 0 (two (mkBin F .mul) (σ.reg 0) (σ.reg a))).set 2 (two (mkBin F .mulhu) (σ.reg 0) (σ.reg a)) with fl := none })
    | .muls a =>
      some (.go { (σ'.set 0 (two (mkBin F .mul) (σ.reg 0) (σ.reg a))).set 2 (two (mkBin F .mulhs) (σ.reg 0) (σ.reg a)) with fl := none })
    | .divu a =>
      match σ.reg 0, σ.reg a, σ.reg 2 with
      | some x, some y, some z =>
        if z = .lit 0 && nzT F y then
          some (.go { (σ'.set 0 (some (mkBin F .udiv x y))).set 2 (some (mkBin F .umod x y)) with fl := none })
        else none
      | _, _, _ => none
    | .divs a =>
      match σ.reg 0, σ.reg a, σ.reg 2 with
      | some x, some y, some z =>
        if z = .bin .sar x (.lit 63) && F.contains (.divs x y) then
          some (.go { (σ'.set 0 (some (mkBin F .sdiv x y))).set 2 (some (mkBin F .smod x y)) with fl := none })
        else none
      | _, _, _ => none
    | .land => none
    | .count => some (.go { (σ'.set 1 none).set 2 none with fl := none })
    | .lose d => some (.go (σ'.set d none))
    | .cqo => some (.go (σ'.set 2 ((σ.reg 0).map fun x => .bin .sar x (.lit 63))))
    | .shi o d n => some (.go { σ'.set d ((σ.reg d).map fun x => mkBin F o.bin x (.lit (BitVec.ofNat 64 (n % 64)))) with fl := none })
    | .shc o d => some (.go { σ'.set d (two (mkBin F o.bin) (σ.reg d) (σ.reg 1)) with fl := none })
    | .set c d =>
      match σ.fl with
      | none => none
      | some (k, x, y) => some (.go { σ'.set d none with byte := some (d, mkCc F c k x y) })
    | .carry d =>
      match σ.fl with
      | none => none
      | some (k, x, y) => some (.go { σ'.set d ((σ.reg d).map fun t => mkBin F .add t (mkCc F .b k x y)) with fl := none })
    | .zx8 d a =>
      some (.go (σ'.set d ((match σ.byte with | some (r, t) => if r = a then some t else σ.reg a | none => σ.reg a).map (mkExt F tu8))))
    | .zx32 d a => some (.go (σ'.set d ((σ.reg a).map (mkExt F ⟨31, false⟩))))
    | .push x =>
      match (σ.reg 4).bind Tm.off with
      | some o => ((σ'.poke (o - 8) (σ.reg x)).map fun σ => .go (σ.set 4 (some (mkAdd (.sym 0 tu64) (.lit (BitVec.ofInt 64 (o - 8)))))))
      | none => none
    | .pop d =>
      match (σ.reg 4).bind Tm.off with
      | some o => if σ.near o then
          some (.go (((σ'.touch o).set 4 (some (mkAdd (.sym 0 tu64) (.lit (BitVec.ofInt 64 (o + 8)))))).set d (σ.slot o))) else none
      | none => none
    | .jcc c t =>
      match σ.fl with
      | none => none
      | some (k, x, y) => some (.br (mkCc F c k x y) { σ' with pc := t } σ')
    | .jmp t => some (.go { σ' with pc := t })
    | .call t => some (.call false t nx { σ with byte := none })
    | .callr x => (σ.reg x).map fun a => .callr false a nx { σ with byte := none }
    | .ret => some (.ret false { σ with byte := none })
    | .trap => some (.trap { σ with byte := none })
    | .slot _ _ => none
    | .absload d a => some (.load 8 false d (.lit a) σ')
    | .test32 d => some (.go { σ' with fl := (σ.reg d).bind fun x => if canonT F tu8 x then some (.logic, x, .lit 0) else none })
    | .piece k => some (.piece k nx { σ with byte := none })
    | .fsload d o => some (.fsload d o nx { σ with byte := none })
    | .args d => some (.args d nx { σ with byte := none })
    | .sys => some (.sys false nx { σ with byte := none })
    | .movs => some (.movs nx { σ with byte := none })
    | .bin o d a b => some (.go (σ'.set d (two (mkBin F o) (σ.reg a) (σ.reg b))))
    | .bini o d a v => some (.go (σ'.set d (two (mkBin F o) (σ.reg a) (some (.lit v)))))
    | .flag k a b => some (.go { σ' with fl := match σ.reg a, σ.reg b with | some x, some y => some (k, x, y) | _, _ => none })
    | .flagi k a v => some (.go { σ' with fl := match σ.reg a with | some x => some (k, x, .lit v) | _ => none })
    | .ext n sx d a =>
      match σ.reg a with
      | none => some (.go (σ'.set d none))
      | some x => (mkWiden F (n / 8) sx x).map fun x => .go (σ'.set d (some x))
    | .cset c d =>
      match σ.fl with
      | none => none
      | some (k, x, y) => (mkCa F c k x y).map fun x => .go (σ'.set d (some x))
    | .jca c t =>
      match σ.fl with
      | none => none
      | some (k, x, y) => (mkCa F c k x y).map fun x => .br x { σ' with pc := t } σ'
    | .jz z a t => (σ.reg a).map fun x => .br (mkCc F (if z then .e else .ne) .logic x (.lit 0)) { σ' with pc := t } σ'
    | .go t => some (.call true t nx { σ with byte := none })
    | .gor a => (σ.reg a).map fun x => .callr true x nx { σ with byte := none }
    | .back => some (.ret true { σ with byte := none })
    | .svc => some (.sys true nx { σ with byte := none })
    | .brk => some (.trap { σ with byte := none })

def far : Nat := 100000

/-- Go on to what is not a plain step. -/
def runEv (code : Nat → Option (Ins × Nat)) : Nat → Sym → Option Ev
  | 0, _ => none
  | f + 1, σ => match σ.step code with | some (.go σ) => runEv code f σ | r => r

/-- What a condition on numbers that are known is. -/
def Tm.told : Tm → Option Bool
  | .cc c k (.lit a) (.lit b) => some (c.holds (k.flags a b))
  | _ => none

/-- Go on to what is neither a plain step nor a jump that is known to be taken or not. -/
def runOn (code : Nat → Option (Ins × Nat)) : Nat → Sym → Option Ev
  | 0, σ => runEv code far σ
  | f + 1, σ =>
    match runEv code far σ with
    | some (.br c yes no) => match c.told with | some true => runOn code f yes | some false => runOn code f no | none => some (.br c yes no)
    | r => r

/-- Go on by plain steps to where `at'` holds. -/
def runTo (code : Nat → Option (Ins × Nat)) (at' : Nat → Bool) : Nat → Sym → Option Sym
  | 0, _ => none
  | f + 1, σ => if at' σ.pc then some σ else match σ.step code with | some (.go σ) => runTo code at' f σ | _ => none

/-- The states passed by plain steps. -/
def trace (code : Nat → Option (Ins × Nat)) : Nat → Sym → List Sym
  | 0, _ => []
  | f + 1, σ => σ :: match σ.step code with | some (.go σ) => trace code f σ | _ => []


/-! ### Two ways meet -/

/-- The narrowest type that both ways fit. -/
def someTy (Fa Fb : List Fact) (p : Tm × Tm) : IntTy :=
  ([⟨0, false⟩, ⟨7, false⟩, ⟨7, true⟩, ⟨15, false⟩, ⟨15, true⟩, ⟨31, false⟩, ⟨31, true⟩].find? fun t => canonT Fa t p.1 && canonT Fb t p.2).getD tu64

/-- The name of what is a on one way and b on the other. -/
def joint (ps : List (Tm × Tm)) (n : Nat) (Fa Fb : List Fact) (p : Tm × Tm) : Option Tm :=
  if p.1 = p.2 then some p.1 else (ps.findIdx? (· == p)).map fun i => .sym (n + i) (someTy Fa Fb p)

/-- What fits the type without a sign may fit the one with a sign as well: the program may mean either. -/
def alsoSigned (n : Nat) (Fa Fb : List Fact) (x : (Tm × Tm) × Nat) : Option Fact :=
  let u := someTy Fa Fb x.1
  let t : IntTy := ⟨u.top, true⟩
  if u.top < 63 && !u.signed && canonT Fa t x.1.1 && canonT Fb t x.1.2 then some (.canon (.sym (n + x.2) u) t) else none

def merge (a b : Sym) (va vb : List Tm) : Option (List Tm × Sym) :=
  if a.pc = b.pc && va.length = vb.length then
    let rs := List.zipWith (fun x y => match x, y with | some x, some y => some (x, y) | _, _ => none) (a.regs.take 33) b.regs
    let fr := a.frame.filterMap fun (o, x) => (b.slot o).map fun y => (o, x, y)
    let ps := ((rs.filterMap id ++ fr.map (·.2) ++ va.zip vb).filter fun p => p.1 != p.2).eraseDups
    let n := max a.n b.n
    let j := joint ps n a.facts b.facts
    match (va.zip vb).mapM j with
    | none => none
    | some vs => some (vs,
      { pc := a.pc, regs := rs.map (·.bind j), fl := none, frame := fr.filterMap fun (o, p) => (j p).map (o, ·)
        low := min 0 (max a.low b.low), n := n + ps.length, facts := a.facts.filter b.facts.contains ++ ps.zipIdx.filterMap (alsoSigned n a.facts b.facts) })
  else none

/-- Move both on to the first place they have in common, and merge. -/
def meet (code : Nat → Option (Ins × Nat)) (a b : Sym) (va vb : List Tm) : Option (List Tm × Sym) :=
  let ta := trace code far a
  let tb := trace code far b
  let pcs : Std.HashSet Nat := ta.foldl (fun s σ => s.insert σ.pc) {}
  match tb.find? fun σ => pcs.contains σ.pc with
  | none => none
  | some y => match ta.find? fun σ => σ.pc = y.pc with
    | none => none
    | some x => merge x y va vb

/-! ### Operations -/

def Cmp.cc (c : Cmp) (signed : Bool) : Cc :=
  match c with
  | .eq => .e | .ne => .ne
  | .lt => if signed then .l else .b | .le => if signed then .le else .be
  | .gt => if signed then .g else .a | .ge => if signed then .ge else .ae

/-- The word that an operation gives where it does not fail. -/
def resTm (F : List Fact) (op : Op) (t : IntTy) (a b : Tm) : Tm :=
  let count := if t.top = 63 then b else mkBin F .and b (.lit (BitVec.ofNat 64 t.top))
  match op with
  | .add => mkBin F .add a b
  | .sub => mkBin F .sub a b
  | .mul => mkBin F .mul a b
  | .div => mkBin F (if t.signed then .sdiv else .udiv) a b
  | .mod => mkBin F .sub a (mkBin F .mul (mkBin F (if t.signed then .sdiv else .udiv) a b) b)
  | .wadd => mkExt F t (mkBin F .add a b)
  | .wsub => mkExt F t (mkBin F .sub a b)
  | .wmul => mkExt F t (mkBin F .mul a b)
  | .band => mkBin F .and a b
  | .bor => mkBin F .or a b
  | .bxor => mkBin F .xor a b
  | .shl => mkExt F t (mkBin F .shl a count)
  | .shr => mkBin F (if t.signed then .sar else .shr) a count

/-- The condition that is 1 where r is a number of type t (of less than 64 bits). -/
def fitsTm (F : List Fact) (t : IntTy) (r : Tm) : Tm :=
  if t.signed then mkCc F .e .sub (mkExt F t r) r
  else mkCc F .e .logic (mkBin F .shr r (.lit (BitVec.ofNat 64 t.bits))) (.lit 0)

/-- The condition that is 1 where the operation does not fail; not for a division with signs. -/
def passes (F : List Fact) (op : Op) (t : IntTy) (a b : Tm) : Option Tm :=
  match op with
  | .add => some (if t.top < 63 then fitsTm F t (mkBin F .add a b) else mkCc F (if t.signed then .no else .ae) .add a b)
  | .sub => some (if t.top < 63 then fitsTm F t (mkBin F .sub a b) else mkCc F (if t.signed then .no else .ae) .sub a b)
  | .mul =>
    if t.top < 32 then some (fitsTm F t (mkBin F .mul a b))
    else if t.top < 63 then none
    else if t.signed then some (mkCc F .e .sub (mkBin F .mulhs a b) (mkBin F .sar (mkBin F .mul a b) (.lit 63)))
    else some (mkCc F .e .logic (mkBin F .mulhu a b) (.lit 0))
  | .div | .mod => if t.signed then none else some (mkCc F .ne .logic b (.lit 0))
  | _ => none

/-- Conditions each of which is 1 where a, a number of type t, is one of type u. -/
def castTms (F : List Fact) (t u : IntTy) (a : Tm) : List Tm :=
  let sh (n : Nat) := mkCc F .e .logic (mkBin F .shr a (.lit (BitVec.ofNat 64 n))) (.lit 0)
  if u.signed then
    (if u.top < 63 && t.signed then [mkCc F .e .sub (mkExt F u a) a] else []) ++
    (if !t.signed then sh u.top :: (if u.top = 63 then [mkCc F .ns .logic a (.lit 0)] else []) else [])
  else
    (if u.top < 63 then [sh u.bits] else [sh 63, mkCc F .ns .logic a (.lit 0)])

/-- What is known after an operation that did not fail. -/
def after (F : List Fact) (op : Op) (t : IntTy) (a b : Tm) : List Fact :=
  let r := resTm F op t a b
  let G := if t.top = 63 then F else .canon r t :: F
  match op with
  | .div | .mod => if t.signed then .divs a b :: G else .nz b :: G
  | _ => G

/-! ### The program -/

structure Ctx where
  code : Nat → Option (Ins × Nat)
  prog : List Fun
  entry : Nat → Nat
  /-- a call puts the place to return to into register 22, not into the stack -/
  link : Bool := false
  /-- so far under the stack pointer a function writes first (`touches`) -/
  dip : Nat := 16
  /-- hints: where loops begin, and which slots (by their distance from rbp) the loop that begins there writes -/
  head : Nat → Bool
  writes : Nat → List Int
  /-- the registers it changes, as far as that is known -/
  changes : Nat → List Nat := fun _ => List.range 33
  /-- hints: where the body of a `try` begins; where its errors go, and which slots it writes -/
  catch' : Nat → Option (Nat × List Int) := fun _ => none
  /-- a loop begins there even if the machine is there already -/
  again : Nat → Bool := fun _ => false

/-- The state in which each round of a loop begins; its variables have the names from n on. -/
structure Loop where
  σ : Sym
  n : Nat
  ts : List IntTy

/-- The number of a call as it stands in rax (`words`). -/
def asked (nr : W) : W := if nr = 521 then 9 else nr

def argRegs : List Reg := [0, 3, 6, 7, 8, 9, 10, 12]

/-- What lies in the stack over what a call puts there: the place to return to, if it is there (l: it is in register 22). -/
def pad (l : Bool) : Int := if l then 0 else 8

/-- Where parameter i of k is at the entry: a register, or its distance from the stack pointer. -/
def argPlace (l heap : Bool) (k i : Nat) : Reg ⊕ Int :=
  if i = 0 then .inl 14 else if heap ∧ i = 1 then .inl 15
  else if k ≤ 8 + (if heap then 2 else 1) then .inl (argRegs.getD (i - (if heap then 2 else 1)) 0) else .inr (pad l + 16 * (k - 1 - i : Nat))

/-- Where word i of the k words of the result is. -/
def outPlace (heap : Bool) (k i : Nat) : Reg := if heap ∧ i + 1 = k then 15 else 0

def atomT (env : List Tm) : Atom → Option Tm
  | .lit w => some (.lit w)
  | .var i => env[i]?

/-- At a trap: does it end the program? That is told in one of two ways: 231 in rcx and 3 in rax, or, in code written by hand, 231 in rax (60: for want of memory). On ARM: 94 in x8 (93: for want of memory). -/
def Sym.stops (σ : Sym) : Bool := σ.reg 11 == some (.lit 94) || σ.reg 11 == some (.lit 93) || (σ.reg 0 == some (.lit 3) && σ.reg 1 == some (.lit 231)) || σ.reg 0 == some (.lit 231) || σ.reg 0 == some (.lit 60)

/-- At a jump that goes over a trap: `ok` is a condition under which the jump is made. -/
def guardAt (C : Ctx) (ok : Tm → Bool) (σ : Sym) : Option Sym :=
  match runEv C.code far σ with
  | some (.br c yes no) =>
    if ok c then match runEv C.code far no with | some (.trap τ) => if τ.stops then some yes else none | _ => none else none
  | _ => none

/-- The check of a division with signs: not by 0; if by -1, not of the least number. -/
def guardDivs (C : Ctx) (t : IntTy) (a b : Tm) (σ : Sym) : Option Sym :=
  match guardAt C (· = mkCc σ.facts .ne .logic b (.lit 0)) σ with
  | none => none
  | some σ =>
    match runEv C.code far σ with
    | some (.br c yes no) =>
      if c = mkCc σ.facts .ne .add b (.lit 1) then
        let x := if t.top < 63 then mkBin σ.facts .shl a (.lit (BitVec.ofNat 64 (63 - t.top))) else a
        match guardAt C (· = mkCc σ.facts .no .sub x (.lit 1)) no with
        | none => none
        | some no => (meet C.code yes no [] []).map (·.2)
      else none
    | _ => none

def fresh (ts : List IntTy) (n : Nat) : List Tm := ts.zipIdx.map fun (t, i) => .sym (n + i) t

/-- The registers from 16 to 21 that hold variables of a loop: the first after the one before that holds what the variable begins with and that the
loop changes. 100 + k among these says (a hint of `Tool`) that the variable with k variables after it is in none, though it could be: two that begin
with the same value are not told apart here. -/
def heldsOf (σ : Sym) (rs : List Nat) : Nat → List Tm → List (Option Nat)
  | _, [] => []
  | o, v :: vs =>
    let c := if rs.contains (100 + vs.length) then none else [16, 17, 18, 19, 20, 21].find? fun i => o < i && rs.contains i && σ.regs[i]? == some (some v)
    c :: heldsOf σ rs (c.getD o) vs

/-- The slots of the variables of a loop: the first after that of the one before that holds what the variable begins with and that the
loop writes. -/
def slotsOf (σ : Sym) (ws : List Int) : Int → List (Tm × Option Nat) → List (Option Int)
  | _, [] => []
  | o, (_, some _) :: vs => none :: slotsOf σ ws o vs
  | o, (v, none) :: vs =>
    let c := (σ.frame.filter fun (p, x) => decide (o < p) && x == v && ws.contains p).foldl (fun m (p, _) => match m with | none => some p | some q => some (min p q)) none
    c :: slotsOf σ ws (c.getD o) vs

/-- The hints of a loop entered in σ, the slots it writes and the registers it changes, and with them the places of its variables that it never
writes, as each `recur` passes them on: kic keeps the variables of a loop side by side, variable k at b + 8 k or in register 16 + k, and after them r14.
Of the places where all of this is so, the one the loop writes most of. -/
def placesOf (σ : Sym) (ws : List Int) (rs : List Nat) (vs : List Tm) : List Int × List Nat :=
  -- where arrays are free is a variable of the loop too, the last one, in r15 alone
  let vs := if (σ.reg 15).isSome && vs.getLast? == σ.reg 15 then vs.dropLast else vs
  match (σ.reg 5).bind Tm.off with
  | none => (ws, rs)
  | some b =>
    let at' := fun (k : Nat) => match σ.slot (b + 8 * k) with
      | some v => some v
      | none => if k < 6 then (σ.regs[16 + k]?).getD none else none
    let good := fun (s : Nat) => (at' (s + vs.length)).isSome && at' (s + vs.length) == σ.reg 14 && vs.zipIdx.all fun (v, j) => at' (s + j) == some v
    let from' := (List.range 6 ++ σ.frame.filterMap fun (o, _) => if b ≤ o then some ((o - b) / 8).toNat else none).filter good
    let kept := fun (k : Nat) => (σ.slot (b + 8 * k)).isSome
    let count := fun (s : Nat) => ((List.range vs.length).filter fun j => if kept (s + j) then ws.contains (b + 8 * ((s + j : Nat) : Int)) else rs.contains (16 + s + j)).length
    match from'.foldl (fun (m : Option Nat) s => match m with | none => some s | some t => if count t < count s then some s else m) none with
    | none => (ws, rs)
    | some s =>
      let ks := (List.range vs.length).map (s + ·)
      (ws ++ (ks.filter kept).map (fun (k : Nat) => b + 8 * (k : Int)), rs ++ (ks.filter fun k => !kept k).map (16 + ·))

/-- The last of the variables that begins with v. -/
def lastOf (v : Tm) (vs inits : List Tm) : Option Tm := ((inits.zip vs).reverse.find? (·.1 == v)).map (·.2)

/-- x86-64: what register i holds if it has the variable of a place of the frame: 1000 + 16 k + i among rs says that it is the place k from b on. -/
def twinOf (b : Option Int) (rs : List Nat) (frame : List (Int × Tm)) (i : Nat) : Option Tm :=
  if i < 8 || 11 < i then none else
  match b, rs.find? fun n => 1000 ≤ n && (n - 1000) % 16 == i with
  | some b, some n => (frame.find? (·.1 == b + 8 * (((n - 1000) / 16 : Nat) : Int))).map (·.2)
  | _, _ => none

/-- The state at the head of a loop entered in σ: what the loop writes is not known, but for its variables. If r14 or r15 holds what one of
them begins with, it is where that memory is free, and each round has its own; so is a register that holds a variable with no slot.
x86-64: a variable of the frame may be in one of the registers 8 to 11 too; 1000 + 16 k + i among rs says that i is that of the place k. -/
def headOf (σ : Sym) (ws : List Int) (rs : List Nat) (slots : List (Option Int)) (vs inits : List Tm) : Sym :=
  let frame := (slots.zip vs).filterMap (fun (o, v) => o.map (·, v)) ++ σ.frame.filter fun (o, _) => !ws.contains o
  let twin := fun (v : Option Tm) (i : Nat) =>
    if v.isNone || twinOf ((σ.reg 5).bind Tm.off) rs σ.frame i != v then none else twinOf ((σ.reg 5).bind Tm.off) rs frame i
  { pc := σ.pc
    regs := σ.regs.zipIdx.map fun (v, i) =>
      if i = 4 ∨ i = 5 then v
      else if 16 ≤ i ∧ i ≤ 21 then
        if rs.contains i then ((heldsOf σ rs 15 inits).zip vs).findSome? fun (j, x) => if j = some i then some x else none else v
      else if i = 14 ∨ i = 15 then v.map fun v => (lastOf v vs inits).getD v
      else if let some x := twin v i then some x
      else if rs.contains i then
        let free := (((slots.zip (heldsOf σ rs 15 inits)).zip (vs.zip inits)).filter fun ((o, j), _, x) => o.isNone && j.isNone && σ.regs[14]? != some (some x) && σ.regs[15]? != some (some x)).map (·.2)
        v.bind fun v => lastOf v (free.map (·.1)) (free.map (·.2))
      else v
    fl := none
    frame
    low := σ.low, n := σ.n + vs.length, facts := σ.facts }

def Tm.old (n : Nat) : Tm → Bool
  | .sym i _ => decide (i < n)
  | .lit _ => true
  | .bin _ a b | .cc _ _ a b => a.old n && b.old n
  | .ext _ a => a.old n

/-- Is what the head of a loop holds as `want` there as `have'`, if vs are the values of the variables of the loop? -/
def Loop.same (L : Loop) (vs : List Tm) (want : Tm) (have' : Option Tm) : Bool :=
  match want with
  | .sym i t => if L.n ≤ i then vs[i - L.n]? == have' && have'.isSome && L.ts[i - L.n]? == some t else have' == some want
  | w => w.old L.n && have' == some w

/-- Does σ, with the values vs of the variables of the loop, hold what the head of the loop asks for? The names below L.n are the same. -/
def Loop.suits (L : Loop) (σ : Sym) (vs : List Tm) : Bool :=
  σ.pc = L.σ.pc && L.σ.fl.isNone &&
  (List.finRange 33).all (fun r => match L.σ.reg r with | none => true | some w => L.same vs w (σ.reg r)) &&
  L.σ.frame.all (fun (o, w) => L.same vs w (σ.slot o))

def canonAll (F : List Fact) (ts : List IntTy) (vs : List Tm) : Bool :=
  ts.length = vs.length && ts.all IntTy.fine && (ts.zip vs).all fun (t, v) => canonT F t v

/-- A name for what r13 holds: the end of the memory for values. -/
def Sym.limit (σ : Sym) : Sym := { σ.set 13 (some (.sym σ.n tu64)) with n := σ.n + 1 }

/-- After a call of the system: the answer has the name n. -/
def Sym.asked (σ : Sym) (l : Bool) (nx : Nat) : Sym :=
  let σ' : Sym := { σ with pc := nx, byte := none }
  { (if l then σ' else (σ'.set 1 none).set 11 none).set 0 (some (.sym σ.n tu64)) with n := σ.n + 1 }

/-- The machine asks whether the word e is 0: where it goes on if not, and if it is. -/
def jumps (C : Ctx) (e : Tm) (σ : Sym) : Option (Sym × Sym) :=
  match runEv C.code far σ with
  | some (.br c yes no) => if c = truthy σ.facts e then some (yes, no) else if c = falsy σ.facts e then some (no, yes) else none
  | _ => none

/-- The error e, not 0, is on its way: from one place where the machine asks for it to the next. -/
def onWay (C : Ctx) (e : Tm) : Nat → Sym → Sym
  | 0, σ => σ
  | k + 1, σ => match jumps C e σ with | some (yes, _) => onWay C e k yes | none => σ

/-- Where an error goes: out of the function, if that is said of it, or to the `try` around, which begins as a loop with three variables. -/
inductive Hand where
  | fn (raises : Bool)
  | catch (l : Loop)

/-- Does it know the place to return to? -/
def Sym.home (σ : Sym) (l : Bool) : Bool := (if l then σ.reg 22 else σ.slot 0) == some (.sym 1 tu64)
/-- The registers 16 to 21 are as they were at the entry. -/
def Sym.kept (σ : Sym) : Bool := [(16 : Reg), 17, 18, 19, 20, 21].all fun r => σ.reg r == some (.sym (r.val - 12) tu64)

/-- Does the machine take the error e there? The memory for values is free from a on, that of regions from h on. -/
def leaves (C : Ctx) (H : Hand) (σ : Sym) (e a h : Tm) : Bool :=
  match H with
  | .fn r => r && match runEv C.code far (onWay C e far σ) with
    | some (.ret l τ) => l == C.link && τ.kept && τ.reg 4 == some (.sym 0 tu64) && τ.reg 5 == some (.sym 2 tu64) && τ.home l && τ.reg 3 == some e && τ.reg 14 == some a && τ.reg 15 == some h
    | _ => false
  | .catch l => match runTo C.code (· == l.σ.pc) far (onWay C e far σ) with
    | some τ => canonAll τ.facts l.ts [e, a, h] && l.suits τ [e, a, h]
    | none => false

/-- After a call from σ, which goes on at nx: of the registers only these are known. σ1: with the place to return to in the stack. -/
def Sym.back (σ1 σ : Sym) (o : Int) (bp : Tm) (nx : Nat) (names : List Tm) (r0 r3 r14 r15 : Option Tm) (mid : Bool := false) : Sym :=
  { pc := nx
    regs := (List.finRange 33).map fun (r : Reg) => if r = 15 then r15 else if r = 14 then r14 else if r = 5 then some bp else if r = 4 then σ.reg 4
      else if r = 3 then r3 else if r = 0 then r0 else if 16 ≤ r.val ∧ r.val ≤ 21 then σ.reg r else if mid = true ∧ 8 ≤ r.val ∧ r.val ≤ 11 then σ.reg r else none
    fl := none, frame := σ1.frame.filter fun (p, _) => decide (o ≤ p)
    low := σ1.low, n := σ.n + names.length, facts := σ.facts }

/-- A call of a function of these types with the words vs, from σ. -/
def called (C : Ctx) (H : Hand) (sg : Sig) (vs : List Tm) (l : Bool) (nx : Nat) (σ : Sym) : Option (Option (List Tm × Sym)) :=
  match (σ.reg 4).bind Tm.off, σ.reg 5 with
  | some o, some bp =>
    if l == C.link && nx < 2 ^ 64 && canonAll σ.facts sg.params vs && sg.outs.all IntTy.fine &&
        vs.zipIdx.all (fun (v, i) => match argPlace l sg.heap vs.length i with
          | .inl r => σ.reg r == some v
          | .inr q => σ.slot (o - pad l + q) == some v) then
      match (if l then (if o ≤ -8 && σ.near (o - C.dip) && σ.reg 22 == some (.lit (BitVec.ofNat 64 nx)) then some (σ.touch o) else none)
          else σ.poke (o - 8) (some (.lit (BitVec.ofNat 64 nx)))) with
      | none => none
      | some σ1 =>
        let outs := fresh sg.outs σ.n
        let τ := σ1.back σ o bp nx outs (if sg.heap ∧ sg.outs.length = 1 then none else outs[0]?) (if sg.raises then some (.lit 0) else none)
          ((σ.reg 14).map fun x => mkAdd x (.lit (BitVec.ofNat 64 sg.grow))) (if sg.heap then outs[sg.outs.length - 1]? else σ.reg 15)
        if sg.raises then
          -- rbx is 0, or the error
          let ns := fresh [tu64, tu64, tu64] σ.n
          match jumps C (.lit 0) τ, jumps C (.sym σ.n tu64) (σ1.back σ o bp nx ns none ns[0]? ns[1]? ns[2]?) with
          | some (_, τ), some (υ, _) => if leaves C H υ (.sym σ.n tu64) (.sym (σ.n + 1) tu64) (.sym (σ.n + 2) tu64) then some (some (outs, τ)) else none
          | _, _ => none
        else some (some (outs, τ))
    else none
  | _, _ => none

/-- The number that the term is, if it is written out. -/
def Tm.num : Tm → Option W | .lit v => some v | _ => none

theorem Tm.num_ok {a : Tm} {v : W} (h : a.num = some v) : a = .lit v := by
  cases a <;> simp [Tm.num] at h; rw [h]

/-! ### Long terms get a name

A term holds all that was computed on the way to it. Where a number is used twice and what comes of it twice again, the terms double at each
step, as in the product of two long numbers. So what a `let` gives gets a name of its own if its term is long and the machine comes, by plain
steps, to where a register holds just that. -/

/-- How many of n parts are left when those of the term are counted. -/
def Tm.left : Tm → Nat → Nat
  | _, 0 => 0
  | .bin _ a b, n + 1 | .cc _ _ a b, n + 1 => b.left (a.left n)
  | .ext _ a, n + 1 => a.left n
  | _, n + 1 => n

/-- Go on by plain steps to where a register holds v. -/
def runFor (code : Nat → Option (Ins × Nat)) (v : Tm) : Nat → Sym → Option Sym
  | 0, _ => none
  | f + 1, σ => if σ.regs.contains (some v) then some σ else match σ.step code with | some (.go σ) => runFor code v f σ | _ => none

/-- The narrowest type that a fits. -/
def tyOf (F : List Fact) (a : Tm) : IntTy :=
  ([⟨0, false⟩, ⟨7, false⟩, ⟨7, true⟩, ⟨15, false⟩, ⟨15, true⟩, ⟨31, false⟩, ⟨31, true⟩].find? fun t => t.fine && canonT F t a).getD tu64

/-- u for v. -/
def Tm.new (v u a : Tm) : Tm := if a = v then u else a

/-- The values env and the state, with a new name for the last of them if it is long. -/
def shorter (C : Ctx) (env : List Tm) (σ : Sym) : List Tm × Sym :=
  match env.getLast? with
  | some v =>
    if v.left 150 = 0 then
      match runFor C.code v 2000 σ with
      | some σ =>
        let u := Tm.sym σ.n (tyOf σ.facts v)
        (env.map (v.new u), { σ with regs := σ.regs.map (·.map (v.new u)), frame := σ.frame.map fun (o, a) => (o, v.new u a), n := σ.n + 1 })
      | none => (env, σ)
    else (env, σ)
  | none => (env, σ)

/-- Follow e, whose variables have the values env, from σ. The result: `none`: refused; `some none`: e does not come to an end with a
value; else the value of e and the state in which the machine goes on. L is the loop around, if `recur` may come; H is where errors go. -/
def walk (C : Ctx) (H : Hand) (L : Option Loop) : Exp → List Tm → Sym → Option (Option (List Tm × Sym))
  | .ret as, env, σ => (as.mapM (atomT env)).map fun vs => some (vs, σ)
  | .halt, _, σ => match runEv C.code far σ with | some (.trap τ) => if τ.stops then some none else none | _ => none
  | .arith op t chk a b, env, σ =>
    match atomT env a, atomT env b with
    | some a, some b =>
      if canonT σ.facts t a && canonT σ.facts t b && (t.top == 63 || t.top == 31 || t.top == 15 || t.top == 7 || (t == truth && op == .bxor)) then
        let σ' := match op with
          | .add | .sub | .mul | .div | .mod =>
            if chk.isKept then
              if (op matches .div | .mod) && t.signed then guardDivs C t a b σ
              else match passes σ.facts op t a b with | some c => guardAt C (· = c) σ | none => none
            else some σ
          | _ => some σ
        σ'.map fun σ' => some ([resTm σ'.facts op t a b], { σ' with facts := after σ'.facts op t a b })
      else none
    | _, _ => none
  | .cast t u chk a, env, σ =>
    match atomT env a with
    | some a =>
      if t.fine && u.fine && canonT σ.facts t a then
        let σ' := if chk.isKept && !t.fits u then guardAt C (castTms σ.facts t u a).contains σ else some σ
        σ'.map fun σ' => some ([a], if u.top = 63 then σ' else { σ' with facts := .canon a u :: σ'.facts })
      else none
    | none => none
  | .wrap t u a, env, σ =>
    match atomT env a with
    | some a => if t.fine && u.fine && canonT σ.facts t a then some (some ([mkExt σ.facts u a], σ)) else none
    | none => none
  | .cmp c t a b, env, σ =>
    match atomT env a, atomT env b with
    | some a, some b => if t.fine && canonT σ.facts t a && canonT σ.facts t b then some (some ([mkCc σ.facts (c.cc t.signed) .sub a b], σ)) else none
    | _, _ => none
  | .need chk a, env, σ =>
    match atomT env a with
    | some a => if chk.isKept then (guardAt C (· = truthy σ.facts a) σ).map fun σ => some ([], σ) else some (some ([], σ))
    | none => none
  | .within chk a i, env, σ =>
    match atomT env a, atomT env i with
    | some a, some i =>
      if chk.isKept then
        match runEv C.code far σ with
        | some (.load w _ d p σ) =>
          if p = a && w = 8 then
            let v := Tm.sym σ.n tu64
            let σ := { σ.set d (some v) with n := σ.n + 1 }
            (guardAt C (· = mkCc σ.facts .b .sub i v) σ).map fun σ => some ([], σ)
          else none
        | _ => none
      else some (some ([], σ))
    | _, _ => none
  | .load t a, env, σ =>
    match atomT env a, runOn C.code 9 σ with
    | some a, some (.load w sx d p σ) =>
      if t.fine && p = a && w = t.bytes && (t.bits = 8 * w || t = truth) && (sx = t.signed || w = 8) then
        let v := Tm.sym σ.n t
        some (some ([v], { σ.set d (some v) with n := σ.n + 1 }))
      else none
    | _, _ => none
  | .again _ v, env, σ => (atomT env v).map fun v => some ([v], σ)
  | .store t a v, env, σ =>
    match atomT env a, atomT env v, runOn C.code 9 σ with
    | some a, some v, some (.store w p x σ) =>
      if t.fine && p = a && w = t.bytes && (t.bits = 8 * w || t = truth) && (x = v || mkExt σ.facts ⟨8 * w - 1, false⟩ x = mkExt σ.facts ⟨8 * w - 1, false⟩ v) then some (some ([], σ)) else none
    | _, _, _ => none
  | .ite a x y, env, σ =>
    match atomT env a, runEv C.code far σ with
    | some a, some (.br c yes no) =>
      let zero := fun (σ : Sym) => σ.known a 0
      let one := fun (σ : Sym) => if canonT σ.facts truth a then σ.known a 1 else σ
      let ways := if c = truthy σ.facts a then some (one yes, zero no) else if c = falsy σ.facts a then some (one no, zero yes) else none
      match ways with
      | none => none
      | some (s, t) =>
        match a.num with
        -- known already: only that way is taken
        | some v => if v = 0 then walk C H L y env t else walk C H L x env s
        | none =>
          match walk C H L x env s, walk C H L y env t with
          | some none, r => r
          | r, some none => r
          | some (some (va, a)), some (some (vb, b)) => (meet C.code a b va vb).map some
          | _, _ => none
    | _, _ => none
  | .bind x body, env, σ =>
    match walk C H none x env σ with
    | some (some (vs, σ)) => if vs.isEmpty then walk C H L body (env ++ vs) σ else walk C H L body (shorter C (env ++ vs) σ).1 (shorter C (env ++ vs) σ).2
    | r => r
  | .loop ts inits body, env, σ =>
    match inits.mapM (atomT env), runTo C.code (fun p => C.head p && (p != σ.pc || C.again p)) far σ with
    | some vs, some σ =>
      if canonAll σ.facts ts vs then
        let ps := placesOf σ (match (σ.reg 5).bind Tm.off with | some b => (C.writes σ.pc).map (· + b) | none => []) (C.changes σ.pc) vs
        let sp := ((σ.reg 4).bind Tm.off).getD 0
        let slots := slotsOf σ ps.1 (-1000000000) (vs.zip (heldsOf σ ps.2 15 vs))
        let names := fresh ts σ.n
        let h := { headOf σ ps.1 ps.2 slots names vs with frame := (headOf σ ps.1 ps.2 slots names vs).frame.filter fun (o, _) => decide (sp ≤ o) }
        -- the first round begins as every other
        if ({ σ := h, n := σ.n, ts } : Loop).suits σ vs then walk C H (some { σ := h, n := σ.n, ts }) body (env ++ names) h else none
      else none
    | _, _ => none
  | .recur args, env, σ =>
    match L, args.mapM (atomT env), runTo C.code (fun p => (L.map (·.σ.pc)) == some p) far σ with
    | some L, some vs, some σ => if canonAll σ.facts L.ts vs && L.suits σ vs then some none else none
    | _, _, _ => none
  | .piece k as, env, σ =>
    match as.mapM (atomT env), runEv C.code far σ with
    | some vs, some (.piece k' nx σ) =>
      match (σ.reg 4).bind Tm.off, σ.reg 5 with
      | some o, some bp =>
        if k = k' ∧ (o ≤ 0 ∧ σ.near o = true) ∧ (pieceRegs k).map σ.reg = vs.map some then
          let v := Tm.sym σ.n (pieceTy k)
          some (some ([v], σ.back σ o bp nx [v] (some v) none (σ.reg 14) (σ.reg 15) (3 ≤ k && k < 77))) else none
      | _, _ => none
    | _, _ => none
  | .sys nr a b c d, env, σ =>
    match atomT env a, atomT env b, atomT env c, atomT env d, runEv C.code far σ with
    | some a, some b, some c, some d, some (.sys l nx υ) =>
      let σ := υ.view l
      if σ.reg 0 == some (.lit (asked nr)) && σ.reg 7 == some a && (nr = 3 || nr = 231 || (nr = 0 || nr = 1 || nr = 217) && σ.reg 6 == some b && σ.reg 2 == some c ||
          (nr = 257 || nr = 263) && σ.reg 6 == some b && σ.reg 2 == some c && (nr = 263 || σ.reg 10 == some d) ||
          nr = 9 && σ.reg 6 == some b && σ.reg 2 == some (.lit 3) && σ.reg 10 == some (.lit 0x4032) && σ.reg 8 == some (.lit (-1)) && σ.reg 9 == some (.lit 0) ||
          nr = 25 && σ.reg 6 == some b && σ.reg 2 == some b && σ.reg 10 == some (.lit 3) && σ.reg 8 == some d ||
          nr = 5 && σ.reg 6 == some b ||
          nr = 521 && σ.reg 6 == some b && σ.reg 2 == some (.lit 3) && σ.reg 10 == some (.lit 0x4012) && σ.reg 8 == some c && σ.reg 9 == some d ||
          nr = 28 && σ.reg 6 == some b && σ.reg 2 == some c && c == .lit 16) then
        some (some ([.sym υ.n tu64], υ.asked l nx))
      else none
    | _, _, _, _, _ => none
  | .move d s n, env, σ =>
    match atomT env d, atomT env s, atomT env n, runEv C.code far σ with
    | some d, some s, some n, some (.movs nx σ) =>
      if σ.reg 7 == some d && σ.reg 6 == some s && σ.reg 1 == some n then
        some (some ([], ((({ σ with pc := nx, byte := none } : Sym).set 7 none).set 6 none).set 1 none))
      else none
    | _, _, _, _ => none
  | .room, _, σ =>
    -- r14 is looked at against r13; past it a trap with 60 in rcx
    match runEv C.code far { σ.limit with byte := none } with
    | some (.br _ yes no) =>
      match runEv C.code far no with
      | some (.trap τ) => if τ.reg 1 == some (.lit 60) || τ.reg 11 == some (.lit 93) then some (some ([], yes)) else none
      | _ => none
    | _ => none
  | .heapEnd, _, σ =>
    match runEv C.code far σ with
    | some (.fsload d o nx σ) =>
      if o = 8 then some (some ([.sym σ.n tu64], { ({ σ with pc := nx, byte := none } : Sym).set d (some (.sym σ.n tu64)) with n := σ.n + 1 })) else none
    | _ => none
  | .args, _, σ =>
    match runEv C.code far σ with
    | some (.args d nx σ) => some (some ([.sym σ.n tu64], { ({ σ with pc := nx, byte := none } : Sym).set d (some (.sym σ.n tu64)) with n := σ.n + 1 }))
    | _ => none
  | .put a, env, σ =>
    match atomT env a, runOn C.code 9 σ with
    | some a, some (.sys l nx υ) =>
      let σ := υ.view l
      match (σ.reg 6).bind Tm.off with
      | some o =>
        match σ.slot o with
        | some v => if σ.reg 0 == some (.lit 1) && σ.reg 7 == some (.lit 2) && σ.reg 2 == some (.lit 1) && mkExt σ.facts tu8 v = mkExt σ.facts tu8 a then some (some ([], υ.asked l nx)) else none
        | none => none
      | none => none
    | _, _ => none
  | .call f args, env, σ =>
    match args.mapM (atomT env), runOn C.code 9 σ, C.prog[f]? with
    | some vs, some (.call l t nx σ), some d => if t = C.entry f then called C H d.toSig vs l nx σ else none
    | _, _, _ => none
  | .callv sg a args, env, σ =>
    match atomT env a, args.mapM (atomT env), runOn C.code 9 σ with
    | some a, some vs, some (.callr l x nx σ) => if x = a then called C H sg vs l nx σ else none
    | _, _, _ => none
  | .never, _, _ => some none
  | .raise e a h, env, σ =>
    match atomT env e, atomT env a, atomT env h, jumps C ((atomT env e).getD (.lit 0)) σ with
    | some e, some a, some h, some (yes, _) => if leaves C H yes e a h then some none else none
    | _, _, _, _ => none
  | .try body hand, env, σ =>
    match runTo C.code (fun p => (C.catch' p).isSome && p != σ.pc) far σ with
    | none => none
    | some σ =>
      match C.catch' σ.pc with
      | none => none
      | some (q, ws) =>
        let ws := match (σ.reg 5).bind Tm.off with | some b => ws.map (· + b) | none => []
        let sp := ((σ.reg 4).bind Tm.off).getD 0
        let ns := fresh [tu64, tu64, tu64] σ.n
        let l : Loop := {
          σ := { pc := q, regs := (List.finRange 33).map fun (r : Reg) => if r = 3 then ns[0]? else if r = 5 then σ.reg 5 else if r = 14 then ns[1]? else if r = 15 then ns[2]?
                     else if 16 ≤ r.val ∧ r.val ≤ 21 ∧ !(C.changes q).contains r.val then σ.reg r else twinOf ((σ.reg 5).bind Tm.off) (C.changes q) (σ.frame.filter fun (o, _) => decide (sp ≤ o) && !ws.contains o) r.val
                 fl := none
                 frame := σ.frame.filter fun (o, _) => decide (sp ≤ o) && !ws.contains o
                 low := σ.low, n := σ.n + 3, facts := σ.facts }
          n := σ.n, ts := [tu64, tu64, tu64] }
        match walk C (.catch l) none body env σ, walk C H L hand (env ++ ns) l.σ with
        | some none, r => r
        | r, some none => r
        | some (some (va, a)), some (some (vb, b)) => (meet C.code a b va vb).map some
        | _, _ => none

/-- The state at the entry of a function: 0 the stack pointer, 1 the place to return to, 2 rbp, 3 r15, 4 to 9 the registers 16 to 21, then from 10 on
the parameters. -/
def entrySym (pc : Nat) (l heap : Bool) (ts : List IntTy) : Sym :=
  let ps := fresh ts 10
  { pc
    regs := (List.finRange 33).map fun (r : Reg) => if 16 ≤ r.val ∧ r.val ≤ 21 then some (.sym (r.val - 12) tu64) else if r = 4 then some (.sym 0 tu64) else if r = 5 then some (.sym 2 tu64)
      else if r = 15 ∧ heap = false then some (.sym 3 tu64)
      else if r = 22 then (if l then some (.sym 1 tu64) else none)
      else (ps.zipIdx.find? fun (_, i) => argPlace l heap ps.length i == .inl r).map (·.1)
    fl := none
    frame := (if l then [] else [(0, .sym 1 tu64)]) ++ ps.zipIdx.filterMap fun (p, i) => match argPlace l heap ps.length i with | .inr o => some (o, p) | .inl _ => none
    low := 0, n := 10 + ps.length, facts := [] }

/-- Where a call does not touch the stack: does a function do so at once, k bytes under where the stack pointer is? -/
def touches (code : Nat → Option (Ins × Nat)) (k : Nat) (a : Nat) : Bool :=
  8 ≤ k && k < 4096 && (
  let at' (a : Nat) : Bool := match code a with
    | some (.bini .sub 4 4 w, b) => w = BitVec.ofNat 64 k && match code b with | some (.store 8 { base := 4, index := none, disp := 0 } _, _) => true | _ => false
    | _ => false
  (match code a with | some (.slot n _, _) => n = k | _ => false) || at' a || match code a with | some (.count, b) => at' b | _ => false)

/-- The body of the function d, whose code begins at pc. -/
def checkBody (C : Ctx) (pc : Nat) (d : Fun) : Bool :=
  match walk C (.fn d.raises) none d.body (fresh d.params 10) (entrySym pc C.link d.heap d.params) with
  | none => false
  | some none => true
  | some (some (vs, σ)) =>
    match runEv C.code far σ with
    | some (.ret l σ) =>
      l == C.link && σ.kept && σ.reg 4 == some (.sym 0 tu64) && σ.reg 5 == some (.sym 2 tu64) && σ.reg 14 == some (mkAdd (.sym 10 tu64) (.lit (BitVec.ofNat 64 d.grow))) && σ.home l &&
      canonAll σ.facts d.outs vs && (!d.raises || σ.reg 3 == some (.lit 0)) &&
      (d.heap || σ.reg 15 == some (.sym 3 tu64)) && vs.zipIdx.all (fun (v, i) => σ.reg (outPlace d.heap vs.length i) == some v)
    | _ => false

/-- Where the body of a function begins: at its entry, or after the jump to what has taken its place (`:slot`). -/
def start (C : Ctx) (f : Nat) (d : Fun) : Option Nat :=
  match d.slot with
  | none => some (C.entry f)
  | some c => match C.code (C.entry f) with
    | some (.slot n c', nx) => if c' = c ∧ n = (if C.link then C.dip else 0) then some nx else none
    | _ => none

def checkFun (C : Ctx) (f : Nat) (d : Fun) : Bool :=
  d.at'.all (fun a => a == C.entry f || match C.code a with | some (.jmp t, _) => t == C.entry f | _ => false) &&
  (!C.link || touches C.code C.dip (C.entry f)) && d.params.head? == some tu64 && d.params.all IntTy.fine && d.outs.all IntTy.fine &&
  match start C f d with | none => false | some pc => checkBody C pc d

def checkCode (C : Ctx) : Bool := C.prog.zipIdx.all fun (d, f) => checkFun C f d

/-- The same, a thread for each function. -/
def checkAll (C : Ctx) : { b : Bool // b = checkCode C } :=
  ⟨(C.prog.zipIdx.map fun (d, f) => Task.spawn fun _ => checkFun C f d).all Task.get, by simp [checkCode, List.all_map, Task.spawn, Function.comp_def]⟩

end Ki.Code
