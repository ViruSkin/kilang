import Ki.Own.Core
import Ki.Code.Low
/-!
# Two readings of one text, and a check that they agree

`Ki.Own` tells what a program does with values and cells; `Ki.Code.Low` tells what the machine code does with words and bytes. Two readers make
the two from the text. Here a function of the one is laid beside its fellow of the other, and `agree` says yes only if they go the same way
step by step: which word stands for which value, which address for which place. `Ki.Join.Sound` says what that yes is worth.

What it has no word for makes it say no: a value of a struct or an enum outside memory, what makes or frees memory, an error, a call of
something outside, threads. Of a function with these, and of one that calls such a function, nothing is said here.
-/
namespace Ki.Join
open Ki.Own (T V Step E Leaf)
open Ki.Code (W)

/-- What the bytes of a value look like: its type without the regions. `ptr`: an address, w: one through which may be written; `other`: nothing is said of it. -/
inductive Sh where
  | num (w : Nat) (s : Bool) | bool | unit | ptr (w : Bool) (t : Sh) | arr (t : Sh) | data (k : Nat) | other
  deriving DecidableEq, Repr, Inhabited

def shape : T → Sh
  | .num w s => .num w s | .bool => .bool | .unit => .unit
  | .ref u _ t => .ptr u (shape t) | .own t => .ptr true (shape t) | .arr t => .arr (shape t) | .data k _ => .data k | .float _ | .fn _ => .other

/-- Is it told by one word? -/
def Sh.word : Sh → Bool | .num .. | .bool | .ptr .. => true | _ => false
/-- Numbers and truths. -/
def Sh.flat : Sh → Bool | .num .. | .bool => true | _ => false
def Sh.isArr : Sh → Bool | .arr _ => true | _ => false

/-- The structs of a program as they lie in memory: of each declared type its size and its fields, each with its place. An enum has no fields here. -/
structure Lay where
  size : Nat
  parts : List (Sh × Nat)
  deriving Repr, Inhabited, DecidableEq

abbrev Lays := Array Lay

def Sh.size (Λ : Lays) : Sh → Nat
  | .num w _ => w / 8 | .bool => 1 | .unit | .other => 0 | .ptr .. | .arr _ => 8 | .data k => (Λ[k]?.map Lay.size).getD 0

/-- Where the way p leads from the start of a t: to a value of what shape, how many bytes on. The elements of an array come after its length. -/
def way (Λ : Lays) : Sh → List Step → Option (Sh × Nat)
  | t, [] => some (t, 0)
  | .data k, .part 0 i :: p => match (Λ[k]?).bind (·.parts[i]?) with
    | some (u, o) => if u.isArr then none else (way Λ u p).map fun (x, q) => (x, o + q)
    | none => none
  | .arr t, .elem i :: p => if t.isArr then none else (way Λ t p).map fun (x, q) => (x, 8 + i * t.size Λ + q)
  | _, _ => none

/-- The fields lie one after the other and within the size. -/
def Lay.fits (Λ : Lays) (l : Lay) : Nat → List (Sh × Nat) → Bool
  | a, [] => decide (a ≤ l.size)
  | a, (t, o) :: r => decide (a ≤ o) && l.fits Λ (o + t.size Λ) r
/-- They are the fields the program declares. -/
def layOk (D : Own.Decls) (Λ : Lays) : Bool :=
  (List.range Λ.size).all fun k => match Λ[k]? with
    | some l => l.fits Λ 0 l.parts && (l.parts.isEmpty || match D.datas[k]? with | some a => decide (a.toList = [a.getD 0 []]) && decide ((a.getD 0 []).map shape = l.parts.map (·.1)) | none => false)
    | none => true

/-! ### The words of a function against its variables -/

/-- An address or another word: what the atom says, and so many more. -/
abbrev Adr := Code.Atom × Nat

/-- A variable: the shape of its value and the word that stands for it (`none`: there is none, or it is not known). -/
abbrev Ds := Sh × Option Adr

/-- What is known of the words made so far. The machine finds what a field leads to before it computes the operands that come after, so it runs ahead of
the program there; what it has found is kept here till the program asks for it. -/
structure Kn where
  /-- word i is this address -/
  sums : List (Nat × Adr) := []
  /-- at this address there is a pointer; it is word i, and leads to such a thing -/
  ptrs : List (Adr × Nat × Sh) := []
  /-- the element of the array at this address with this number, of so many bytes each, is at word i -/
  elems : List ((Adr × Adr × Nat) × Nat) := []
  deriving Repr, Inhabited

def ity (w : Nat) (s : Bool) : IntTy := ⟨w - 1, s⟩
def tru : IntTy := ⟨0, false⟩
def u64 : IntTy := ⟨63, false⟩
def wide (w : Nat) : Bool := w = 8 || w = 16 || w = 32 || w = 64
/-- The type of the word of a value. -/
def Sh.ty : Sh → Option IntTy
  | .num w s => if wide w then some (ity w s) else none | .bool => some tru | .ptr .. => some u64 | _ => none

def opOf : Own.Op → Op
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .wadd => .wadd | .wsub => .wsub | .wmul => .wmul
  | .band => .band | .bor => .bor | .bxor => .bxor | .shl => .shl | .shr => .shr
def cmpOf : Own.Cmp → Code.Cmp | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge | .eq => .eq | .ne => .ne

/-- The address that an atom is. -/
def Kn.res (K : Kn) (a : Code.Atom) : Adr := match a with
  | .var i => (K.sums.lookup i).getD (a, 0)
  | a => (a, 0)
def Kn.ptr (K : Kn) (x : Adr) : Option (Nat × Sh) := K.ptrs.lookup x

/-- Variable i, if it has a word. -/
def var (Γ : List Ds) (i : Nat) : Option (Sh × Adr) := match Γ[i]? with | some (t, some a) => if t.word then some (t, a) else none | _ => none
/-- Is variable i a value of shape t that a says? -/
def isAt (K : Kn) (Γ : List Ds) (i : Nat) (t : Sh) (a : Code.Atom) : Bool := var Γ i = some (t, K.res a)

/-- The words known to be addresses. -/
def bases (Γ : List Ds) (K : Kn) : List Code.Atom :=
  (Γ.filterMap fun | (.ptr .., some a) => some a.1 | _ => none) ++ K.ptrs.map (fun (_, i, _) => .var i) ++ K.elems.map fun (_, i) => .var i

/-- An address with a number added is an address: such code is run ahead. -/
def eat (Γ : List Ds) : Kn → Nat → Code.Exp → Kn × Nat × Code.Exp
  | K, n, .bind (.arith .wadd t c a (.lit o)) r =>
    let (b, q) := K.res a
    if t = u64 ∧ (bases Γ K).contains b ∧ q + o.toNat < 2 ^ 64 then eat Γ { K with sums := (n, b, q + o.toNat) :: K.sums } (n + 1) r else (K, n, .bind (.arith .wadd t c a (.lit o)) r)
  | K, n, c => (K, n, c)

/-- As a reference through which is not written, if not u. -/
def Sh.weak (u : Bool) : Sh → Sh | .ptr w t => .ptr (w && u) t | t => t

/-- The pointer to a t that lies at the address a: a word known already, or one that the code reads now. v: may what it leads to be written by this way?
The machine reads some of them twice. -/
def follow (K : Kn) (n : Nat) (c : Code.Exp) (a : Adr) (v w : Bool) (t : Sh) : Option (Ds × Kn × Nat × Code.Exp) :=
  let known := match K.ptr a with
    | some (j, u) => if u = .ptr w t then some ((.ptr (w && v) t, some (.var j, 0)), K, n, c) else none
    | none => none
  match c with
  | .bind (.load u b) r => if u = u64 ∧ K.res b = a then match K.ptr a with
    -- (it is the same word again)
    | some (j, u) => if u = .ptr w t then some ((.ptr (w && v) t, some (.var j, 0)), { K with sums := (n, .var j, 0) :: K.sums }, n + 1, r) else none
    | none => some ((.ptr (w && v) t, some (.var n, 0)), { K with ptrs := (a, n, .ptr w t) :: K.ptrs }, n + 1, r) else known
  | _ => known

/-- The first address in the code of which S says that the bytes bs lie there (a guess at which of them is meant). -/
def seek (S : Nat → List UInt8 → Bool) (bs : List UInt8) : Code.Exp → Option W :=
  let ats := fun (as : List Code.Atom) => as.findSome? fun | .lit w => if S w.toNat bs then some w else none | _ => none
  let rec go : Code.Exp → Option W
    | .bind x r => (go x).orElse fun _ => go r
    | .ite _ x y => (go x).orElse fun _ => go y
    | .loop _ is x => (ats is).orElse fun _ => go x
    | .try x y => (go x).orElse fun _ => go y
    | .ret as | .recur as | .call _ as | .callv _ _ as | .piece _ as => ats as
    | .load _ a | .within _ a _ => ats [a]
    | .arith _ _ _ a b | .store _ a b => ats [a, b]
    | .move a b _ => ats [a, b]
    | _ => none
  go

/-- One step: the value it gives, how many words there are then, what of the code is left. n: how many words there are; c: the code from here on. -/
def leaf (Λ : Lays) (S : Nat → List UInt8 → Bool) (Γ : List Ds) (K : Kn) (n : Nat) (c : Code.Exp) : Leaf → Option (Ds × Kn × Nat × Code.Exp)
  | .var i => (Γ[i]?).map fun δ => (δ, K, n, c)
  | .weak u _ i => (Γ[i]?).map fun δ => ((δ.1.weak u, δ.2), K, n, c)
  | .str bs => (seek S bs c).bind fun w => if S w.toNat bs then some ((.ptr false (.arr (.num 8 false)), some (.lit w, 0)), K, n, c) else none
  | .lit w s k => if wide w && Own.inRange w s k then some ((.num w s, some (.lit (BitVec.ofInt 64 k), 0)), K, n, c) else none
  | .bit b => some ((.bool, some (.lit (if b then 1 else 0), 0)), K, n, c)
  | .unit => some ((.unit, none), K, n, c)
  | .ar o w s i j => match c with
    | .bind (.arith o' t _ a b) r => if wide w ∧ o' = opOf o ∧ t = ity w s ∧ isAt K Γ i (.num w s) a ∧ isAt K Γ j (.num w s) b then some ((.num w s, some (.var n, 0)), K, n + 1, r) else none
    | _ => none
  | .cmp o w s i j => match c with
    | .bind (.cmp o' t a b) r => if wide w ∧ o' = cmpOf o ∧ t = ity w s ∧ isAt K Γ i (.num w s) a ∧ isAt K Γ j (.num w s) b then some ((.bool, some (.var n, 0)), K, n + 1, r) else none
    | _ => none
  | .eqb o i j => match c with
    | .bind (.cmp o' t a b) r => if o' = cmpOf o ∧ t = tru ∧ isAt K Γ i .bool a ∧ isAt K Γ j .bool b then some ((.bool, some (.var n, 0)), K, n + 1, r) else none
    -- `not`
    | .bind (.arith .bxor t _ a b) r => if (o = .eq ∧ b = .lit 1 ∧ isAt K Γ j .bool (.lit 0)) ∧ t = tru ∧ isAt K Γ i .bool a then some ((.bool, some (.var n, 0)), K, n + 1, r) else none
    | _ => none
  | .cast chk w s w' s' i => match c with
    | .bind (.cast t u _ a) r => if chk ∧ wide w ∧ wide w' ∧ t = ity w s ∧ u = ity w' s' ∧ isAt K Γ i (.num w s) a then some ((.num w' s', some (.var n, 0)), K, n + 1, r) else none
    | .bind (.wrap t u a) r => if !chk ∧ wide w ∧ wide w' ∧ t = ity w s ∧ u = ity w' s' ∧ isAt K Γ i (.num w s) a then some ((.num w' s', some (.var n, 0)), K, n + 1, r) else none
    | _ => none
  | .b2n w s i => match c with
    | .bind (.cast t u _ a) r => if wide w ∧ t = tru ∧ u = ity w s ∧ isAt K Γ i .bool a then some ((.num w s, some (.var n, 0)), K, n + 1, r) else none
    | .bind (.wrap t u a) r => if wide w ∧ t = tru ∧ u = ity w s ∧ isAt K Γ i .bool a then some ((.num w s, some (.var n, 0)), K, n + 1, r) else none
    | _ => none
  | .load i => match var Γ i with
    | some (.ptr v (.ptr w t), a) => follow K n c a v w t
    | some (.ptr _ t, a) => match c with
      | .bind (.load u b) r => if t.flat ∧ t.ty = some u ∧ K.res b = a then some ((t, some (.var n, 0)), K, n + 1, r) else none
      | _ => none
    | _ => none
  | .through i => match var Γ i with
    | some (.ptr v (.ptr w t), a) => follow K n c a v w t
    | _ => none
  | .store i j => match var Γ i, c with
    | some (.ptr true t, a), .bind (.store u b v) r => if t.flat ∧ t.ty = some u ∧ K.res b = a ∧ isAt K Γ j t v then some ((.unit, none), K, n, r) else none
    | _, _ => none
  | .field i f => match var Γ i with
    | some (.ptr w (.data k), a, o) => match (Λ[k]?).bind (·.parts[f]?) with
      | some (t, q) => if t.isArr then none else some ((.ptr w t, some (a, o + q)), K, n, c)
      | none => none
    | _ => none
  | .at i j => match var Γ i, var Γ j with
    | some (.ptr v (.arr t), a), some (.num 64 false, x) =>
      let known := match K.elems.lookup (a, x, t.size Λ) with | some w => if t.isArr then none else some ((.ptr v t, some (.var w, 0)), K, n, c) | none => none
      match c with
      | .bind (.within _ a' x') (.bind (.arith .wadd t1 _ a1 e) (.bind (.arith .wmul t2 _ x1 z) (.bind (.arith .wadd t3 _ b o) r))) =>
        if t.isArr = false ∧ K.res a' = a ∧ K.res x' = x ∧ t1 = u64 ∧ K.res a1 = a ∧ e = .lit 8 ∧ t2 = u64 ∧ K.res x1 = x ∧ z = .lit (BitVec.ofNat 64 (t.size Λ)) ∧ t3 = u64 ∧ b = .var n ∧ o = .var (n + 1) then
          some ((.ptr v t, some (.var (n + 2), 0)), { K with elems := ((a, x, t.size Λ), n + 2) :: K.elems }, n + 3, r) else known
      | _ => known
    | _, _ => none
  | .len i => match var Γ i, c with
    | some (.ptr _ (.arr _), a), .bind (.load u b) r => if u = u64 ∧ K.res b = a then some ((.num 64 false, some (.var n, 0)), K, n + 1, r) else none
    | _, _ => none
  | _ => none

/-- Two ways that come to one place: `none` is a way that comes to no end. -/
def join : Option Sh → Option Sh → Option (Option Sh)
  | none, t | t, none => some t
  | some t, some u => if t = u then some (some t) else none

/-- The words that code ends with, if it does. -/
def ends : Code.Exp → Option Nat
  | .ret as => some as.length | .bind _ r => ends r | .ite _ x y => (ends x).orElse fun _ => ends y | .loop _ _ b => ends b | _ => none

/-- A value that comes back in words from the n-th on. -/
def back (t : Option Sh) (n : Nat) : Ds := match t with | some t => (t, if t.word then some (.var n, 0) else none) | none => (.other, none)
def Sh.words (t : Sh) : Nat := if t.word then 1 else 0

/-- Code that ends here with the value δ, the first of k words (the others tell the machine where memory is free). -/
def done (K : Kn) (δ : Ds) (k : Nat) : Code.Exp → Option (Option Sh)
  | .ret as => match δ with
    | (t, some x) => match as with | a :: _ => if as.length = k ∧ t.word ∧ K.res a = x then some (some t) else none | _ => none
    | (t, none) => if as.length = k ∧ t = .unit then some (some .unit) else none
  | _ => none

/-- Each of the variables js has the shape and the word that is said. -/
def alike (K : Kn) (Γ : List Ds) : List Nat → List Sh → List Code.Atom → Bool
  | [], [], [] => true
  | j :: js, t :: ts, a :: as => isAt K Γ j t a && alike K Γ js ts as
  | _, _, _ => false

/-- The functions known to be fellows: number in the one, number in the other, shapes of parameters and result, and how many words more than one the code
takes before those of the parameters and gives after that of the result (they say where memory is free: nothing is asked of them). -/
abbrev Pairs := List (Nat × Nat × List Sh × Sh × Nat)

def call (F : Pairs) (Γ : List Ds) (K : Kn) (n : Nat) (f : Nat) (js : List Nat) : Code.Exp → Option (Ds × Nat × Code.Exp)
  | .bind (.call g as) r => match F.find? (fun p => p.1 = f ∧ p.2.1 = g) with
    | some (_, g', ps, out, x) => if g' = g ∧ as.length = 1 + x + ps.length ∧ alike K Γ js ps (as.drop (1 + x)) then some (back (some out) n, n + (out.words + x), r) else none
    | none => none
  | _ => none

/-- Variables of the shapes ts whose words are the n-th and those after it. -/
def made (n : Nat) (ts : List Sh) : List Ds := ts.zipIdx.map fun (t, i) => (t, some (.var (n + i), 0))

mutual
/-- The code goes on with what e does: its value, what is known then, how many words there are, what of the code is left. h: how deep to look. -/
def seq (Λ : Lays) (S : Nat → List UInt8 → Bool) (F : Pairs) : Nat → List Ds → Kn → Nat → Code.Exp → E → Option (Ds × Kn × Nat × Code.Exp)
  | 0, _, _, _, _, _ => none
  | h + 1, Γ, K, n, c, e => match e with
    | .leaf l => let (K, n, c) := eat Γ K n c; leaf Λ S Γ K n c l
    | .bind a b => match seq Λ S F h Γ K n c a with | some (δ, K, n, c) => seq Λ S F h (δ :: Γ) K n c b | none => none
    | .call f _ js => let (K, n, c) := eat Γ K n c; (call F Γ K n f js c).map fun (δ, n, c) => (δ, K, n, c)
    | .region b => seq Λ S F h Γ K n c b
    | .borrow u i b => match Γ[i]? with | some δ => seq Λ S F h ((δ.1.weak u, δ.2) :: Γ) K n c b | none => none
    | .ite .. | .loop .. | .halt _ => match eat Γ K n c with
      | (K, n, .bind x r) => let k := (ends x).getD 0; match tail Λ S F h Γ K n x k none e with
        | some t => some (back t n, K, n + k, r)
        | none => none
      | _ => none
    | _ => none
/-- The code does what e does, and ends with it, in k words; L: the variables of the loop around, and how many words come after theirs (where memory is free, again). The shape of the value; `none`: it never ends here. -/
def tail (Λ : Lays) (S : Nat → List UInt8 → Bool) (F : Pairs) : Nat → List Ds → Kn → Nat → Code.Exp → Nat → Option (List Sh × Nat) → E → Option (Option Sh)
  | 0, _, _, _, _, _, _, _ => none
  | h + 1, Γ, K, n, c, k, L, e => match e with
    | .bind a b => match seq Λ S F h Γ K n c a with | some (δ, K, n, c) => tail Λ S F h (δ :: Γ) K n c k L b | none => none
    | .region b => tail Λ S F h Γ K n c k L b
    | .borrow u i b => match Γ[i]? with | some δ => tail Λ S F h ((δ.1.weak u, δ.2) :: Γ) K n c k L b | none => none
    | .ite i a b => match eat Γ K n c with
      | (K, n, .ite x y z) => if isAt K Γ i .bool x then match tail Λ S F h Γ K n y k L a, tail Λ S F h Γ K n z k L b with | some t, some u => join t u | _, _ => none else none
      | _ => ending Λ S F h Γ K n c k e
    | .loop js b => match eat Γ K n c with
      | (K, n, .loop ts is x) => match js.mapM (var Γ) with
        | some vs => let y := ts.length - vs.length
          if is.length = vs.length + y ∧ alike K Γ js (vs.map (·.1)) (is.take vs.length) ∧ ts.map some = (vs.map (·.1)).map Sh.ty ++ List.replicate y (some u64) then
            tail Λ S F h (made n (vs.map (·.1)) ++ Γ) K (n + ts.length) x k (some (vs.map (·.1), y)) b else none
        | none => none
      | _ => ending Λ S F h Γ K n c k e
    | .recur js _ => match eat Γ K n c with
      | (K, _, .recur as) => match L with | some (ts, y) => if as.length = ts.length + y ∧ alike K Γ js ts (as.take ts.length) then some none else none | none => none
      | _ => none
    | .halt _ => match eat Γ K n c with | (_, _, .halt) => some none | _ => ending Λ S F h Γ K n c k e
    | e => ending Λ S F h Γ K n c k e
/-- e, and then the code ends with its value. -/
def ending (Λ : Lays) (S : Nat → List UInt8 → Bool) (F : Pairs) : Nat → List Ds → Kn → Nat → Code.Exp → Nat → E → Option (Option Sh)
  | 0, _, _, _, _, _, _ => none
  | h + 1, Γ, K, n, c, k, e => match seq Λ S F h Γ K n c e with
    | some (δ, K, n, c) => let (K, _, c) := eat (δ :: Γ) K n c; done K δ k c
    | none => none
end

/-- Function f of the one and g of the other are fellows. -/
def agree1 (Λ : Lays) (S : Nat → List UInt8 → Bool) (F : Pairs) (h : Nat) (P : Own.Prog) (Q : List Code.Fun) (p : Nat × Nat × List Sh × Sh × Nat) : Bool :=
  let (f, g, ps, out, x) := p
  match P.fns[f]?, Q[g]? with
  | some a, some b =>
    decide (a.sig.ps.length = ps.length ∧ b.params.map some = List.replicate (1 + x) (some u64) ++ ps.map Sh.ty ∧ b.outs.map some = (if out.word then [out.ty] else []) ++ List.replicate x (some u64) ∧
      (out.word ∨ out = .unit) ∧ ps.all Sh.word ∧ b.slot = none ∧ (b.heap = true → 0 < x) ∧ b.raises = false) &&
    match tail Λ S F h (made (1 + x) ps) {} (1 + x + ps.length) b.body (out.words + x) none a.body with | some (some t) => decide (t = out) | some none => true | none => false
  | _, _ => false

/-- The whole check. -/
def agree (Λ : Lays) (S : Nat → List UInt8 → Bool) (F : Pairs) (h : Nat) (P : Own.Prog) (Q : List Code.Fun) : Bool := layOk P.D Λ && F.all (agree1 Λ S F h P Q)

end Ki.Join
