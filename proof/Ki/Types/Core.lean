/-!
# What the types of Ki promise

A small language with the forms of Ki in which every step names its types, what it does (`eval`), and what its types are (`infer`).
`eval` says `stuck` where a program would take one thing for another: a number for a pointer, an array of bytes for one of words, a
part of a variant that is not there. `Ki.Types.checked_never_stuck` (Sound.lean) says that a program `infer` accepts never gets there.

What it does not speak of: that a reference is unique, and that what it leads to is still there. Where a reference leads to nothing
any more (the variant it pointed into was written over) `eval` says `gone`.
-/
namespace Ki.Types

/-- A type. `data` and `fn` are numbers in tables (`Decls`): a type with parameters is there once for each use. -/
inductive T where
  /-- an integer of `w` bits, with a sign or without -/
  | num (w : Nat) (s : Bool)
  | bool | unit
  | float (w : Nat)
  /-- a reference; `u`: a unique one -/
  | ref (u : Bool) (t : T)
  /-- an array (`str` is one of bytes) -/
  | arr (t : T)
  | own (t : T)
  | data (k : Nat)
  | fn (k : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Sig where
  ps : List T
  out : T
  /-- the errors it may end with -/
  errs : List T
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The types a program declares: of each struct (one variant) or enum the parts of each variant; the function types. -/
structure Decls where
  datas : Array (Array (List T))
  fns : Array Sig

def Decls.parts (D : Decls) (k tag : Nat) : Option (List T) := (D.datas[k]?).bind (·[tag]?)

/-- What a pointer of the type leads to. -/
def T.to : T → Option T | .ref _ t | .own t => some t | _ => none

/-- A step into a value: part i of variant tag, or element i. -/
inductive Step where | part (tag i : Nat) | elem (i : Nat)
  deriving DecidableEq, Repr

inductive V where
  | int (n : Int) | bit (b : Bool) | unit | flt (n : Nat)
  | data (tag : Nat) (vs : List V)
  | arr (vs : List V)
  /-- a pointer: a cell of the memory and the way to the place in it -/
  | ptr (c : Nat) (p : List Step)
  /-- a part of an array: n elements from o on -/
  | cut (c : Nat) (p : List Step) (o n : Nat)
  | fn (f : Nat)
  deriving Inhabited

/-! ### Numbers -/

def half (w : Nat) : Int := 2 ^ (w - 1)
def inRange (w : Nat) (s : Bool) (n : Int) : Bool := if s then decide (-(half w) ≤ n) && decide (n < half w) else decide (0 ≤ n) && decide (n < 2 ^ w)
def wrap (w : Nat) (s : Bool) (n : Int) : Int := if s then (n + half w) % 2 ^ w - half w else n % 2 ^ w

inductive Op where | add | sub | mul | div | mod | wadd | wsub | wmul | band | bor | bxor | shl | shr
  deriving DecidableEq, Repr

/-- What the operation gives; `none`: it stops the program. -/
def arith (o : Op) (w : Nat) (s : Bool) (x y : Int) : Option Int :=
  let fit := fun n => if inRange w s n then some n else none
  let bits := fun (f : BitVec w → BitVec w → BitVec w) => some (wrap w s ((f (BitVec.ofInt w x) (BitVec.ofInt w y)).toNat : Int))
  match o with
  | .add => fit (x + y) | .sub => fit (x - y) | .mul => fit (x * y)
  | .div => if y = 0 then none else fit (x.tdiv y)
  | .mod => if y = 0 then none else fit (x.tmod y)
  | .wadd => some (wrap w s (x + y)) | .wsub => some (wrap w s (x - y)) | .wmul => some (wrap w s (x * y))
  | .band => bits (· &&& ·) | .bor => bits (· ||| ·) | .bxor => bits (· ^^^ ·)
  | .shl => some (wrap w s (x * 2 ^ (y % w).toNat))
  | .shr => some (wrap w s (x / 2 ^ (y % w).toNat))

inductive Cmp where | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

def Cmp.of (c : Cmp) (x y : Int) : Bool := match c with
  | .lt => decide (x < y) | .le => decide (x ≤ y) | .gt => decide (y < x) | .ge => decide (y ≤ x) | .eq => decide (x = y) | .ne => decide (x ≠ y)

/-! ### Steps with nothing inside; the operands are variables, counted from the last one made -/

/-- What the language gives and is not looked into: it answers with some value of the type said. -/
inductive Prim where
  | fop | fcmp | conv | flit
  /-- a call of something outside: the system, the machine -/
  | ext (name : String)
  | dot | mapFile | viewAs | loadFn | setSlot | device
  /-- read or write a register of a device -/
  | mmioLoad | mmioStore
  /-- may memory end here, or a guard? -/
  | coin
  deriving DecidableEq, Repr

inductive Leaf where
  | var (i : Nat)
  | lit (w : Nat) (s : Bool) (n : Int) | bit (b : Bool) | unit
  | fn (f k : Nat)
  | ar (o : Op) (w : Nat) (s : Bool) (i j : Nat)
  | cmp (c : Cmp) (w : Nat) (s : Bool) (i j : Nat) | eqb (c : Cmp) (i j : Nat)
  /-- `cast` (chk) and `cast%` between integers; from `bool` -/
  | cast (chk : Bool) (w : Nat) (s : Bool) (w' : Nat) (s' : Bool) (i : Nat) | b2n (w : Nat) (s : Bool) (i : Nat)
  | prim (k : Prim) (js : List Nat) (t : T)
  | mk (k tag : Nat) (js : List Nat)
  /-- lend: a pointer as a reference, unique or not -/
  | lend (u : Bool) (i : Nat)
  /-- a new cell; own: on the heap -/
  | new (own : Bool) (i : Nat) | newArr (own : Bool) (i j : Nat) | arrOf (t : T) (js : List Nat)
  /-- the bytes of a string written out -/
  | str (bs : List UInt8)
  | load (i : Nat) | store (i j : Nat) | swap (i j : Nat)
  | field (i f : Nat) | at (i j : Nat) | len (i : Nat) | slice (i j k : Nat) | grow (i j k : Nat)
  deriving Repr

mutual
inductive E where
  | leaf (l : Leaf)
  /-- a, then b with its value -/
  | bind (a b : E)
  | ite (i : Nat) (a b : E)
  | loop (js : List Nat) (b : E)
  | recur (js : List Nat) (t : T)
  | call (f : Nat) (js : List Nat) | callv (i : Nat) (js : List Nat)
  /-- take a value apart (`r`: behind a reference); d: what the arms left out do; t: what all of it gives -/
  | sw (r : Bool) (i : Nat) (arms : Arms) (d : E) (t : T)
  /-- raise the variable, of type u, where a t is wanted -/
  | raise (i : Nat) (u t : T)
  | try (t : T) (e h : E)
  | halt (t : T)
inductive Arms where
  | nil | arm (b : E) (r : Arms) | skip (r : Arms)
end

def Arms.get : Arms → Nat → Option (Option E)
  | .nil, _ => none
  | .arm b _, 0 => some (some b) | .skip _, 0 => some none
  | .arm _ r, n + 1 | .skip r, n + 1 => r.get n

def Arms.size : Arms → Nat | .nil => 0 | .arm _ r | .skip r => r.size + 1

structure Fn where
  sig : Sig
  body : E

structure Prog where
  D : Decls
  fns : Array Fn
  /-- what is called outside, as the program declares it -/
  exts : List (String × Sig)

/-! ### What a program does -/

mutual
/-- What lies at the end of the way. -/
def V.at : V → List Step → Option V
  | v, [] => some v
  | .data g vs, .part g' i :: p => if g = g' then V.nth vs i p else none
  | .arr vs, .elem i :: p => V.nth vs i p
  | _, _ => none
def V.nth : List V → Nat → List Step → Option V
  | [], _, _ => none
  | v :: _, 0, p => v.at p
  | _ :: vs, i + 1, p => V.nth vs i p
end

/-- The value with x at the end of the way. -/
def V.put : V → List Step → V → Option V
  | _, [], x => some x
  | .data g vs, .part g' i :: p, x => if g = g' then match vs[i]? with | some v => (v.put p x).map fun w => .data g (vs.set i w) | none => none else none
  | .arr vs, .elem i :: p, x => match vs[i]? with | some v => (v.put p x).map fun w => .arr (vs.set i w) | none => none
  | _, _, _ => none

structure St where
  mem : List V
  /-- how many questions were asked of the world -/
  asked : Nat := 0

inductive Res where
  | ok (v : V) | err (t : T) (v : V) | again (vs : List V)
  /-- a check stopped it; the reference leads nowhere; no more steps were given -/
  | stop | gone | out
  /-- one thing was taken for another -/
  | stuck

/-- The world: what it answers to a question, and what the memory is then; `none`: the program ends there. -/
abbrev World := Nat → Prim → List V → T → List V → Option (V × List V)

def St.at (s : St) (c : Nat) (p : List Step) : Option V := (s.mem[c]?).bind (·.at p)
def St.put (s : St) (c : Nat) (p : List Step) (x : V) : Option St := do
  let v ← s.mem[c]?
  let w ← v.put p x
  return { s with mem := s.mem.set c w }
def St.new (s : St) (v : V) : Res × St := (.ok (.ptr s.mem.length []), { s with mem := s.mem ++ [v] })

def pick (ρ : List V) : List Nat → Option (List V)
  | [] => some []
  | j :: js => match ρ[j]?, pick ρ js with | some v, some vs => some (v :: vs) | _, _ => none

/-- Of the array v refers to: cell, way, first element, how many. -/
def V.span (s : St) : V → Option (Option (Nat × List Step × Nat × Nat))
  | .ptr c p => match s.at c p with | some (.arr vs) => some (some (c, p, 0, vs.length)) | some _ => none | none => some none
  | .cut c p o n => some (some (c, p, o, n))
  | _ => none

def leaf (W : World) (ρ : List V) (s : St) : Leaf → Res × St
  | .var i => match ρ[i]? with | some v => (.ok v, s) | none => (.stuck, s)
  | .lit _ _ n => (.ok (.int n), s) | .bit b => (.ok (.bit b), s) | .unit => (.ok .unit, s)
  | .fn f _ => (.ok (.fn f), s)
  | .ar o w g i j => match ρ[i]?, ρ[j]? with
    | some (.int x), some (.int y) => match arith o w g x y with | some n => (.ok (.int n), s) | none => (.stop, s)
    | _, _ => (.stuck, s)
  | .cmp c _ _ i j => match ρ[i]?, ρ[j]? with | some (.int x), some (.int y) => (.ok (.bit (c.of x y)), s) | _, _ => (.stuck, s)
  | .eqb c i j => match ρ[i]?, ρ[j]? with | some (.bit x), some (.bit y) => (.ok (.bit (c.of x.toNat y.toNat)), s) | _, _ => (.stuck, s)
  | .cast chk _ _ w g i => match ρ[i]? with
    | some (.int x) => if chk then (if inRange w g x then (.ok (.int x), s) else (.stop, s)) else (.ok (.int (wrap w g x)), s)
    | _ => (.stuck, s)
  | .b2n w g i => match ρ[i]? with | some (.bit x) => (.ok (.int (wrap w g x.toNat)), s) | _ => (.stuck, s)
  | .prim k js t => match pick ρ js with
    | some vs => match W s.asked k vs t s.mem with
      | some (v, m) => (.ok v, { mem := m, asked := s.asked + 1 })
      | none => (.stop, s)
    | none => (.stuck, s)
  | .mk _ g js => match pick ρ js with | some vs => (.ok (.data g vs), s) | none => (.stuck, s)
  | .lend _ i => match ρ[i]? with
    | some (.ptr c p) => (.ok (.ptr c p), s) | some (.cut c p o n) => (.ok (.cut c p o n), s) | _ => (.stuck, s)
  | .new _ i => match ρ[i]? with | some v => s.new v | none => (.stuck, s)
  | .newArr _ i j => match ρ[i]?, ρ[j]? with | some (.int n), some v => s.new (.arr (List.replicate n.toNat v)) | _, _ => (.stuck, s)
  | .arrOf _ js => match pick ρ js with | some vs => s.new (.arr vs) | none => (.stuck, s)
  | .str bs => s.new (.arr (bs.map fun b => .int b.toNat))
  | .load i => match ρ[i]? with
    | some (.ptr c p) => match s.at c p with | some v => (.ok v, s) | none => (.gone, s)
    | _ => (.stuck, s)
  | .store i j => match ρ[i]?, ρ[j]? with
    | some (.ptr c p), some v => match s.put c p v with | some s => (.ok .unit, s) | none => (.gone, s)
    | _, _ => (.stuck, s)
  | .swap i j => match ρ[i]?, ρ[j]? with
    | some (.ptr c p), some v => match s.at c p, s.put c p v with | some w, some s => (.ok w, s) | _, _ => (.gone, s)
    | _, _ => (.stuck, s)
  | .field i f => match ρ[i]? with | some (.ptr c p) => (.ok (.ptr c (p ++ [.part 0 f])), s) | _ => (.stuck, s)
  | .at i j => match ρ[i]?, ρ[j]? with
    | some a, some (.int x) => match a.span s with
      | some (some (c, p, o, n)) => if x.toNat < n then (.ok (.ptr c (p ++ [.elem (o + x.toNat)])), s) else (.stop, s)
      | some none => (.gone, s) | none => (.stuck, s)
    | _, _ => (.stuck, s)
  | .len i => match ρ[i]? with
    | some a => match a.span s with
      -- (no array is longer than a number can say)
      | some (some (_, _, _, n)) => if inRange 64 false n then (.ok (.int n), s) else (.stop, s)
      | some none => (.gone, s) | none => (.stuck, s)
    | _ => (.stuck, s)
  | .slice i j k => match ρ[i]?, ρ[j]?, ρ[k]? with
    | some a, some (.int x), some (.int m) => match a.span s with
      | some (some (c, p, o, n)) => if x.toNat + m.toNat ≤ n then (.ok (.cut c p (o + x.toNat) m.toNat), s) else (.stop, s)
      | some none => (.gone, s) | none => (.stuck, s)
    | _, _, _ => (.stuck, s)
  | .grow i j k => match ρ[i]?, ρ[j]?, ρ[k]? with
    | some (.ptr c p), some (.int n), some x => match s.at c p with
      | some (.arr vs) => match s.put c p (.arr (vs ++ List.replicate (n.toNat - vs.length) x)) with | some s => (.ok .unit, s) | none => (.gone, s)
      | some _ => (.stuck, s) | none => (.gone, s)
    -- (a part of an array does not grow)
    | some (.cut ..), some (.int _), some _ => (.stop, s)
    | _, _, _ => (.stuck, s)

mutual
/-- What the program comes to within n steps, with the variables ρ (the last one made first). -/
def eval (P : Prog) (W : World) : Nat → List V → St → E → Res × St
  | 0, _, s, _ => (.out, s)
  | n + 1, ρ, s, e => match e with
    | .leaf l => leaf W ρ s l
    | .bind a b => match eval P W n ρ s a with
      | (.ok v, s) => eval P W n (v :: ρ) s b
      | r => r
    | .ite i a b => match ρ[i]? with
      | some (.bit true) => eval P W n ρ s a | some (.bit false) => eval P W n ρ s b | _ => (.stuck, s)
    | .loop js b => match pick ρ js with | some vs => rounds P W n ρ s vs b | none => (.stuck, s)
    | .recur js _ => match pick ρ js with | some vs => (.again vs, s) | none => (.stuck, s)
    | .call f js => match pick ρ js with | some vs => run P W n s f vs | none => (.stuck, s)
    | .callv i js => match ρ[i]?, pick ρ js with | some (.fn f), some vs => run P W n s f vs | _, _ => (.stuck, s)
    | .sw false i arms d _ => match ρ[i]? with
      | some (.data g vs) => match arms.get g with
        | some (some b) => eval P W n (vs ++ ρ) s b | some none => eval P W n ρ s d | none => (.stuck, s)
      | _ => (.stuck, s)
    | .sw true i arms d _ => match ρ[i]? with
      | some (.ptr c p) => match s.at c p with
        | some (.data g vs) => match arms.get g with
          | some (some b) => eval P W n ((List.range vs.length).map (fun i => .ptr c (p ++ [.part g i])) ++ ρ) s b
          | some none => eval P W n ρ s d | none => (.stuck, s)
        | some _ => (.stuck, s) | none => (.gone, s)
      | _ => (.stuck, s)
    | .raise i u _ => match ρ[i]? with | some v => (.err u v, s) | none => (.stuck, s)
    | .try t e h => match eval P W n ρ s e with
      | (.err u v, s) => if u = t then eval P W n (v :: ρ) s h else (.err u v, s)
      | r => r
    | .halt _ => (.stop, s)
/-- The rounds of a loop, the next one with the variables vs. -/
def rounds (P : Prog) (W : World) : Nat → List V → St → List V → E → Res × St
  | 0, _, s, _, _ => (.out, s)
  | n + 1, ρ, s, vs, b => match eval P W n (vs ++ ρ) s b with
    | (.again us, s) => rounds P W n ρ s us b
    | r => r
/-- A call of function f. -/
def run (P : Prog) (W : World) : Nat → St → Nat → List V → Res × St
  | 0, s, _, _ => (.out, s)
  | n + 1, s, f, vs => match P.fns[f]? with
    | some g => match eval P W n vs s g.body with | (.again _, s) => (.stuck, s) | r => r
    | none => (.stuck, s)
end

/-! ### The types -/

def picks (Γ : List T) : List Nat → Option (List T)
  | [] => some []
  | j :: js => match Γ[j]?, picks Γ js with | some t, some ts => some (t :: ts) | _, _ => none

/-- An array is no value: it lies in a cell of its own. -/
def T.sized : T → Bool | .arr _ => false | _ => true

def T.isNum : T → Bool | .num .. | .bool | .unit => true | _ => false

/-- A sum of products: of two arrays of one kind, or of parts of them; of blocks of bytes, each with its scale. -/
def dotOk (ts : List T) (t : T) : Bool :=
  let sum := fun (a b : T) => a = b && match a with | .float w => t = .float w | a => a = .num 8 true && t = .num 32 true
  let n := T.num 64 false; let i8 := T.num 8 true; let f := T.float 32
  match ts with
  | [.ref _ (.arr a), .ref _ (.arr b)] => sum a b
  | [.ref _ (.arr a), i, .ref _ (.arr b), j, m] => sum a b && [i, j, m] = [n, n, n]
  | [.ref _ (.arr a), i, k, .ref _ (.arr b), j, .ref _ (.arr c), l, m] => t = f && a = .num 8 false && b = i8 && c = f && [i, k, j, l, m] = [n, n, n, n, n]
  | [.ref _ (.arr a), i, .ref _ (.arr b), j, .ref _ (.arr c), k, .ref _ (.arr d), l, m] => t = f && (a = i8 || a = .num 8 false) && b = f && c = i8 && d = f && [i, j, k, l, m] = [n, n, n, n, n]
  | _ => false

/-- May the language be asked this, with operands ts, for an answer of type t? -/
def primOk (P : Prog) (k : Prim) (ts : List T) (t : T) : Bool :=
  match k, ts, t with
  | .fop, .float w :: r, .float u => w = u && r.all (· = .float w)
  | .flit, [], .float _ => true
  | .fcmp, [.float w, .float u], .bool => w = u
  | .conv, [.float _], .float _ | .conv, [.float _], .num .. | .conv, [.num ..], .float _ | .conv, [.bool], .float _ => true
  | .ext n, ts, t => match P.exts.lookup n with | some g => g.ps = ts && g.out = t | none => false
  | .dot, ts, t => dotOk ts t
  | .mapFile, [.num 64 false, .num 64 false, .num 64 false], .ref _ (.arr (.num 8 false)) => true
  -- bytes seen as numbers; what lies in them is told by the world each time they are read
  | .viewAs, [.ref u (.arr (.num 8 false)), .num 64 false, .num 64 false], .ref v (.arr (.num ..))
  | .viewAs, [.ref u (.arr (.num 8 false)), .num 64 false, .num 64 false], .ref v (.arr (.float _)) => u || !v
  | .loadFn, [.ref _ (.arr (.num 8 false))], .fn _ => true
  | .setSlot, [.fn a, .fn b], .unit => a = b
  | .device, [.num 64 false], .ref true u => match u with
    | .num .. | .bool | .float _ => true
    | .data k => match P.D.datas[k]? with | some #[ts] => ts.all T.isNum | _ => false
    | _ => false
  | .mmioLoad, [.ref _ t], u => t = u && t.isNum
  | .mmioStore, [.ref true t, u], .unit => t = u && t.isNum
  | .coin, [], .bool => true
  | _, _, _ => false

def inferLeaf (P : Prog) (Γ : List T) : Leaf → Option T
  | .var i => Γ[i]?
  | .lit w g n => if inRange w g n then some (.num w g) else none
  | .bit _ => some .bool | .unit => some .unit
  | .fn f k => match P.fns[f]?, P.D.fns[k]? with | some a, some b => if a.sig = b then some (.fn k) else none | _, _ => none
  | .ar _ w g i j => if Γ[i]? = some (.num w g) && Γ[j]? = some (.num w g) then some (.num w g) else none
  | .cmp _ w g i j => if Γ[i]? = some (.num w g) && Γ[j]? = some (.num w g) then some .bool else none
  | .eqb _ i j => if Γ[i]? = some .bool && Γ[j]? = some .bool then some .bool else none
  | .cast _ w g w' g' i => if Γ[i]? = some (.num w g) then some (.num w' g') else none
  | .b2n w g i => if Γ[i]? = some .bool then some (.num w g) else none
  | .prim k js t => match picks Γ js with | some ts => if primOk P k ts t then some t else none | none => none
  | .mk k g js => match P.D.parts k g, picks Γ js with | some ps, some ts => if ps = ts then some (.data k) else none | _, _ => none
  | .lend u i => match Γ[i]? with
    | some (.ref v t) => if v || !u then some (.ref u t) else none
    | some (.own t) => some (.ref u t) | _ => none
  | .new own i => match Γ[i]? with | some t => if t.sized then some (if own then .own t else .ref true t) else none | none => none
  | .newArr own i j => match Γ[i]?, Γ[j]? with
    | some (.num 64 false), some t => if t.sized then some (if own then .own (.arr t) else .ref true (.arr t)) else none | _, _ => none
  | .arrOf t js => match picks Γ js with | some ts => if t.sized && ts.all (· = t) then some (.ref false (.arr t)) else none | none => none
  | .str _ => some (.ref false (.arr (.num 8 false)))
  | .load i => match Γ[i]?.bind T.to with | some t => if t.sized then some t else none | none => none
  | .store i j => match Γ[i]?, Γ[j]? with | some (.ref true t), some u => if t = u && t.sized then some .unit else none | _, _ => none
  | .swap i j => match Γ[i]?, Γ[j]? with | some (.ref true t), some u => if t = u && t.sized then some t else none | _, _ => none
  | .field i f => match Γ[i]? with
    | some (.ref u (.data k)) => (P.D.parts k 0).bind fun ts => (ts[f]?).map (.ref u)
    | _ => none
  | .at i j => match Γ[i]?, Γ[j]? with | some (.ref u (.arr t)), some (.num 64 false) => some (.ref u t) | _, _ => none
  | .len i => match Γ[i]?.bind T.to with | some (.arr _) => some (.num 64 false) | _ => none
  | .slice i j k => match Γ[i]? with
    | some (.ref u (.arr t)) => if Γ[j]? = some (.num 64 false) && Γ[k]? = some (.num 64 false) then some (.ref u (.arr t)) else none | _ => none
  | .grow i j k => match Γ[i]? with
    | some (.ref true (.arr t)) => if Γ[j]? = some (.num 64 false) && Γ[k]? = some t then some .unit else none
    | _ => none

def same (a b : Option T) : Option T := match a, b with | some t, some u => if t = u then some t else none | _, _ => none

mutual
/-- The type of e, with variables of the types Γ, in a loop whose variables have the types L, where the errors R may be raised. -/
def infer (P : Prog) (Γ : List T) (L : Option (List T)) (R : List T) : E → Option T
  | .leaf l => inferLeaf P Γ l
  | .bind a b => match infer P Γ none R a with | some t => infer P (t :: Γ) L R b | none => none
  | .ite i a b => if Γ[i]? = some .bool then same (infer P Γ L R a) (infer P Γ L R b) else none
  | .loop js b => match picks Γ js with | some ts => infer P (ts ++ Γ) (some ts) R b | none => none
  | .recur js t => match L, picks Γ js with | some ts, some us => if ts = us then some t else none | _, _ => none
  | .call f js => match P.fns[f]?, picks Γ js with
    | some g, some ts => if g.sig.ps = ts && g.sig.errs.all (R.contains ·) then some g.sig.out else none | _, _ => none
  | .callv i js => match Γ[i]?, picks Γ js with
    | some (.fn k), some ts => match P.D.fns[k]? with
      | some g => if g.ps = ts && g.errs.all (R.contains ·) then some g.out else none | none => none
    | _, _ => none
  | .sw r i arms d t => match Γ[i]? with
    | some (.data k) => if r then none else match P.D.datas[k]? with
      | some vs => if inferArms P Γ L R id t (infer P Γ L R d) vs.toList arms then some t else none | none => none
    | some (.ref u (.data k)) => if r then match P.D.datas[k]? with
      | some vs => if inferArms P Γ L R (.ref u) t (infer P Γ L R d) vs.toList arms then some t else none | none => none
      else none
    | _ => none
  | .raise i u t => if Γ[i]? = some u && R.contains u then some t else none
  | .try t e h => same (infer P Γ none (t :: R) e) (infer P (t :: Γ) L R h)
  | .halt t => some t
/-- Do all arms, one for each of the variants vs, give a t? w: what the parts are seen as; d: the type of what the arms left out do. -/
def inferArms (P : Prog) (Γ : List T) (L : Option (List T)) (R : List T) (w : T → T) (t : T) (d : Option T) : List (List T) → Arms → Bool
  | [], .nil => true
  | ts :: vs, .arm b r => infer P (ts.map w ++ Γ) L R b = some t && inferArms P Γ L R w t d vs r
  | _ :: vs, .skip r => d = some t && inferArms P Γ L R w t d vs r
  | _, _ => false
end

/-- Every function gives what its signature says. -/
def Prog.check (P : Prog) : Bool := P.fns.all fun f => infer P f.sig.ps none f.sig.errs f.body = some f.sig.out
end Ki.Types
