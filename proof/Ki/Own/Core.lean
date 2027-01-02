/-!
# The types of Ki with regions, a core language over them, and what its programs do

A program is taken here as steps between variables. Memory is cells; a pointer is a cell and the way to a place in it. A cell lives until its region
ends, or until it is freed (`unbox`, `drop`). Three outcomes say that something went wrong which the types are there to rule out:
`stuck`: one thing was taken for another; `gone`: a pointer led to memory that is there no more.

Regions are numbers: 0 is `static`; in a function 1 .. n are those it is given, those it opens come after. While a program runs a region is the
depth at which it was opened, so a greater number ends earlier.
-/
namespace Ki.Own

inductive T where
  /-- an integer of `w` bits, with a sign or without -/
  | num (w : Nat) (s : Bool)
  | bool | unit
  | float (w : Nat)
  /-- a reference into region r; `u`: a unique one -/
  | ref (u : Bool) (r : Nat) (t : T)
  /-- an array; it is always a cell of its own -/
  | arr (t : T)
  | own (t : T)
  /-- a declared type, with regions for its parameters -/
  | data (k : Nat) (rs : List Nat)
  | fn (k : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Sig where
  /-- how many regions it is given -/
  rn : Nat
  ps : List T
  out : T
  /-- the errors it may end with -/
  errs : List T
  /-- the other effects -/
  effs : List String
  /-- (a, b): region a does not end before b -/
  outl : List (Nat × Nat)
  /-- (false, a): it makes memory in region a; (true, a): it works the registers of the device a. The reader sees to these. -/
  told : List (Bool × Nat) := []
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The types a program declares: the parts of each variant; whether values may be copied; the function types. -/
structure Decls where
  datas : Array (Array (List T))
  copies : Array Bool
  fns : Array Sig

/-- What region r is, where the regions 1, 2, ... are θ. -/
def rg (θ : List Nat) (r : Nat) : Nat := match r with | 0 => 0 | r + 1 => θ.getD r 0

def T.sub (θ : List Nat) : T → T
  | .ref u r t => .ref u (rg θ r) (t.sub θ) | .arr t => .arr (t.sub θ) | .own t => .own (t.sub θ)
  | .data k rs => .data k (rs.map (rg θ)) | t => t

/-- Does every region in it have a number up to n? -/
def T.upto (n : Nat) : T → Bool
  | .ref _ r t => decide (r ≤ n) && t.upto n | .arr t | .own t => t.upto n | .data _ rs => rs.all (· ≤ n) | _ => true

def Decls.parts (D : Decls) (k : Nat) (rs : List Nat) (tag : Nat) : Option (List T) :=
  ((D.datas[k]?).bind (·[tag]?)).map (·.map (T.sub rs))

/-- May a value of the type be copied? -/
def T.copy (D : Decls) : T → Bool
  | .ref u _ _ => !u | .own _ => false | .arr t => t.copy D | .data k _ => D.copies.getD k false | _ => true

/-- Is it a pointer? Unique or not, its region, what it leads to. -/
def T.pt : T → Option (Bool × Nat × T) | .ref u r t => some (u, r, t) | .own t => some (true, 0, t) | _ => none

/-- An array is no value: it lies in a cell of its own. -/
def T.sized : T → Bool | .arr _ => false | _ => true
/-- Arrays hold values that are none. -/
def T.cell : T → Bool | .arr t => t.sized | _ => true
def T.isNum : T → Bool | .num .. | .bool | .unit => true | _ => false

/-- A step into a value: part i of variant tag, or element i. -/
inductive Step where | part (tag i : Nat) | elem (i : Nat)
  deriving DecidableEq, Repr

inductive V where
  | int (n : Int) | bit (b : Bool) | unit | flt (n : Nat)
  | data (tag : Nat) (vs : List V)
  | arr (vs : List V)
  /-- a pointer: a cell of the memory and the way to the place in it -/
  | ptr (c : Nat) (p : List Step)
  /-- a part of the array that is cell c: n elements from o on -/
  | cut (c o n : Nat)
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
  -- (the machine divides, so it stops where the quotient does not fit)
  | .mod => if y = 0 ∨ inRange w s (x.tdiv y) = false then none else fit (x.tmod y)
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
  /-- a call of something outside: the system, the machine; what effects it is declared with -/
  | ext (name : String) (effs : List String)
  | dot | mapFile | viewAs | loadFn | setSlot | fnAddr | device
  /-- read or write a register of a device -/
  | mmioLoad | mmioStore
  /-- may memory end here, or a guard? -/
  | coin
  deriving DecidableEq, Repr

/-- What a new array is filled with: a value that is copied, or a variant that holds nothing. -/
inductive Fill where | var (j : Nat) | tag (k : Nat) (rs : List Nat) (g : Nat)
  deriving DecidableEq, Repr

inductive Leaf where
  /-- the value of a variable; what cannot be copied is moved -/
  | var (i : Nat)
  | lit (w : Nat) (s : Bool) (n : Int) | bit (b : Bool) | unit
  | fn (f k : Nat)
  | ar (o : Op) (w : Nat) (s : Bool) (i j : Nat)
  | cmp (c : Cmp) (w : Nat) (s : Bool) (i j : Nat) | eqb (c : Cmp) (i j : Nat)
  /-- `cast` (chk) and `cast%` between integers; from `bool` -/
  | cast (chk : Bool) (w : Nat) (s : Bool) (w' : Nat) (s' : Bool) (i : Nat) | b2n (w : Nat) (s : Bool) (i : Nat)
  | prim (k : Prim) (js : List Nat) (t : T)
  | mk (k : Nat) (rs : List Nat) (tag : Nat) (js : List Nat)
  /-- a reference as a shared one (if not u), or one of a region that ends earlier -/
  | weak (u : Bool) (r : Nat) (i : Nat)
  /-- a new cell: in region r, or on the heap; q: it is that of a variable, and no effect to tell of -/
  | new (q : Bool) (r : Option Nat) (t : T) (i : Nat) | newArr (q : Bool) (r : Option Nat) (t : T) (i : Nat) (x : Fill) | arrOf (r : Nat) (t : T) (js : List Nat)
  /-- the bytes of a string written out -/
  | str (bs : List UInt8)
  | load (i : Nat) | store (i j : Nat) | swap (i j : Nat)
  | field (i f : Nat) | at (i j : Nat) | len (i : Nat) | slice (i j k : Nat) | grow (i j : Nat) (x : Fill)
  /-- from a reference to a pointer: what that leads to -/
  | through (i : Nat)
  /-- take the value out of its cell and free that -/
  | unbox (i : Nat)
  /-- an array on the heap, of elements t, as a longer one, the new elements x: it lies elsewhere then, and where it lay is free -/
  | renew (t : T) (i j : Nat) (x : Fill)
  /-- free what it owns -/
  | drop (t : T) (i : Nat)
  deriving Repr

def Prim.effs : Prim → List String
  | .ext _ es => es | .device => ["dev"] | .loadFn | .setSlot => ["dyn"] | _ => []
/-- What the step does besides its value. Memory made in a region, and the registers of a device, are not told of here: for them one must be given the region. -/
def Leaf.effs : Leaf → List String
  | .prim k _ _ => k.effs | .new false none .. | .newArr false none .. | .renew .. => ["heap"] | _ => []

mutual
inductive E where
  | leaf (l : Leaf)
  /-- a, then b with its value -/
  | bind (a b : E)
  | ite (i : Nat) (a b : E)
  | loop (js : List Nat) (b : E)
  | recur (js : List Nat) (t : T)
  | call (f : Nat) (rs js : List Nat) | callv (i : Nat) (rs js : List Nat)
  /-- take a value apart (`r`: behind a reference); d: what the arms left out do; t: what all of it gives -/
  | sw (r : Bool) (k : Nat) (i : Nat) (arms : Arms) (d : E) (t : T)
  /-- raise the variable, of type u, where a t is wanted -/
  | raise (i : Nat) (u t : T)
  | try (t : T) (e h : E)
  | halt (t : T)
  /-- a new region, for as long as b runs -/
  | region (b : E)
  /-- a reference to what the pointer i leads to, unique or not, for as long as b runs -/
  | borrow (u : Bool) (i : Nat) (b : E)
  /-- the first j elements of the array i, and the others, as two arrays in b -/
  | split (i j : Nat) (b : E)
  /-- two branches that may run at the same time (here one runs after the other), each in a region of its own. js: the variables that are a's alone, ks: b's alone, zs: those that both only read -/
  | par (js ks zs : List Nat) (a b : E)
inductive Arms where
  | nil | arm (b : E) (r : Arms) | skip (r : Arms)
end

def Arms.get : Arms → Nat → Option (Option E)
  | .nil, _ => none
  | .arm b _, 0 => some (some b) | .skip _, 0 => some none
  | .arm _ r, n + 1 | .skip r, n + 1 => r.get n

/-- What is done with a value of kind k that is variant g with n parts, if it can have that many. -/
def Decls.arm (D : Decls) (k : Nat) (arms : Arms) (g n : Nat) : Option (Option E) :=
  if ((D.datas[k]?).bind (·[g]?)).map List.length = some n then arms.get g else none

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

/-- A cell: what is in it (`none`: it is there no more), the region it goes with, and the type it was made with: only the world looks at that. -/
structure Cell where
  v : Option V
  home : Nat
  ty : T

/-- What happened: an effect; a state the run came through; that cell c was made, and what it is owned by must free it; that an error was caught, when there were n cells.
No program knows of any but the first, only proofs look at them. -/
inductive Ev where | eff (e : String) | was (m : List Cell) | own (c : Nat) | caught (n : Nat)

structure St where
  mem : List Cell
  /-- how many questions were asked of the world -/
  asked : Nat := 0
  /-- what happened so far, the last first -/
  did : List Ev := []

inductive Res where
  | ok (v : V) | err (t : T) (v : V) | again (vs : List V)
  /-- a check stopped it; no more steps were given -/
  | stop | out
  /-- a pointer led to memory that is there no more -/
  | gone
  /-- one thing was taken for another -/
  | stuck

/-- The world: what it answers to a question, and what is in the cells then; `none`: the program ends there. -/
abbrev World := Nat → Prim → List V → T → List Cell → Option (V × List (Option V))

/-- What is taken down of a step, when there are n cells: its effects, and what it makes for an owner. -/
def Leaf.notes (l : Leaf) (n : Nat) : List Ev := (match l with | .new false none .. | .newArr false none .. | .renew .. => [.own n] | _ => []) ++ l.effs.map .eff
/-- Take down that an error was caught. -/
def St.catch (s : St) : St := { s with did := .caught s.mem.length :: s.did }
/-- Take down the state. -/
def St.note (s : St) : St := { s with did := .was s.mem :: s.did }
def St.at (s : St) (c : Nat) (p : List Step) : Option V := ((s.mem[c]?).bind (·.v)).bind (·.at p)
def St.put (s : St) (c : Nat) (p : List Step) (x : V) : Option St :=
  (s.mem[c]?).bind fun k => k.v.bind fun v => (v.put p x).map fun w => { s with mem := s.mem.set c { k with v := some w } }
def St.new (s : St) (r : Nat) (t : T) (v : V) : Res × St := (.ok (.ptr s.mem.length []), { s with mem := s.mem ++ [⟨some v, r, t⟩] })
def St.free (s : St) (c : Nat) : St := { s with mem := s.mem.modify c fun k => { k with v := none } }
/-- The regions from d on end. -/
def St.leave (s : St) (d : Nat) : St := { s with mem := s.mem.map fun k => if k.home ≥ d then { k with v := none } else k }

def pick (ρ : List V) : List Nat → Option (List V)
  | [] => some []
  | j :: js => match ρ[j]?, pick ρ js with | some v, some vs => some (v :: vs) | _, _ => none

/-- Of the array v refers to: cell, first element, how many. -/
def V.span (s : St) : V → Option (Option (Nat × Nat × Nat))
  | .ptr c [] => match s.at c [] with | some (.arr vs) => some (some (c, 0, vs.length)) | some _ => none | none => some none
  | .cut c o n => some (some (c, o, n))
  | _ => none

def Fill.val (ρ : List V) : Fill → Option V | .var j => ρ[j]? | .tag _ _ g => some (.data g [])

/-- Is a reference what the world answers with? Then it is one to a new cell. -/
def T.fresh : T → Option (Nat × T) | .ref _ r t => some (r, t) | _ => none

/-- Free all that the values own; `none`: the bound n of steps is reached. -/
def freeAll (D : Decls) : Nat → List (T × V) → St → Option (Res × St)
  | 0, _, _ => none
  | _ + 1, [], s => some (.ok .unit, s)
  | n + 1, (t, v) :: r, s => match t, v with
    | .own t, .ptr c [] => match s.at c [] with | some w => freeAll D n ((t, w) :: r) (s.free c) | none => some (.gone, s)
    | .own _, _ => some (.stuck, s)
    | .arr t, .arr vs => freeAll D n (vs.map (t, ·) ++ r) s
    | .data k rs, .data g vs => match D.parts k rs g with | some ts => freeAll D n (ts.zip vs ++ r) s | none => some (.stuck, s)
    | _, _ => freeAll D n r s

def leaf (P : Prog) (W : World) (θ : List Nat) (n : Nat) (ρ : List V) (s : St) : Leaf → Res × St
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
      | some (v, m) =>
        let s := { s with mem := List.zipWith (fun k v => { k with v }) s.mem m, asked := s.asked + 1 }
        match t.fresh with | some (r, u) => s.new (rg θ r) (u.sub θ) v | none => (.ok v, s)
      | none => (.stop, s)
    | none => (.stuck, s)
  | .mk _ _ g js => match pick ρ js with | some vs => (.ok (.data g vs), s) | none => (.stuck, s)
  | .weak _ _ i => match ρ[i]? with | some v => (.ok v, s) | none => (.stuck, s)
  | .new _ r t i => match ρ[i]? with | some v => s.new (match r with | some r => rg θ r | none => 0) (t.sub θ) v | none => (.stuck, s)
  | .newArr _ r t i x => match ρ[i]?, x.val ρ with
    | some (.int n), some v => s.new (match r with | some r => rg θ r | none => 0) (.arr (t.sub θ)) (.arr (List.replicate n.toNat v)) | _, _ => (.stuck, s)
  | .arrOf r t js => match pick ρ js with | some vs => s.new (rg θ r) (.arr (t.sub θ)) (.arr vs) | none => (.stuck, s)
  | .str bs => s.new 0 (.arr (.num 8 false)) (.arr (bs.map fun b => .int b.toNat))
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
      | some (some (c, o, n)) => if x.toNat < n then (.ok (.ptr c [.elem (o + x.toNat)]), s) else (.stop, s)
      | some none => (.gone, s) | none => (.stuck, s)
    | _, _ => (.stuck, s)
  | .len i => match ρ[i]? with
    | some a => match a.span s with
      -- (no array is longer than a number can say)
      | some (some (_, _, n)) => if inRange 64 false n then (.ok (.int n), s) else (.stop, s)
      | some none => (.gone, s) | none => (.stuck, s)
    | _ => (.stuck, s)
  | .slice i j k => match ρ[i]?, ρ[j]?, ρ[k]? with
    | some a, some (.int x), some (.int m) => match a.span s with
      | some (some (c, o, n)) => if x.toNat + m.toNat ≤ n then (.ok (.cut c (o + x.toNat) m.toNat), s) else (.stop, s)
      | some none => (.gone, s) | none => (.stuck, s)
    | _, _, _ => (.stuck, s)
  | .grow i j x => match ρ[i]?, ρ[j]?, x.val ρ with
    | some (.ptr c []), some (.int n), some x => match s.at c [] with
      | some (.arr vs) => match s.put c [] (.arr (vs ++ List.replicate (n.toNat - vs.length) x)) with | some s => (.ok .unit, s) | none => (.gone, s)
      | some _ => (.stuck, s) | none => (.gone, s)
    -- (a part of an array is made a longer array elsewhere: nothing of that is said here)
    | some (.cut ..), some (.int _), some _ => (.stop, s)
    | _, _, _ => (.stuck, s)
  | .through i => match ρ[i]? with
    | some (.ptr c p) => match s.at c p with
      | some (.ptr c p) => (.ok (.ptr c p), s) | some (.cut c o n) => (.ok (.cut c o n), s) | some _ => (.stuck, s) | none => (.gone, s)
    | _ => (.stuck, s)
  | .unbox i => match ρ[i]? with
    | some (.ptr c []) => match s.at c [] with | some v => (.ok v, s.free c) | none => (.gone, s)
    | _ => (.stuck, s)
  | .renew t i j x => match ρ[i]?, ρ[j]?, x.val ρ with
    | some (.ptr c []), some (.int n), some x => match s.at c [] with
      | some (.arr vs) => (s.free c).new 0 (.arr (t.sub θ)) (.arr (vs ++ List.replicate (n.toNat - vs.length) x))
      | some _ => (.stuck, s) | none => (.gone, s)
    | _, _, _ => (.stuck, s)
  | .drop t i => match ρ[i]? with | some v => (freeAll P.D n [(t.sub θ, v)] s).getD (.out, s) | none => (.stuck, s)

mutual
/-- What the program comes to within n steps; d: how many regions are open, θ: what the regions of the text are, ρ: the variables (the last one first). -/
def eval (P : Prog) (W : World) : Nat → Nat → List Nat → List V → St → E → Res × St
  | 0, _, _, _, s, _ => (.out, s)
  | n + 1, d, θ, ρ, s, e => match e, s.note with
    | .leaf l, s => leaf P W θ n ρ { s with did := l.notes s.mem.length ++ s.did } l
    | .bind a b, s => match eval P W n d θ ρ s a with
      | (.ok v, s) => eval P W n d θ (v :: ρ) s b
      | r => r
    | .ite i a b, s => match ρ[i]? with
      | some (.bit true) => eval P W n d θ ρ s a | some (.bit false) => eval P W n d θ ρ s b | _ => (.stuck, s)
    | .loop js b, s => match pick ρ js with | some vs => rounds P W n d θ ρ s vs b | none => (.stuck, s)
    | .recur js _, s => match pick ρ js with | some vs => (.again vs, s) | none => (.stuck, s)
    | .call f rs js, s => match pick ρ js with | some vs => run P W n d s f (rs.map (rg θ)) vs | none => (.stuck, s)
    | .callv i rs js, s => match ρ[i]?, pick ρ js with | some (.fn f), some vs => run P W n d s f (rs.map (rg θ)) vs | _, _ => (.stuck, s)
    | .sw false k i arms e _, s => match ρ[i]? with
      | some (.data g vs) => match P.D.arm k arms g vs.length with
        | some (some b) => eval P W n d θ (vs ++ ρ) s b | some none => eval P W n d θ ρ s e | none => (.stuck, s)
      | _ => (.stuck, s)
    | .sw true k i arms e _, s => match ρ[i]? with
      | some (.ptr c p) => match s.at c p with
        | some (.data g vs) => match P.D.arm k arms g vs.length with
          | some (some b) => eval P W n d θ ((List.range vs.length).map (fun i => .ptr c (p ++ [.part g i])) ++ ρ) s b
          | some none => eval P W n d θ ρ s e | none => (.stuck, s)
        | some _ => (.stuck, s) | none => (.gone, s)
      | _ => (.stuck, s)
    | .raise i t _, s => match ρ[i]? with | some v => (.err t v, s) | none => (.stuck, s)
    | .try t e h, s => match eval P W n d θ ρ s e with
      | (.err u v, s) => if u = t then eval P W n d θ (v :: ρ) s.catch h else (.err u v, s)
      | r => r
    | .halt _, s => (.stop, s)
    | .region b, s => match eval P W n (d + 1) (θ ++ [d + 1]) ρ s b with | (r, s) => (r, s.leave (d + 1))
    | .borrow _ i b, s => match ρ[i]? with
      | some v => match eval P W n (d + 1) (θ ++ [d + 1]) (v :: ρ) s b with | (r, s) => (r, s.leave (d + 1))
      | none => (.stuck, s)
    | .split i j b, s => match ρ[i]?, ρ[j]? with
      | some a, some (.int x) => match a.span s with
        | some (some (c, o, m)) => if x.toNat ≤ m then eval P W n d θ ([.cut c o x.toNat, .cut c (o + x.toNat) (m - x.toNat)] ++ ρ) s b else (.stop, s)
        | some none => (.gone, s) | none => (.stuck, s)
      | _, _ => (.stuck, s)
    | .par _ _ _ a b, s => match eval P W n (d + 1) (θ ++ [d + 1]) ρ s a with
      | (.ok _, s) => match eval P W n (d + 1) (θ ++ [d + 1]) ρ (s.leave (d + 1)) b with | (r, s) => (r, s.leave (d + 1))
      | (r, s) => (r, s.leave (d + 1))
/-- The rounds of a loop, the next one with the variables vs. -/
def rounds (P : Prog) (W : World) : Nat → Nat → List Nat → List V → St → List V → E → Res × St
  | 0, _, _, _, s, _, _ => (.out, s)
  | n + 1, d, θ, ρ, s, vs, b => match eval P W n d θ (vs ++ ρ) s b with
    | (.again us, s) => if us.length = vs.length then rounds P W n d θ ρ s us b else (.stuck, s)
    | r => r
/-- A call of function f, given regions and values. -/
def run (P : Prog) (W : World) : Nat → Nat → St → Nat → List Nat → List V → Res × St
  | 0, _, s, _, _, _ => (.out, s)
  | n + 1, d, s, f, rs, vs => match P.fns[f]? with
    | some g => if vs.length = g.sig.ps.length then match eval P W n d rs vs s g.body with | (.again _, s) => (.stuck, s) | r => r else (.stuck, s)
    | none => (.stuck, s)
end

/-! ### The checker -/

/-- What became of a variable: it can be used; its value is somewhere else now; it is lent until region n ends (u: to be changed). -/
inductive Mark where | free | moved | lent (n : Nat) (u : Bool)
  deriving DecidableEq, Repr

abbrev Env := List (T × Mark)

/-- Where the checker is: how many regions there are, how many of them the function was given, what is known of these. -/
structure At where
  n : Nat
  np : Nat
  outl : List (Nat × Nat)

/-- Region a does not end before region b. -/
def At.over (x : At) (a b : Nat) : Bool := decide (b ≤ x.n) && (a == b || a == 0 || (decide (x.np < b) && decide (a < b)) || x.outl.contains (a, b))

/-- No region in t ends before r. -/
def T.over (x : At) (r : Nat) : T → Bool
  | .ref _ a t => x.over a r && t.over x r | .arr t | .own t => t.over x r | .data _ rs => rs.all (x.over · r) | _ => true

/-- Use a variable: what cannot be copied is moved, but not one of the first `keep`. -/
def use (D : Decls) (keep : Nat) (Γ : Env) (i : Nat) : Option (T × Env) :=
  match Γ[i]? with
  | some (t, .free) => if t.copy D then some (t, Γ) else if keep + i < Γ.length then some (t, Γ.set i (t, .moved)) else none
  | _ => none
def uses (D : Decls) (keep : Nat) (Γ : Env) : List Nat → Option (List T × Env)
  | [] => some ([], Γ)
  | j :: js => match use D keep Γ j with
    | some (t, Γ) => match uses D keep Γ js with | some (ts, Γ) => some (t :: ts, Γ) | none => none
    | none => none

/-- The type of a fill, for x. -/
def Fill.ty (D : Decls) (x : At) (Γ : Env) : Fill → Option T
  | .var j => match Γ[j]? with | some (t, .free) => if t.copy D && t.sized then some t else none | _ => none
  | .tag k rs g => if D.parts k rs g = some [] && rs.all (· ≤ x.n) then some (.data k rs) else none

/-- A type with its regions left out. -/
def T.bare (t : T) : T := t.sub []

/-- A sum of products: of two arrays of one kind, or of parts of them; of blocks of bytes, each with its scale. -/
def dotOk (ts : List T) (t : T) : Bool :=
  let sum := fun (a b : T) => a = b && match a with | .float w => t = .float w | a => a = .num 8 true && t = .num 32 true
  let n := T.num 64 false; let i8 := T.num 8 true; let f := T.float 32
  match ts with
  | [.ref _ _ (.arr a), .ref _ _ (.arr b)] => sum a b
  | [.ref _ _ (.arr a), i, .ref _ _ (.arr b), j, m] => sum a b && [i, j, m] = [n, n, n]
  | [.ref _ _ (.arr a), i, k, .ref _ _ (.arr b), j, .ref _ _ (.arr c), l, m] => t = f && a = .num 8 false && b = i8 && c = f && [i, k, j, l, m] = [n, n, n, n, n]
  | [.ref _ _ (.arr a), i, .ref _ _ (.arr b), j, .ref _ _ (.arr c), k, .ref _ _ (.arr d), l, m] =>
    t = f && (a = i8 || a = .num 8 false) && b = f && c = i8 && d = f && [i, j, k, l, m] = [n, n, n, n, n]
  | _ => false

/-- May a function of type b take the place of one of type a? The effect `dyn` is that of the place. -/
def slotOk (D : Decls) (a b : Nat) : Bool :=
  let still (g : Sig) : Sig := { g with effs := g.effs.filter (· != "dyn") }
  a = b || match D.fns[a]?, D.fns[b]? with
    | some g, some h => still g = still h
    | _, _ => false

/-- May the language be asked this, with operands ts, for an answer of type t? -/
def primOk (P : Prog) (k : Prim) (ts : List T) (t : T) : Bool :=
  match k, ts, t with
  | .fop, .float w :: r, .float u => w = u && r.all (· = .float w)
  | .flit, [], .float _ => true
  | .fcmp, [.float w, .float u], .bool => w = u
  | .conv, [.float _], .float _ | .conv, [.float _], .num .. | .conv, [.num ..], .float _ | .conv, [.bool], .float _ => true
  | .ext n es, ts, t => match P.exts.lookup n with
    | some g => g.ps.map T.bare = ts.map T.bare && g.out = t && g.effs = es && t.copy P.D && t.fresh.isNone | none => false
  | .dot, ts, t => dotOk ts t
  | .mapFile, [.num 64 false, .num 64 false, .num 64 false], .ref _ _ (.arr (.num 8 false)) => true
  -- bytes seen as numbers; what lies in them is told by the world
  | .viewAs, [.ref u a (.arr (.num 8 false)), .num 64 false, .num 64 false], .ref v b (.arr (.num ..))
  | .viewAs, [.ref u a (.arr (.num 8 false)), .num 64 false, .num 64 false], .ref v b (.arr (.float _)) => (u || !v) && a = b
  | .loadFn, [.ref _ _ (.arr (.num 8 false))], .fn _ => true
  | .setSlot, [.fn a, .fn b], .unit => slotOk P.D a b
  | .device, [.num 64 false], .ref true _ u => match u with
    | .num .. | .bool | .float _ => true
    | .data k rs => match P.D.datas[k]? with | some #[ts] => ts.all T.isNum && rs = [] | _ => false
    | _ => false
  | .mmioLoad, [.ref _ _ t], u => t = u && t.isNum
  | .mmioStore, [.ref true _ t, u], .unit => t = u && t.isNum
  | .coin, [], .bool => true
  -- where its code lies is told by the world
  | .fnAddr, [.fn _], .num 64 false => true
  | _, _, _ => false

/-- The type of a step, and what the variables are after it. -/
def inferLeaf (P : Prog) (x : At) (keep : Nat) (Γ : Env) (l : Leaf) : Option (T × Env) :=
  let D := P.D
  match l with
  | .var i => use D keep Γ i
  | .lit w g n => if inRange w g n then some (.num w g, Γ) else none
  | .bit _ => some (.bool, Γ) | .unit => some (.unit, Γ)
  | .fn f k => match P.fns[f]?, D.fns[k]? with | some a, some b => if a.sig = b then some (.fn k, Γ) else none | _, _ => none
  | .ar _ w g i j => match uses D keep Γ [i, j] with | some (ts, Γ) => if ts = [.num w g, .num w g] then some (.num w g, Γ) else none | none => none
  | .cmp _ w g i j => match uses D keep Γ [i, j] with | some (ts, Γ) => if ts = [.num w g, .num w g] then some (.bool, Γ) else none | none => none
  | .eqb _ i j => match uses D keep Γ [i, j] with | some (ts, Γ) => if ts = [.bool, .bool] then some (.bool, Γ) else none | none => none
  | .cast _ w g w' g' i => match use D keep Γ i with | some (t, Γ) => if t = .num w g then some (.num w' g', Γ) else none | none => none
  | .b2n w g i => match use D keep Γ i with | some (t, Γ) => if t = .bool then some (.num w g, Γ) else none | none => none
  | .prim k js t => match uses D keep Γ js with | some (ts, Γ) => if primOk P k ts t && t.upto x.n && (match t.fresh with | some (_, u) => u.upto 0 && u.cell | none => true) then some (t, Γ) else none | none => none
  | .mk k rs g js => match D.parts k rs g, uses D keep Γ js with | some ps, some (ts, Γ) => if ps = ts && rs.all (· ≤ x.n) then some (.data k rs, Γ) else none | _, _ => none
  | .weak u r i => match use D keep Γ i with | some (.ref v a t, Γ) => if (v || !u) && x.over a r then some (.ref u r t, Γ) else none | _ => none
  | .new _ r t i => match use D keep Γ i with
    | some (u, Γ) => if !(t.sized && t = u) then none else match r with | some r => if t.over x r && decide (r ≤ x.n) then some (.ref true r t, Γ) else none | none => some (.own t, Γ)
    | none => none
  | .newArr _ r t i y => match (use D keep Γ i).bind fun (u, Γ) => (y.ty D x Γ).map (u, Γ, ·) with
    | some (.num 64 false, Γ, u) => if t ≠ u then none else match r with | some r => if t.over x r && decide (r ≤ x.n) then some (.ref true r (.arr t), Γ) else none | none => some (.own (.arr t), Γ)
    | _ => none
  | .arrOf r t js => match uses D keep Γ js with | some (ts, Γ) => if t.sized && ts.all (· = t) && t.over x r && t.upto x.n && decide (r ≤ x.n) then some (.ref true r (.arr t), Γ) else none | none => none
  | .str _ => some (.ref false 0 (.arr (.num 8 false)), Γ)
  | .load i => match use D keep Γ i with | some (.ref _ _ t, Γ) => if t.copy D && t.sized then some (t, Γ) else none | _ => none
  | .store i j => match uses D keep Γ [i, j] with | some ([.ref true _ t, u], Γ) => if t = u && t.sized then some (.unit, Γ) else none | _ => none
  | .swap i j => match uses D keep Γ [i, j] with | some ([.ref true _ t, u], Γ) => if t = u && t.sized then some (t, Γ) else none | _ => none
  | .field i f => match use D keep Γ i with
    | some (.ref u r (.data k rs), Γ) => match D.datas[k]?, D.parts k rs 0 with
      | some vs, some ts => match ts[f]? with | some t => if vs.size = 1 then some (.ref u r t, Γ) else none | none => none
      | _, _ => none
    | _ => none
  | .at i j => match uses D keep Γ [i, j] with | some ([.ref u r (.arr t), .num 64 false], Γ) => some (.ref u r t, Γ) | _ => none
  | .len i => match use D keep Γ i with | some (.ref _ _ (.arr _), Γ) => some (.num 64 false, Γ) | _ => none
  | .slice i j k => match uses D keep Γ [i, j, k] with | some ([.ref u r (.arr t), .num 64 false, .num 64 false], Γ) => some (.ref u r (.arr t), Γ) | _ => none
  | .grow i j y => match (uses D keep Γ [i, j]).bind fun (ts, Γ) => (y.ty D x Γ).map (ts, Γ, ·) with
    | some ([.ref true _ (.arr t), .num 64 false], Γ, u) => if t = u then some (.unit, Γ) else none | _ => none
  | .through i => match use D keep Γ i with
    | some (.ref u r (.own t), Γ) => some (.ref u r t, Γ) | some (.ref u r (.ref true _ t), Γ) => some (.ref u r t, Γ) | _ => none
  | .unbox i => match use D keep Γ i with | some (.own t, Γ) => if t.sized then some (t, Γ) else none | _ => none
  | .renew t i j y => match (uses D keep Γ [i, j]).bind fun (ts, Γ) => (y.ty D x Γ).map (ts, Γ, ·) with
    | some ([.own (.arr u), .num 64 false], Γ, w) => if t = u ∧ t = w then some (.own (.arr t), Γ) else none | _ => none
  | .drop t i => match use D keep Γ i with | some (u, Γ) => if t = u then some (.unit, Γ) else none | none => none

/-- What is left of the variables when either way was gone. -/
def join : Env → Env → Env
  | (t, a) :: Γ, (_, b) :: Δ => (t, if a = b then a else .moved) :: join Γ Δ
  | _, _ => []

def fresh (ts : List T) : Env := ts.map (·, .free)

/-- A reference (u: unique) until region n ends, to what a pointer of type t leads to: the type of that, and the mark of the pointer then.
What is lent already to be read may be lent once more to be read; a shared reference is copied. -/
def lend (n : Nat) (u : Bool) (t : T) (m : Mark) : Option (T × Mark) := match t.pt with
  | some (v, _, t') => if v && m = .free then some (t', .lent n u)
    else if !u && (match m with | .free => true | .lent _ w => !w | .moved => false) then some (t', m) else none
  | none => none

/-- A function of the signature g given regions rs and values of the types ts. -/
def callOk (x : At) (R : List T) (F : List String) (g : Sig) (rs : List Nat) (ts : List T) : Bool :=
  rs.length = g.rn && rs.all (· ≤ x.n) && g.ps.map (T.sub rs) = ts && g.errs.all (R.contains ·) && g.effs.all (F.contains ·) &&
  g.outl.all fun (a, b) => x.over (rg rs a) (rg rs b)

/-- Is variable i, of type t, kept from a branch as it is: it is the other's (js), or both read it (zs)? -/
def held (D : Decls) (js zs : List Nat) (i : Nat) (t : T) : Bool := js.contains i || zs.contains i && !t.copy D

/-- The variables as a branch of a `par` has them, that runs in region n + 1: without those of the other (js); what both read (zs) is lent to it, to be read. -/
def seen (D : Decls) (n : Nat) (js zs : List Nat) (Γ : Env) : Env := Γ.mapIdx fun i (t, m) =>
  if js.contains i then (t, .moved) else if zs.contains i && !t.copy D then
    match t.pt, m with | some (_, _, u), .free | some (_, _, u), .lent _ false => (.ref false (n + 1) u, .free) | _, _ => (t, .moved)
  else (t, m)

/-- What is kept meanwhile. -/
def kept (D : Decls) (n : Nat) (js zs : List Nat) (Γ : Env) : Env := Γ.mapIdx fun i (t, m) =>
  if js.contains i then (t, m) else if zs.contains i && !t.copy D then
    match t.pt, m with | some _, .free => (t, .lent (n + 1) false) | _, _ => (t, m)
  else (t, .moved)

/-- The variables after the branch, that left Δ. -/
def after (D : Decls) (js zs : List Nat) (Γ Δ : Env) : Env := Γ.mapIdx fun i (t, m) => (t, if held D js zs i t then m else ((Δ[i]?).map (·.2)).getD .moved)

/-- Whatever cannot be copied belongs to one of the two, or is read by both. -/
def apart (D : Decls) (Γ : Env) (js ks zs : List Nat) : Bool :=
  Γ.zipIdx.all fun ((t, m), i) => t.copy D || m == .moved || m != .free && t.pt.isSome || js.contains i || ks.contains i || zs.contains i

/-- The variables, and those of a loop around, are of regions that were there before. -/
def stay (n : Nat) (Γ : Env) (L : Option (List T)) : Bool := Γ.all (fun (t, m) => t.upto n && match m with | .lent k _ => decide (k ≤ n) | _ => true) && (L.getD []).all (T.upto n)

mutual
/-- The type of e, and what the variables Γ are after it. The first `keep` of them stay as they are. L: the types of the variables of the loop
around; the errors R may be raised, the effects F may be had. -/
def infer (P : Prog) (x : At) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) : E → Option (T × Env)
  | .leaf l => if l.effs.all (F.contains ·) then inferLeaf P x keep Γ l else none
  | .bind a b => match infer P x keep Γ none R F a with
    | some (t, Γ) => match infer P x keep ((t, .free) :: Γ) L R F b with | some (u, Γ) => some (u, Γ.drop 1) | none => none
    | none => none
  | .ite i a b => match Γ[i]? with
    | some (.bool, .free) => match infer P x keep Γ L R F a, infer P x keep Γ L R F b with
      | some (t, Γ), some (u, Δ) => if t = u then some (t, join Γ Δ) else none | _, _ => none
    | _ => none
  | .loop js b => match uses P.D keep Γ js with
    | some (ts, Γ) => if ts.all (·.upto x.n) then match infer P x Γ.length (fresh ts ++ Γ) (some ts) R F b with
        | some (t, Γ) => some (t, Γ.drop ts.length) | none => none
      else none
    | none => none
  | .recur js t => match L, uses P.D keep Γ js with | some ts, some (us, _) => if ts = us then some (t, Γ) else none | _, _ => none
  | .call f rs js => match P.fns[f]?, uses P.D keep Γ js with
    | some g, some (ts, Γ) => if callOk x R F g.sig rs ts then some (g.sig.out.sub rs, Γ) else none | _, _ => none
  | .callv i rs js => match Γ[i]?, uses P.D keep Γ js with
    | some (.fn k, .free), some (ts, Γ) => match P.D.fns[k]? with
      | some g => if callOk x R F g rs ts then some (g.out.sub rs, Γ) else none | none => none
    | _, _ => none
  | .sw r k' i arms d t => match use P.D keep Γ i with
    | some (.data k rs, Γ) => if r || k != k' then none else match P.D.datas[k]? with
      | some vs => match inferArms P x keep Γ L R F (T.sub rs) t (infer P x keep Γ L R F d) vs.toList arms with | some Γ => some (t, Γ) | none => none
      | none => none
    | some (.ref u a (.data k rs), Γ) => if r && k == k' then match P.D.datas[k]? with
      | some vs => match inferArms P x keep Γ L R F (fun t => .ref u a (t.sub rs)) t (infer P x keep Γ L R F d) vs.toList arms with | some Γ => some (t, Γ) | none => none
      | none => none
      else none
    | _ => none
  | .raise i u t => match use P.D keep Γ i with | some (v, _) => if v = u && R.contains u && u.upto 0 then some (t, Γ) else none | none => none
  | .try u a b => match infer P x Γ.length Γ none (u :: R) F a with
    | some (t, _) => match infer P x keep ((u, .free) :: Γ) L R F b with | some (t', Δ) => if t = t' then some (t, Δ.drop 1) else none | none => none
    | none => none
  | .halt t => some (t, Γ)
  | .region b => if stay x.n Γ L then match infer P { x with n := x.n + 1 } keep Γ L R F b with
      | some (t, Γ) => if t.upto x.n then some (t, Γ) else none | none => none
    else none
  | .borrow u i b => if stay x.n Γ L then match Γ[i]? with
      | some (t, m) => match lend (x.n + 1) u t m with
        | some (t', m') => match infer P { x with n := x.n + 1 } keep ((.ref u (x.n + 1) t', .free) :: Γ.set i (t, m')) L R F b with
          | some (t1, Γ') => if t1.upto x.n then some (t1, (Γ'.drop 1).set i (t, m)) else none
          | none => none
        | none => none
      | none => none
    else none
  | .split i j b => match uses P.D keep Γ [i, j] with
    | some ([.ref u r (.arr t), .num 64 false], Γ) => match infer P x keep (fresh [.ref u r (.arr t), .ref u r (.arr t)] ++ Γ) L R F b with
      | some (t1, Γ) => some (t1, Γ.drop 2) | none => none
    | _ => none
  | .par js ks zs a b => if stay x.n Γ none && apart P.D Γ js ks zs then match infer P { x with n := x.n + 1 } keep (seen P.D x.n ks zs Γ) none [] F a with
      | some (.unit, Δ) => match infer P { x with n := x.n + 1 } keep (seen P.D x.n js zs (after P.D ks zs Γ Δ)) none [] F b with
        | some (.unit, Δ') => some (.unit, after P.D js zs (after P.D ks zs Γ Δ) Δ') | _ => none
      | _ => none
    else none
/-- Do all arms, one for each of the variants vs, give a t? w: what the parts are seen as; d: the type of what the arms left out do. -/
def inferArms (P : Prog) (x : At) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) (w : T → T) (t : T) (d : Option (T × Env)) :
    List (List T) → Arms → Option Env
  | [], .nil => some Γ
  | ts :: vs, .arm b r => match infer P x keep (fresh (ts.map w) ++ Γ) L R F b, inferArms P x keep Γ L R F w t d vs r with
    | some (u, Δ), some Δ' => if u = t then some (join (Δ.drop ts.length) Δ') else none | _, _ => none
  | _ :: vs, .skip r => match d, inferArms P x keep Γ L R F w t d vs r with
    | some (u, Δ), some Δ' => if u = t then some (join Δ Δ') else none | _, _ => none
  | _, _ => none
end

/-- Is the table of what may be copied right, and is no part of a value an array? -/
def Decls.ok (D : Decls) : Bool := (D.datas.all fun vs => vs.all fun ts => ts.all T.sized) && (List.range D.datas.size).all fun k => !D.copies.getD k false || ((D.datas[k]?).getD #[]).all fun ts => ts.all (T.copy D)

/-- Every function gives what its signature says. -/
def Prog.check (P : Prog) : Bool := P.D.ok && P.fns.all fun f =>
  let g := f.sig
  g.ps.all (T.upto g.rn) && g.outl.all (fun (a, b) => decide (a ≤ g.rn) && decide (b ≤ g.rn)) && match infer P ⟨g.rn, g.rn, g.outl⟩ 0 (fresh g.ps) none g.errs g.effs f.body with | some (t, _) => t = g.out && t.upto g.rn | none => false
end Ki.Own
