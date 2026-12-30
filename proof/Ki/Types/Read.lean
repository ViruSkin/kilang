import Ki.Read
import Ki.Types.Core
/-!
From the text of a program of Ki to the core with types. Like `Ki.Read` it is taken on trust: what is said here of the meaning of a form.
Each function is taken once for each list of types it is used with. A name becomes the place of its variable (a level, counted from the
first one; in the core the number is counted from the last one). A variable that is written, or lent to be written, lives in a cell.
-/
namespace Ki.Types.Read
open Ki.Read (S)

/-- What a function of the core comes from: a definition with its type arguments, or a function g seen as one of type k. -/
inductive Src where | defn (n : String) (as : List T) | wrap (g : Src) (k : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

structure St where
  datas : Array (Array (List T)) := #[]
  dataOf : Array (String × List T) := #[]
  dataAt : Std.HashMap (String × List T) Nat := {}
  sigs : Array Sig := #[]
  sigAt : Std.HashMap Sig Nat := {}
  fns : Array (Src × Sig) := #[]
  fnAt : Std.HashMap Src Nat := {}
  exts : List (String × Sig) := []

structure Tab where
  types : Std.HashMap String S := {}
  fns : Std.HashMap String S := {}

abbrev M := ReaderT Tab (StateT St (Except String))

structure Var where
  /-- its level -/
  l : Nat
  t : T
  /-- does it live in a cell? then l is the reference to that, and t the type of what is in it -/
  cell : Bool := false

structure C where
  /-- how many variables there are -/
  n : Nat := 0
  vars : List (String × Var) := []
  /-- the types of the variables of the loop around, where `recur` may stand -/
  loop : Option (List T) := none
  tys : List (String × T) := []

/-- An expression and its type; none: it never gives a value. -/
abbrev X := E × Option T

def u8 : T := .num 8 false
def u64 : T := .num 64 false

def base (w : String) : Option T := match w with
  | "u8" => some u8 | "u16" => some (.num 16 false) | "u32" => some (.num 32 false) | "u64" => some u64
  | "i8" => some (.num 8 true) | "i16" => some (.num 16 true) | "i32" => some (.num 32 true) | "i64" => some (.num 64 true)
  | "f16" => some (.float 16) | "f32" => some (.float 32) | "f64" => some (.float 64)
  | "bool" => some .bool | "unit" | "never" => some .unit | "str" => some (.arr u8) | _ => none

def _root_.Ki.Types.T.show (st : St) : T → String
  | .num w s => (if s then "i" else "u") ++ toString w
  | .bool => "bool" | .unit => "unit" | .float w => s!"f{w}"
  | .ref u t => s!"({if u then "&!" else "&"} {t.show st})" | .arr t => s!"(arr {t.show st})" | .own t => s!"(own {t.show st})"
  | .data k => ((st.dataOf[k]?).map (·.1)).getD "?" | .fn k => s!"fn{k}"

def fail {α} (s : S) (m : String) : M α := throw s!"{m} at {s.pos}"
def wrong {α} (s : S) (t want : T) : M α := do let st ← get; fail s s!"{t.show st} where {want.show st} is wanted"

def S.nth (s : S) (i : Nat) : S := s.kids.getD i default
/-- The type in `(name type)`, or in a type by itself. -/
def S.typed (t : Tab) (s : S) : S := match s with
  | .l [.a w _, u] _ => if ["arr", "own", "&", "&!"].contains w || ((t.types.get? w).map fun d => !d.gens.isEmpty).getD false then s else u
  | _ => s

def order (es : List T) : List T := (es.eraseDups.map fun e => (reprStr e, e)).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2)

mutual
/-- The type s; m: what the names of type parameters stand for. -/
partial def ty (m : List (String × T)) (s : S) : M T := do
  match s with
  | .a w _ => match m.lookup w with
    | some t => return t
    | none => match base w with | some t => return t | none => named s w []
  | .l xs _ => match xs with
    | .a "&" _ :: r => return .ref false (← ty m (r.getLastD default))
    | .a "&!" _ :: r => return .ref true (← ty m (r.getLastD default))
    | .a "arr" _ :: r => return .arr (← ty m (r.headD default))
    | [.a "own" _, t] => return .own (← ty m t)
    | .a "refine" _ :: b :: _ => ty m (S.nth b 1)
    | [.a "fn" _, ps, o] => fnTy m ps o []
    | .a "->" _ :: r => match r.takeWhile (fun x => !x.word.startsWith ":") with
      | [ps, o] => fnTy m ps o []
      | [ps, o, e] | [_, ps, o, e] => fnTy m ps o (← errs m e)
      | _ => fail s "a type"
    | .a w _ :: r =>
      let some d := (← read).types.get? w | fail s "a type"
      let gs := d.gens
      if r.length < gs.length then fail s "a type"
      named s w (← (r.drop (r.length - gs.length)).mapM (ty m))
    | _ => fail s "a type"
partial def fnTy (m : List (String × T)) (ps o : S) (es : List T) : M T := do
  let t ← read
  return .fn (← sig { ps := ← ps.kids.mapM fun p => ty m (S.typed t p), out := ← ty m (S.typed t o), errs := order es })
/-- The errors in a list of effects. -/
partial def errs (m : List (String × T)) (e : S) : M (List T) :=
  e.kids.filterMapM fun x => match x with | .l [.a "err" _, t] _ => some <$> ty m t | _ => return none
partial def sig (g : Sig) : M Nat := do
  let st ← get
  match st.sigAt.get? g with
  | some k => return k
  | none => modifyGet fun st => (st.sigs.size, { st with sigs := st.sigs.push g, sigAt := st.sigAt.insert g st.sigs.size })
/-- The declared type n with the type arguments as. -/
partial def named (s : S) (n : String) (as : List T) : M T := do
  if let some k := (← get).dataAt.get? (n, as) then return .data k
  let body ← match (← read).types.get? n with
    | some d => pure ((d.field ":body").getD default)
    | none => if n = "oom" then pure (.l [.a "struct" 0] 0) else fail s s!"the type {n}"
  let gs := (((← read).types.get? n).map S.gens).getD []
  if gs.length != as.length then fail s s!"the type {n}"
  let m := gs.zip as
  if body.head != "struct" && body.head != "enum" then return ← ty m body
  let k := (← get).datas.size
  modify fun st => { st with datas := st.datas.push #[], dataOf := st.dataOf.push (n, as), dataAt := st.dataAt.insert (n, as) k }
  let vs ← if body.head = "struct" then (fun x => [x]) <$> (body.kids.drop 1).mapM fun f => part m (S.nth f 1)
    else (body.kids.drop 1).mapM fun v => match v with | .a .. => pure [] | _ => (v.kids.drop 1).mapM (part m)
  modify fun st => { st with datas := st.datas.set! k vs.toArray }
  return .data k
/-- A part of a value: an array in it is a reference to that. -/
partial def part (m : List (String × T)) (s : S) : M T := do
  match ← ty m s with | .arr t => return .ref true (.arr t) | t => return t
end

/-- The names of the variants of a type, and of its fields. -/
def variants (d : S) : List String := match d.field ":body" with
  | some (.l (.a "enum" _ :: vs) _) => vs.map fun v => match v with | .a w _ => w | v => v.head
  | _ => []
def fieldsOf (d : S) : List String := match d.field ":body" with
  | some (.l (.a "struct" _ :: fs) _) => fs.map S.head
  | _ => []
/-- The parts of variant v (or of the struct) as they are written. -/
def rawParts (d : S) (v : Option String) : List S := match v, d.field ":body" with
  | none, some (.l (.a "struct" _ :: fs) _) => fs.map (S.nth · 1)
  | some v, some (.l (.a "enum" _ :: vs) _) => ((vs.find? fun x => x.head = v).map fun x => x.kids.drop 1).getD []
  | _, _ => []

/-- What the type parameters gs in p stand for, if a value of type t is there. -/
partial def unify (gs : List String) (p : S) (t : T) (m : List (String × T)) : M (List (String × T)) := do
  match p, t with
  | .a w _, t => return if gs.contains w && (m.lookup w).isNone then (w, t) :: m else m
  | .l (.a w _ :: r) _, t =>
    if w = "&" || w = "&!" then match t with | .ref _ t | .own t => return ← unify gs (r.getLastD default) t m | _ => return m
    if w = "arr" then match t with | .arr t | .ref _ (.arr t) => return ← unify gs (r.headD default) t m | _ => return m
    if w = "own" then match t with | .own t => return ← unify gs (r.headD default) t m | _ => return m
    if w = "->" || w = "fn" then match t with
      | .fn k =>
        let some g := (← get).sigs[k]? | return m
        let tb ← read
        let (ps, o) := match r.takeWhile (fun x => !x.word.startsWith ":") with
          | [ps, o] | [ps, o, _] | [_, ps, o, _] => (ps.kids, o) | _ => ([], default)
        let mut m := m
        for (p, t) in ps.zip g.ps do m ← unify gs (S.typed tb p) t m
        return ← unify gs (S.typed tb o) g.out m
      | _ => return m
    match t with
    | .data k =>
      let some (n, as) := (← get).dataOf[k]? | return m
      if n != w || r.length < as.length then return m
      let mut m := m
      for (p, t) in (r.drop (r.length - as.length)).zip as do m ← unify gs p t m
      return m
    | _ => return m
  | _, _ => return m

partial def mentions (gs : List String) : S → Bool | .a w _ => gs.contains w | .l xs _ => xs.any (mentions gs)

/-! ### Building -/

/-- The end of an expression that never gives a value, as one of type t. -/
partial def endAs (t : T) : E → E
  | .raise i u _ => .raise i u t | .recur js _ => .recur js t | .halt _ => .halt t
  | .bind a b => .bind a (endAs t b) | .ite i a b => .ite i (endAs t a) (endAs t b)
  | .loop js b => .loop js (endAs t b) | .try u a b => .try u (endAs t a) (endAs t b)
  | .sw r i as d _ => .sw r i (arms as) (endAs t d) t
  | e => e
where arms : Arms → Arms | .nil => .nil | .arm b r => .arm (endAs t b) (arms r) | .skip r => .skip (arms r)

def C.ix (c : C) (l : Nat) : Nat := c.n - 1 - l
def C.up (c : C) (k : Nat := 1) : C := { c with n := c.n + k }
def C.add (c : C) (w : String) (v : Var) : C := { c with vars := (w, v) :: c.vars }
def C.lone (c : C) : C := { c with loop := none }

/-- A step, then what is made of its value. -/
def bindE (c : C) (e : E) (k : C → Nat → M X) : M X := do
  let (b, t) ← k c.up c.n
  return (.bind e b, t)
def leafE (c : C) (l : Leaf) (k : C → Nat → M X) : M X := bindE c (.leaf l) k

/-- The variable at level l, of type t, as one of the type wanted. -/
def fit (s : S) (c : C) (l : Nat) (t : T) (want : Option T) : M X := do
  let v : E := .leaf (.var (c.ix l))
  match want with
  | none => return (v, some t)
  | some w =>
    if t = w then return (v, w)
    match t, w with
    | .ref true a, .ref false b => if a = b then return (.leaf (.lend false (c.ix l)), w)
    | .own a, .ref u b => if a = b then return (.leaf (.lend u (c.ix l)), w)
    | .ref u (.own a), .ref v b => if a = b && (u || !v) then return (.bind (.leaf (.load (c.ix l))) (.leaf (.lend v 0)), w)
    | _, _ => pure ()
    wrong s t w
/-- The same for a step. -/
def fitE (s : S) (c : C) (e : Leaf) (t : T) (want : Option T) : M X := do
  match want with
  | none => return (.leaf e, some t)
  | some w => if t = w then return (.leaf e, w) else leafE c e fun c l => fit s c l t want

/-- Follow references until `ok` says that what is referred to is what is sought. -/
partial def peel (s : S) (c : C) (l : Nat) (t : T) (ok : T → Bool) (k : C → Nat → T → M X) : M X := do
  match t with
  | .own a => leafE c (.lend true (c.ix l)) fun c l => if ok a then k c l (.ref true a) else peel s c l (.ref true a) ok k
  | .ref u a =>
    if ok a then return ← k c l t
    match a with
    | .ref v b => leafE c (.load (c.ix l)) fun c l =>
      if v && !u then leafE c (.lend false (c.ix l)) fun c l => peel s c l (.ref false b) ok k else peel s c l (.ref v b) ok k
    | .own b => leafE c (.load (c.ix l)) fun c l => leafE c (.lend u (c.ix l)) fun c l => peel s c l (.ref u b) ok k
    | _ => fail s s!"{t.show (← get)} is no reference to what is wanted"
  | _ => fail s s!"{t.show (← get)} is no reference"
def _root_.Ki.Types.T.isArr : T → Bool | .arr _ => true | _ => false
def _root_.Ki.Types.T.isData : T → Bool | .data _ => true | _ => false
def _root_.Ki.Types.T.inner : T → T | .ref _ t | .own t | .arr t => t | t => t

/-- Is the variable written, or lent to be written, in s? -/
partial def lent (w : String) (s : S) : Bool := match s with
  | .l (.a h _ :: .a m _ :: r) _ => (h = "borrow!" || h = "set!" || h = "swap!") && m = w || r.any (lent w)
  | .l xs _ => xs.any (lent w)
  | _ => false

/-- A new variable w with the value at level l, seen in `body`. -/
def newVar (c : C) (w : String) (l : Nat) (t : T) (body : S) (k : C → M X) : M X :=
  match t with
  | .ref .. | .own _ => k (c.add w { l, t })
  | _ => if lent w body then leafE c (.new false (c.ix l)) fun c l => k (c.add w { l, t, cell := true }) else k (c.add w { l, t })

/-- The bytes of a string written out. -/
def bytes (w : String) : List UInt8 :=
  let hex := fun (b : UInt8) => if b ≥ 97 then b - 87 else if b ≥ 65 then b - 55 else b - 48
  let rec go : List UInt8 → List UInt8
    | 92 :: 110 :: r => 10 :: go r | 92 :: 116 :: r => 9 :: go r | 92 :: 114 :: r => 13 :: go r | 92 :: 48 :: r => 0 :: go r
    | 92 :: 120 :: a :: b :: r => (hex a * 16 + hex b) :: go r
    | 92 :: x :: r => x :: go r
    | x :: r => x :: go r
    | [] => []
  go ((w.toUTF8.toList.drop 1).dropLast)

def opOf : String → Option Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div | "mod" => some .mod
  | "+%" => some .wadd | "-%" => some .wsub | "*%" => some .wmul
  | "bit-and" => some .band | "bit-or" => some .bor | "bit-xor" => some .bxor | "shl" => some .shl | "shr" => some .shr
  | _ => none
def cmpOf : String → Option Cmp
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge | "=" => some .eq | "!=" => some .ne | _ => none

/-- Is it a value whose type only the place it stands in tells? -/
partial def untold (tb : Tab) (c : C) (s : S) : Bool := match s with
  | .a w _ => (c.vars.lookup w).isNone && (w.toInt?.isSome || Ki.Read.isFloat w && w.front != '"' || (match w.splitOn "." with
    | [n, _] => ((tb.types.get? n).map fun d => !d.gens.isEmpty).getD false | _ => false))
  | .l (.a w _ :: r) _ =>
    if (opOf w).isSome then r.all (untold tb c)
    else match w, r with
      | "if", [_, a, b] => untold tb c a && untold tb c b
      | "do", _ | "let", _ => untold tb c (r.getLastD default)
      | _, _ => match w.splitOn "." with
        | [n, _] => ((tb.types.get? n).map fun d => !d.gens.isEmpty).getD false && r.all (untold tb c)
        | _ => ((tb.types.get? w).map fun d => !d.gens.isEmpty).getD false && !(tb.fns.contains w) && r.all (untold tb c)
  | _ => false

/-- The number of the function of the core that comes from src. -/
def fnNo (src : Src) (g : Sig) : M Nat := do
  match (← get).fnAt.get? src with
  | some i => return i
  | none => modifyGet fun st => (st.fns.size, { st with fns := st.fns.push (src, g), fnAt := st.fnAt.insert src st.fns.size })

/-- What a definition takes and gives, for the type arguments in m. -/
def sigOf (d : S) (m : List (String × T)) : M Sig := do
  let ps := ((d.field ":in").map S.kids).getD []
  let es ← match d.field ":eff" with | some e => errs m e | none => pure []
  return { ps := ← ps.mapM fun p => ty m (S.nth p 1), out := ← ty m (match d.field ":out" with | some (.l [.a _ _, t] _) => t | _ => default), errs := order es }

/-- The definition n as a function of the core, or as something outside. -/
def target (d : S) (n : String) (m : List (String × T)) : M (Sig × (List Nat → E)) := do
  let g ← sigOf d m
  if d.head = "extern" then
    if ((← get).exts.lookup n).isNone then modify fun st => { st with exts := (n, g) :: st.exts }
    return (g, fun js => .leaf (.prim (.ext n) js g.out))
  let f ← fnNo (.defn n (d.gens.map fun g => (m.lookup g).getD .unit)) g
  return (g, .call f)

/-! ### Expressions -/

mutual
/-- s, as a value of the type wanted; without one the type is its own. -/
partial def ex (c : C) (s : S) (want : Option T) : M X := do
  let tb ← read
  match s with
  | .a w _ =>
    if let some v := c.vars.lookup w then
      if v.cell then return ← fitE s c (.load (c.ix v.l)) v.t want
      return ← fit s c v.l v.t want
    if let some n := w.toInt? then
      match want with
      | some (.num b g) => return (.leaf (.lit b g n), want)
      | none => fail s s!"a number without a type"
      | some t => wrong s (.num 0 false) t
    -- a type of closures that no closure was made for has no values
    if w = "%never" then return (.halt (want.getD .unit), want)
    if w = "true" || w = "false" then return ← fitE s c (.bit (w = "true")) .bool want
    if w.startsWith "\"" then return ← fitE s c (.str (bytes w)) (.ref false (.arr u8)) want
    if Ki.Read.isFloat w then
      let t := match want with | some (.float b) => T.float b | _ => .float 64
      return ← fitE s c (.prim .flit [] t) t want
    if let some d := tb.fns.get? w then
      let m ← match want with
        | some (.fn k) =>
          let some g := (← get).sigs[k]? | fail s "a function"
          let ps := ((d.field ":in").map S.kids).getD []
          let mut m : List (String × T) := []
          for (p, t) in ps.zip g.ps do m ← unify d.gens (S.nth p 1) t m
          match d.field ":out" with | some o => unify d.gens (S.nth o 1) g.out m | none => pure m
        | _ => pure []
      let g ← sigOf d m
      let k ← match want with | some (.fn k) => pure k | _ => sig g
      let src := Src.defn w (d.gens.map fun g => (m.lookup g).getD .unit)
      let same := (← get).sigs[k]? = some g
      if same && d.head != "extern" then return ← fitE s c (.fn (← fnNo src g) k) (.fn k) want
      let some h := (← get).sigs[k]? | fail s "a function"
      return ← fitE s c (.fn (← fnNo (.wrap src k) h) k) (.fn k) want
    match w.splitOn "." with
    | [n, v] => if tb.types.contains n then return ← make c s n (some v) [] want
    | _ => pure ()
    fail s s!"the word {w}"
  | .l [] _ => fitE s c .unit .unit want
  | .l (.l (.a "rgn" _ :: f :: _) _ :: xs) p => ex c (.l (f :: xs) p) want
  | .l (h :: xs) _ =>
  let w := h.word
  if w = "" || (c.vars.lookup w).isSome then
    return ← val c h none fun c l t => do
      let go := fun (c : C) (l : Nat) (t : T) => do
        let .fn k := t | fail s "a call of what is no function"
        let some g := (← get).sigs[k]? | fail s "a function"
        if g.ps.length != xs.length then fail s "a call"
        vals c (xs.zip (g.ps.map some)) fun c ls => do
          out s c (.callv (c.ix l) (ls.map c.ix)) g.out want
      match t with
      | .ref _ (.fn k) => leafE c (.load (c.ix l)) fun c l => go c l (.fn k)
      | _ => go c l t
  match w, xs with
  | "let", [.l bs _, b] =>
    let rec go2 (c : C) : List S → M X
      | [] => ex c b want
      | .l [.a x _, v] _ :: r => do
        let run := fun (t : Option T) => val c v t fun c l t => newVar c x l t (.l (b :: r) 0) (go2 · r)
        -- a number that says no type itself: what it is used for says it
        try run none catch e => do
          if !(v.each fun s => if e = s!"a number without a type at {s.pos}" then [()] else []).isEmpty then
            for t in [u64, .num 64 true, u8, .num 32 false, .num 32 true, .num 16 false, .num 8 true, .num 16 true] do
              if let some x ← (try some <$> run (some t) catch _ => pure none) then return x
          throw e
      | _ => fail s "let"
    go2 c bs
  | "do", _ =>
    let rec go4 (c : C) : List S → M X
      | [] => fitE s c .unit .unit want
      | [x] => ex c x want
      | x :: r => do
        let (e, t) ← ex c.lone x none
        if t.isNone then return (← done c e want)
        bindE c e fun c _ => go4 c r
    go4 c xs
  | "the", [u, x] => let t ← ty c.tys u; into s c x t want
  | "if", [x, a, b] => val c x (some .bool) fun c l _ => do
      let (a, b, t) ← two s c a b want
      return (.ite (c.ix l) a b, t)
  | "and", _ => both c xs true want s
  | "or", _ => both c xs false want s
  | "not", [x] => val c x (some .bool) fun c l _ => leafE c (.bit false) fun c m => fitE s c (.eqb .eq (c.ix l) (c.ix m)) .bool want
  | "loop", .l bs _ :: r =>
    let b := r.getLastD default
    vals c (bs.map fun x => (S.nth x 1, none)) fun c ls => do
      let ts ← bs.zip ls |>.mapM fun (x, l) => do
        let some t := (c.vars.lookup s!"%{l}").map (·.t) | fail x "loop"
        return (S.head x, t)
      let n := ts.length
      let c' := { c.up n with loop := some (ts.map (·.2)) }
      let rec go6 (c : C) : List ((String × T) × Nat) → M X
        | [] => ex c b want
        | ((x, t), i) :: r => newVar c x (c'.n - 1 - i) t b (go6 · r)
      let (e, t) ← go6 c' ts.zipIdx
      return (.loop (ls.map c.ix) e, t)
  | "recur", _ =>
    let some ts := c.loop | fail s "recur outside the end of a loop"
    if ts.length != xs.length then fail s "recur"
    vals c (xs.zip (ts.map some)) fun c ls => return (.recur (ls.map c.ix) (want.getD .unit), want)
  | "len", [a] => place c a fun c l t => peel a c l t T.isArr fun c l _ => fitE s c (.len (c.ix l)) u64 want
  | "get", [a, i] | "take%", [a, i] => elem c a i fun c l t => fitE s c (.load (c.ix l)) t.inner want
  | "at", [a, i] => elem c a i fun c l t => fit s c l t want
  | "set-at", [a, i, x] => elem c a i fun c l t => val c x (some t.inner) fun c m _ => fitE s c (.store (c.ix l) (c.ix m)) .unit want
  | "new-arr", [_, n, x] => do
    val c n (some u64) fun c l _ =>
      let k := fun c m t => memory s c fun c => fitE s c (.newArr false (c.ix l) (c.ix m)) (.ref true (.arr t)) want
      val c x (match want with | some (.ref _ (.arr t)) => some t | _ => none) k
  | "arr-of", u :: xs => do
    let t ← ty c.tys u
    vals c (xs.map (·, some t)) fun c ls => fitE s c (.arrOf t (ls.map c.ix)) (.ref false (.arr t)) want
  | "region", _ => match xs with
    | [_, b] => ex c b want
    | [_, .a ":buf" _, a, b] => val c a none fun c _ _ => ex c b want
    | _ => fail s "region"
  | "new", [_, x] => do
    val c x (match want with | some (.ref _ t) => some t | _ => none) fun c l t => memory s c fun c =>
      fitE s c (.new false (c.ix l)) (.ref true t) want
  | ".", [_, _] => place c s fun c l t => do
    match t with
    | .ref u (.ref true (.arr a)) => leafE c (.load (c.ix l)) fun c l => fitE s c (.lend u (c.ix l)) (.ref u (.arr a)) want
    | .ref u (.own a) =>
      if let some (.ref _ (.own _)) := want then return ← fit s c l t want
      leafE c (.load (c.ix l)) fun c l => fitE s c (.lend u (c.ix l)) (.ref u a) want
    | _ => fit s c l t want
  | "deref", [a] => val c a none fun c l t => match t with
    | .ref _ (.arr _) => fit s c l t want
    | .ref _ t => fitE s c (.load (c.ix l)) t want
    | _ => fail s "deref"
  | "set!", [p, x] => place c p fun c l t => val c x (some t.inner) fun c m _ => fitE s c (.store (c.ix l) (c.ix m)) .unit want
  | "swap!", [p, x] => place c p fun c l t => val c x (some t.inner) fun c m _ => fitE s c (.swap (c.ix l) (c.ix m)) t.inner want
  | "borrow", [p, .a b _, e] => lend c p b false e want
  | "borrow!", [p, .a b _, e] => lend c p b true e want
  | "slice", [a, o, n, .a r _, e] => do
    val c a none fun c l t => peel a c l t T.isArr fun c l t =>
      val c o (some u64) fun c i _ => val c n (some u64) fun c j _ => leafE c (.slice (c.ix l) (c.ix i) (c.ix j)) fun c m => ex (c.add r { l := m, t }) e want
  | "slice-as", [u, a, o, n, .a r _, e] => do
    let u ← ty c.tys u
    val c a none fun c l t => peel a c l t T.isArr fun c l t => val c o (some u64) fun c i _ => val c n (some u64) fun c j _ =>
      let t : T := .ref (match t with | .ref u _ => u | _ => false) (.arr u)
      leafE c (.prim .viewAs [c.ix l, c.ix i, c.ix j] t) fun c m => ex (c.add r { l := m, t }) e want
  | "split", [a, k, .a x _, .a y _, e] => do
    val c a none fun c l t => peel a c l t T.isArr fun c l t => val c k (some u64) fun c k _ =>
      leafE c (.lit 64 false 0) fun c z => leafE c (.slice (c.ix l) (c.ix z) (c.ix k)) fun c m =>
      leafE c (.len (c.ix l)) fun c n => leafE c (.ar .sub 64 false (c.ix n) (c.ix k)) fun c r =>
      leafE c (.slice (c.ix l) (c.ix k) (c.ix r)) fun c o => ex ((c.add x { l := m, t }).add y { l := o, t }) e want
  | "box", [.l [.a "new-arr" _, n, x] _] => do
    val c n (some u64) fun c l _ => val c x (match want with | some (.own (.arr t)) => some t | _ => none) fun c m t =>
      fitE s c (.newArr true (c.ix l) (c.ix m)) (.own (.arr t)) want
  | "box", [x] => val c x (match want with | some (.own t) => some t | _ => none) fun c l t => fitE s c (.new true (c.ix l)) (.own t) want
  | "unbox", [x] | "free%", [x] => val c x none fun c l t => match t with
    | .own (.arr _) => fitE s c .unit .unit want
    | .own t => fitE s c (.load (c.ix l)) t want
    | _ => fail s "unbox"
  | "drop", [x] | "drop%", [x] => val c x none fun c _ _ => fitE s c .unit .unit want
  | "grow!", [p, n, x] =>
    let grow := fun (c : C) (l : Nat) (t : T) (k : C → M X) => val c n (some u64) fun c i _ => val c x (some t.inner.inner) fun c j _ =>
      leafE c (.grow (c.ix l) (c.ix i) (c.ix j)) fun c _ => k c
    place c p fun c l t => match t with
      | .own (.arr a) => leafE c (.lend true (c.ix l)) fun c m => grow c m (.ref true (.arr a)) fun c => fit s c l t want
      -- (memory of the heap that is not there stops the program; that of a region is an error)
      | .ref _ (.own _) => peel p c l t T.isArr fun c l t => grow c l t fun c => fitE s c .unit .unit want
      | _ => peel p c l t T.isArr fun c l t => memory s c fun c => grow c l t fun c => fitE s c .unit .unit want
  | "slot!", [.a f _, g] => do
    ex c (.a f s.pos) none >>= fun (_, t) => val c (.a f s.pos) none fun c l _ => val c g t fun c m _ =>
      fitE s c (.prim .setSlot [c.ix l, c.ix m] .unit) .unit want
  | "load-fn", [u, b] => do
    let t ← ty c.tys u
    val c b none fun c l bt => peel b c l bt T.isArr fun c l _ => fitE s c (.prim .loadFn [c.ix l] t) t want
  | "map-file", [_, a, b, d] => do
    vals c [(a, some u64), (b, some u64), (d, some u64)] fun c ls =>
      let t : T := .ref (match want with | some (.ref u _) => u | _ => false) (.arr u8)
      fitE s c (.prim .mapFile (ls.map c.ix) t) t want
  | "dot", _ => vals' c xs fun c ls ts => do
      let t : T := if xs.length > 5 then .float 32 else match (ts.headD .unit).inner.inner with | .float b => .float b | _ => .num 32 true
      fitE s c (.prim .dot (ls.map c.ix) t) t want
  | "guard", [n, m, e] => vals c [(n, some u64), (m, some u64)] fun c _ => leafE c (.prim .coin [] .bool) fun c l => do
      let (e, t) ← ex c.lone e want
      return (.ite (c.ix l) (.bind (.leaf (.lit 64 false 1)) (.raise 0 u64 (t.getD .unit))) e, t)
  | "par", [a, b] => val c a (some .unit) fun c _ _ => val c b (some .unit) fun c _ _ => fitE s c .unit .unit want
  | "device", [_, .l [.a u _, t, p] _, e] => do
    let t : T := .ref true (← ty c.tys t)
    val c p (some u64) fun c l _ => leafE c (.prim .device [c.ix l] t) fun c m => ex (c.add u { l := m, t }) e want
  | "mmio-load", [p] => place c p fun c l t => fitE s c (.prim .mmioLoad [c.ix l] t.inner) t.inner want
  | "mmio-store", [p, x] => place c p fun c l t => val c x (some t.inner) fun c m _ => fitE s c (.prim .mmioStore [c.ix l, c.ix m] .unit) .unit want
  | "raise", [x] => val c x none fun c l t => return (.raise (c.ix l) t (want.getD .unit), want)
  | "hole", _ => return (.halt (want.getD .unit), want)
  | "try", e :: cs =>
    let rec go8 (e : M X) : List S → M X
      | [] => e
      | .l [.a "catch" _, .l [.a x _, u] _, h] _ :: r => do
        let t ← ty c.tys u
        let (a, ta) ← e
        let (b, tb) ← newVar c.up x c.n t h fun c => ex c h (want.or ta)
        go8 (match ta, tb with
          | none, some t' => return (.try t (endAs t' a) b, tb)
          | some t', none => return (.try t a (endAs t' b), ta)
          | _, _ => return (.try t a b, ta)) r
      | _ => fail s "try"
    -- what one `catch` raises the next one does not take: for that they would have to be one step of the core
    if cs.length > 1 && (cs.dropLast.any fun h => (h.each fun s => if s.head = "raise" then [()] else []).length > 0) then
      -- the errors are first put aside as values: the handler runs after the last `try`
      return ← aside s c e cs want
    go8 (if untold tb c e && want.isNone then do let (_, t) ← handlers c cs; ex c.lone e t else ex c.lone e want) cs
  | "match", e :: arms => val c e none fun c l t => match t with
      | .ref .. | .own _ => peel e c l t (fun a => match a with | .ref .. | .own _ | .arr _ => false | _ => true) fun c l t =>
          if t.inner.isData then rows s c [(l, t)] (arms.map fun a => ([S.nth a 0], [], a.kids.getLastD default)) want
          else leafE c (.load (c.ix l)) fun c l => rows s c [(l, t.inner)] (arms.map fun a => ([S.nth a 0], [], a.kids.getLastD default)) want
      | _ => rows s c [(l, t)] (arms.map fun a => ([S.nth a 0], [], a.kids.getLastD default)) want
  | "assert", _ | "admit", _ | "unfold", _ | "use", _ | "intro", _ | "inst", _ | "witness", _ | "obtain", _ => fitE s c .unit .unit want
  | "cast", [u, x] | "cast%", [u, x] => do
    let t ← ty c.tys u
    val c x (if untold tb c x then some t else none) fun c l a => match a, t with
      | .num b g, .num b' g' => fitE s c (.cast (w = "cast") b g b' g' (c.ix l)) t want
      | .bool, .num b g => fitE s c (.b2n b g (c.ix l)) t want
      | _, _ => fitE s c (.prim .conv [c.ix l] t) t want
  | _, _ =>
    if let some o := opOf w then if let [x, y] := xs then
      let hint ← if want.isSome then pure want else if untold tb c x && !untold tb c y then (·.2) <$> ex c.lone y none else pure none
      return ← val c x hint fun c l t => val c y (some t) fun c m _ => match t with
        | .num b g => fitE s c (.ar o b g (c.ix l) (c.ix m)) t want
        | .float _ => fitE s c (.prim .fop [c.ix l, c.ix m] t) t want
        | _ => fail s "an operation"
    if let some o := cmpOf w then if let [x, y] := xs then
      let hint ← if untold tb c x && !untold tb c y then (·.2) <$> ex c.lone y none else pure none
      return ← val c x hint fun c l t => val c y (some t) fun c m _ => match t with
        | .num b g => fitE s c (.cmp o b g (c.ix l) (c.ix m)) .bool want
        | .bool => fitE s c (.eqb o (c.ix l) (c.ix m)) .bool want
        | .float _ => fitE s c (.prim .fcmp [c.ix l, c.ix m] .bool) .bool want
        | .unit => fitE s c (.bit (o = .eq)) .bool want
        | _ => fail s "a comparison"
    if let some d := tb.fns.get? w then
      let ps := ((d.field ":in").map S.kids).getD []
      if ps.length = xs.length || !tb.types.contains w then
        if ps.length != xs.length then fail s "a call"
        let o := match d.field ":out" with | some o => S.nth o 1 | none => default
        return ← args c d.gens (xs.zip (ps.map (S.nth · 1))) o want fun c m ls => do
          let (g, call) ← target d w m
          if o.word = "never" then return (.bind (call (ls.map c.ix)) (.halt (want.getD .unit)), want)
          out s c (call (ls.map c.ix)) g.out want
    if tb.types.contains w then return ← make c s w none xs want
    match w.splitOn "." with
    | [n, v] => if tb.types.contains n then return ← make c s n (some v) xs want
    | _ => pure ()
    fail s s!"the form {w}"

/-- An expression that never gives a value, where one of the type wanted is. -/
partial def done (_ : C) (e : E) (want : Option T) : M X := return match want with | some t => (endAs t e, want) | none => (e, none)

/-- The value of a call as one of the type wanted. -/
partial def out (s : S) (c : C) (e : E) (t : T) (want : Option T) : M X := do
  if want.getD t = t then return (e, some t)
  bindE c e fun c l => fit s c l t want

/-- x as a value of type t, that as one of the type wanted. -/
partial def into (s : S) (c : C) (x : S) (t : T) (want : Option T) : M X := do
  if want.getD t = t then return ← ex c x (some t)
  val c x (some t) fun c l t => fit s c l t want

/-- Two ways, whose types must be one. -/
partial def two (s : S) (c : C) (a b : S) (want : Option T) : M (E × E × Option T) := do
  if want.isSome then return ((← ex c a want).1, (← ex c b want).1, want)
  let tb ← read
  if untold tb c a && !untold tb c b then
    let (_, t) ← ex c b none
    if t.isSome then return ← two s c a b t
  let first : Option X ← try (some <$> ex c a none) catch e => (do
    -- a does not tell its type: b does
    let (_, t) ← try ex c b none catch _ => throw e
    if t.isNone then throw e
    pure none)
  let some (x, tx) := first | return ← two s c a b (← ex c b none).2
  match tx with
  | none => let (y, ty) ← ex c b none; return (match ty with | some t => endAs t x | none => x, y, ty)
  | some t =>
    if untold tb c b then return (x, (← ex c b tx).1, tx)
    let (y, ty) ← try ex c b none catch _ => ex c b tx
    match ty with
    | none => return (x, endAs t y, tx)
    | some u => if t = u then return (x, y, tx) else match t, u with
      | .ref _ a', .ref _ b' => if a' = b' then two s c a b (some (.ref false a')) else wrong s u t
      | _, _ => wrong s u t

/-- `and` (all), `or`: the rest is looked at only if it may still change the answer. -/
partial def both (c : C) (xs : List S) (all : Bool) (want : Option T) (s : S) : M X := do
  match xs with
  | [] => fitE s c (.bit all) .bool want
  | [x] => ex c x (some .bool)
  | x :: r => val c x (some .bool) fun c l _ => do
    let (e, _) ← both c r all want s
    let no : E := .leaf (.bit !all)
    return (if all then .ite (c.ix l) e no else .ite (c.ix l) no e, some .bool)

/-- The value of s in a variable. -/
partial def val (c : C) (s : S) (want : Option T) (k : C → Nat → T → M X) : M X := do
  if let .a w _ := s then if let some v := c.vars.lookup w then if !v.cell && want.getD v.t = v.t then return ← k c v.l v.t
  let (e, t) ← ex c.lone s want
  match t with
  | none => return (e, none)
  | some t => bindE c e fun c l => k c l t

partial def vals (c : C) (xs : List (S × Option T)) (k : C → List Nat → M X) : M X := do
  match xs with
  | [] => k c []
  | (x, want) :: r =>
    -- the type of the value is kept beside it, under a name no program can write
    let on := fun (c : C) (l : Nat) (t : T) => vals (if want.isNone then c.add s!"%{l}" { l, t } else c) r fun c ls => k c (l :: ls)
    val c x want on
partial def vals' (c : C) (xs : List S) (k : C → List Nat → List T → M X) : M X := do
  match xs with
  | [] => k c [] []
  | x :: r => val c x (if untold (← read) c x then some u64 else none) fun c l t => vals' c r fun c ls ts => k c (l :: ls) (t :: ts)

/-- The place s names, as a reference to it: a variable in a cell, a field of what is referred to; else the value of s. -/
partial def place (c : C) (s : S) (k : C → Nat → T → M X) : M X := do
  match s with
  | .a w _ => match c.vars.lookup w with
    | some v => if v.cell then k c v.l (.ref true v.t) else k c v.l v.t
    | none => val c s none k
  | .l [.a "." _, a, .a f _] _ => place c a fun c l t => peel a c l t T.isData fun c l t => do
    let .ref u (.data d) := t | fail s "a field"
    let some (n, _) := (← get).dataOf[d]? | fail s "a field"
    let some i := (((← read).types.get? n).map fieldsOf).bind (·.idxOf? f) | fail s s!"the field {f}"
    let some ft := ((← get).datas[d]?).bind fun vs => (vs[0]?).bind (·[i]?) | fail s s!"the field {f}"
    leafE c (.field (c.ix l) i) fun c l => k c l (.ref u ft)
  | _ => val c s none k

/-- A reference to element i of a. -/
partial def elem (c : C) (a i : S) (k : C → Nat → T → M X) : M X :=
  val c a none fun c l t => peel a c l t T.isArr fun c l t => val c i (some u64) fun c m _ =>
    leafE c (.at (c.ix l) (c.ix m)) fun c l => k c l (.ref (match t with | .ref u _ => u | _ => false) t.inner.inner)

/-- Memory of a region may run out. -/
partial def memory (s : S) (c : C) (k : C → M X) : M X := leafE c (.prim .coin [] .bool) fun c l => do
  let .data o ← named s "oom" [] | fail s "oom"
  let (e, t) ← k c
  return (.ite (c.ix l) (.bind (.leaf (.mk o 0 [])) (.raise 0 (.data o) (t.getD .unit))) e, t)

/-- What p refers to as b in e. -/
partial def lend (c : C) (p : S) (b : String) (u : Bool) (e : S) (want : Option T) : M X :=
  let go8 := fun (c : C) (l : Nat) (t : T) => match t with
    | .own a | .ref _ a => if u then match t with
        | .ref .. => ex (c.add b { l, t }) e want
        | _ => leafE c (.lend true (c.ix l)) fun c l => ex (c.add b { l, t := .ref true a }) e want
      else leafE c (.lend false (c.ix l)) fun c l => ex (c.add b { l, t := .ref false a }) e want
    | t => leafE c (.new false (c.ix l)) fun c l => leafE c (.lend u (c.ix l)) fun c l => ex (c.add b { l, t := .ref u t }) e want
  match p with
  | .a w _ => match c.vars.lookup w with
    | some v => go8 c v.l (if v.cell then .ref true v.t else v.t)
    | none => val c p none go8
  | _ => val c p none go8

/-- Arguments for parameters whose types name the type parameters gs. -/
partial def args (c : C) (gs : List String) (xs : List (S × S)) (o : S) (want : Option T) (k : C → List (String × T) → List Nat → M X) : M X := do
  let tb ← read
  -- the names of the type parameters mean what stands beside them here, all others what they mean around
  let rec go9 (c : C) (m : List (String × T)) (xs : List (S × S)) (ls : List Nat) : M X := do
    match xs with
    | [] =>
      let m ← if gs.all fun g => (m.lookup g).isSome then pure m else match want with | some t => unify gs o t m | none => pure m
      k c m ls.reverse
    | (x, p) :: r =>
      let known := fun (m : List (String × T)) => !mentions (gs.filter fun g => (m.lookup g).isNone) p
      let mut m := m
      if !known m && (untold tb c x || (tb.fns.contains x.word && (c.vars.lookup x.word).isNone)) then
        for (y, q) in r do
          if !known m && !untold tb c y && mentions gs q then if let (_, some t) ← ex c.lone y none then m ← unify gs q t m
        if !known m then if let some t := want then m ← unify gs o t m
      if known m then
        let t ← part' m p
        val c x (some t) fun c l _ => go9 c m r (l :: ls)
      else
        val c x none fun c l t => do
          let m ← unify gs p t m
          if !known m then fail x "the type parameters"
          let t' ← part' m p
          if t = t' then go9 c m r (l :: ls) else
            let (e, _) ← fit x c l t (some t')
            bindE c e fun c l => go9 c m r (l :: ls)
  go9 c [] xs []
where part' (m : List (String × T)) (p : S) : M T := part m p

/-- A struct, or variant v of an enum. -/
partial def make (c : C) (s : S) (n : String) (v : Option String) (xs : List S) (want : Option T) : M X := do
  let some d := (← read).types.get? n | fail s "a type"
  let raw := rawParts d v
  if raw.length != xs.length then fail s s!"the parts of {n}"
  let gs := d.gens
  let all : S := if gs.isEmpty then .a n s.pos else .l (.a n s.pos :: gs.map (.a · s.pos)) s.pos
  args c gs (xs.zip raw) all want fun c m ls => do
    let as ← gs.mapM fun g => match m.lookup g with | some t => pure t | none => fail s s!"the type parameters of {n}"
    let t ← named s n as
    let .data k := t | fail s s!"the type {n}"
    let g ← match v with | none => pure 0 | some v => match (variants d).idxOf? v with | some i => pure i | none => fail s s!"the variant {v}"
    fitE s c (.mk k g (ls.map c.ix)) t want

/-- The type the first handler that tells one gives. -/
partial def handlers (c : C) (cs : List S) : M X := do
  for h in cs do
    if let .l [_, .l [.a x _, u] _, h] _ := h then
      let t ← ty c.tys u
      let r ← newVar c.up x c.n t h fun c => ex c h none
      if r.2.isSome then return r
  return (.halt .unit, none)

/-- `try` with several handlers that raise errors themselves. -/
partial def aside (s : S) (c : C) (e : S) (cs : List S) (want : Option T) : M X := do
  let ts ← cs.mapM fun h => ty c.tys (S.nth (S.nth h 1) 1)
  let some t ← (do if want.isSome then return want else return (← ex c.lone e none).2) | fail s "try"
  -- an enum of the program's own for it: the value, or one of the errors
  let k ← modifyGet fun st => (st.datas.size, { st with datas := st.datas.push ([t] :: ts.map ([·])).toArray, dataOf := st.dataOf.push ("", []) })
  let (a, _) ← val c e (some t) fun c l _ => return (.leaf (.mk k 0 [c.ix l]), some (.data k))
  let a := endAs (.data k) a
  let a := (ts.zipIdx.foldl (fun a (t, i) => E.try t a (.leaf (.mk k (i + 1) [0]))) a)
  bindE c a fun c l => do
    let ok : E := .leaf (.var 0)
    let hs ← cs.zip ts |>.mapM fun (h, t') => do
      let x := (S.nth (S.nth h 1) 0).word
      let b := S.nth h 2
      let (e, _) ← newVar c.up x c.n t' b fun c => ex c b (some t)
      return e
    return (.sw false (c.ix l) (.arm ok (hs.foldr .arm .nil)) (.halt t) t, some t)

/-- The arms of a `match`: for each value a pattern; names given already; what is done. -/
partial def rows (s : S) (c : C) (vs : List (Nat × T)) (rs : List (List S × List (String × Nat × T) × S)) (want : Option T) : M X := do
  let tb ← read
  let isName := fun (p : S) (t : T) => match p with
    | .a w _ => w = "_" || !(w.toInt?.isSome || t = .bool && (w = "true" || w = "false") || t.inner.isData && ((match w.splitOn "." with | [n, _] => tb.types.contains n | _ => false) || tb.types.contains w))
    | _ => false
  match rs with
  | [] => return (.halt (want.getD .unit), want)
  | (ps, bs, b) :: rest =>
    match (ps.zip vs).findIdx? fun (p, _, t) => !isName p t with
    | none =>
      let names := bs ++ (ps.zip vs).filterMap fun (p, l, t) => if p.word = "_" then none else some (p.word, l, t)
      let rec go11 (c : C) : List (String × Nat × T) → M X
        | [] => ex c b want
        | (x, l, t) :: r => match t with
          -- (an array that is a part is a reference to it, also behind one)
          | .ref u (.ref true (.arr a)) => leafE c (.load (c.ix l)) fun c l => leafE c (.lend u (c.ix l)) fun c l => go11 (c.add x { l, t := .ref u (.arr a) }) r
          | _ => newVar c x l t b (go11 · r)
      go11 c names
    | some j =>
      let (l, t) := vs.getD j default
      -- the row without its j-th value
      let named := fun (p : S) (bs : List (String × Nat × T)) => if p.word = "_" then bs else (p.word, l, t) :: bs
      let (byRef, dt) := match t with | .ref _ (.data k) => (true, some k) | .data k => (false, some k) | _ => (false, none)
      match dt with
      | some k =>
        let some (n, _) := (← get).dataOf[k]? | fail s "match"
        let some d := tb.types.get? n | fail s "match"
        let tags := match variants d with | [] => [n] | vs => vs.map fun v => s!"{n}.{v}"
        let parts := ((← get).datas[k]?).getD #[]
        let said := rs.filterMap fun (ps, _, _) => let p := ps.getD j default; if isName p t then none else some (match p with | .a w _ => w | p => p.head)
        for w in said do if !tags.contains w then fail s s!"match: {w} is no {n}"
        let others := rs.filterMap fun (ps, bs, b) => let p := ps.getD j default; if isName p t then some (ps.eraseIdx j, named p bs, b) else none
        let all := tags.all said.contains
        -- one arm after the other, with the type the first of them gives
        let run := fun (want : Option T) => do
          let mut arms : List (Option E) := []
          let mut got : Option T := want
          for (tag, g) in tags.zipIdx do
            if !said.contains tag then arms := none :: arms; continue
            let ts := (parts[g]?).getD []
            let m := ts.length
            let c' := c.up m
            let new := ts.zipIdx.map fun (t', i) => (c'.n - 1 - i, match t with | .ref u _ => T.ref u t' | _ => t')
            let rs' := rs.filterMap fun (ps, bs, b) =>
              let p := ps.getD j default
              if isName p t then some (List.replicate m (.a "_" 0) ++ ps.eraseIdx j, named p bs, b)
              else if (match p with | .a w _ => w | p => p.head) = tag then some ((p.kids.drop 1) ++ ps.eraseIdx j, bs, b) else none
            let (e, te) ← rows s c' (new ++ vs.eraseIdx j) rs' got
            if got.isNone then got := te
            arms := some (match te with | none => e | some _ => e) :: arms
          let (d, td) ← if all then pure (E.halt (got.getD .unit), got) else rows s c (vs.eraseIdx j) others got
          return (arms.reverse, d, got.or td)
        let mut (arms, d, got) ← try run want catch e => match want with
          | some _ => throw e
          | none => do
            -- the first arm does not tell the type: one after it does
            let mut found : Option T := none
            for (tag, g) in tags.zipIdx do
              if found.isNone then
                let ts := (parts[g]?).getD []
                let c' := c.up ts.length
                let new := ts.zipIdx.map fun (t', i) => (c'.n - 1 - i, match t with | .ref u _ => T.ref u t' | _ => t')
                let rs' := rs.filterMap fun (ps, bs, b) =>
                  let p := ps.getD j default
                  if isName p t then some (List.replicate ts.length (.a "_" 0) ++ ps.eraseIdx j, named p bs, b)
                  else if (match p with | .a w _ => w | p => p.head) = tag then some ((p.kids.drop 1) ++ ps.eraseIdx j, bs, b) else none
                found ← try (·.2) <$> rows s c' (new ++ vs.eraseIdx j) rs' none catch _ => pure none
            if found.isNone then throw e else run found
        -- arms that never give a value take the type of the others
        let u := got.getD .unit
        let arms' := arms.foldr (fun a r => match a with | some e => Arms.arm (endAs u e) r | none => .skip r) Arms.nil
        return (.sw byRef (c.ix l) arms' (endAs u d) u, got)
      | none =>
        let p := ps.getD j default
        let same := fun (q : S) => q.word = p.word
        let yes := rs.filterMap fun (ps, bs, b) => let q := ps.getD j default
          if isName q t then some (ps.eraseIdx j, named q bs, b) else if same q then some (ps.eraseIdx j, bs, b) else none
        let no := rs.filter fun (ps, _, _) => !same (ps.getD j default)
        let _ := rest
        val c p (some t) fun c m _ => leafE c (if t = .bool then .eqb .eq (c.ix l) (c.ix m) else match t with
            | .num b g => .cmp .eq b g (c.ix l) (c.ix m) | _ => .bit false) fun c q => do
          let vs' := vs.eraseIdx j
          -- (true and false are all there is)
          let other := if t = .bool && !(no.any fun (ps, _, _) => isName (ps.getD j default) t) && !no.isEmpty then
              no.map fun (ps, bs, b) => (ps.set j (.a "_" 0), bs, b) else no
          let (a, ta) ← try rows s c vs' yes want catch e => (do
            if want.isSome then throw e
            let (_, t) ← rows s c vs other none
            if t.isNone then throw e
            rows s c vs' yes t)
          let (b, tb) ← rows s c vs other (want.or ta)
          match ta, tb with
          | none, some t => return (.ite (c.ix q) (endAs t a) b, tb)
          | some t, none => return (.ite (c.ix q) a (endAs t b), ta)
          | _, _ => return (.ite (c.ix q) a b, ta)
end

/-! ### Programs -/

/-- The body of a function of the core. -/
def bodyOf (src : Src) (g : Sig) : M E := do
  let n := g.ps.length
  let c : C := { n }
  match src with
  | .defn f as =>
    let some d := (← read).fns.get? f | throw s!"the function {f}"
    let some b := d.field ":body" | fail d "no body"
    let ps := ((d.field ":in").map S.kids).getD []
    let c := { c with tys := d.gens.zip as }
    let rec go (c : C) : List ((S × T) × Nat) → M X
      | [] => ex c b (some g.out)
      | ((p, t), i) :: r => newVar c (S.nth p 0).word (n - 1 - i) t b (go · r)
    return (← go c (ps.zip g.ps).zipIdx).1
  | .wrap (.defn f as) _ =>
    let some d := (← read).fns.get? f | throw s!"the function {f}"
    let (h, call) ← target d f (d.gens.zip as)
    let s := d
    if h.ps.length != n then fail s "a function as a value"
    let rec goArgs (c : C) (ls : List Nat) : List ((T × T) × Nat) → M X
      | [] => out s c (call (ls.reverse.map c.ix)) h.out (some g.out)
      | ((t, u), i) :: r => do let (e, _) ← fit s c (n - 1 - i) t (some u); bindE c e fun c l => goArgs c (l :: ls) r
    return (← goArgs c [] (g.ps.zip h.ps).zipIdx).1
  | _ => throw "a function"

def table (forms : List S) : Tab × List String := Id.run do
  let mut t : Tab := {}
  let mut order : List String := []
  for x in forms do
    let d := if x.head = "publish" then S.nth x 1 else x
    let n := (S.nth d 1).word
    match d.head with
    | "deftype" => t := { t with types := t.types.insert n d }
    | "defn" | "extern" => if !d.expands then t := { t with fns := t.fns.insert n d }; if d.head = "defn" then order := n :: order
    | _ => pure ()
  return (t, order.reverse)

/-- The program, and the functions that could not be read, with the reason; those are left as ones that stop. -/
def program (forms : List S) : Prog × Array (Src × Sig) × List (String × String) × St := Id.run do
  let (tb, order) := table forms
  let mut st : St := {}
  let mut bad : List (String × String) := []
  for n in order do
    let some d := tb.fns.get? n | continue
    if !d.gens.isEmpty || d.head = "extern" then continue
    match (sigOf d [] >>= fnNo (.defn n [])).run tb |>.run st with
    | .ok (_, s) => st := s
    | .error e => bad := (n, e) :: bad
  let mut fns : Array Fn := #[]
  while fns.size < st.fns.size do
    let (src, g) := st.fns[fns.size]!
    match ((bodyOf src g).run tb).run st with
    | .ok (b, s) => st := s; fns := fns.push { sig := g, body := b }
    | .error e =>
      let rec name : Src → String | .defn n as => if as.isEmpty then n else s!"{n} {(as.map (T.show st))}" | .wrap s _ => name s ++ " as a value"
      bad := (name src, e) :: bad; fns := fns.push { sig := g, body := .halt g.out }
  return ({ D := { datas := st.datas, fns := st.sigs }, fns, exts := st.exts }, st.fns, bad.reverse, st)

def Src.show (st : St) : Src → String
  | .defn n as => if as.isEmpty then n else s!"{n} {(as.map (T.show st))}" | .wrap s _ => s.show st ++ " as a value"

/-- Checks the text; what is wrong, line by line, and the sums. -/
def check (text : ByteArray) : List String × Bool := Id.run do
  let forms := Ki.Read.parse text
  let (P, src, bad, st) := program forms
  let mut said : List String := bad.map fun (n, e) => s!"types not read: {n}: {e}"
  let mut n := 0
  for (f, i) in P.fns.toList.zipIdx do
    if infer P f.sig.ps none f.sig.errs f.body = some f.sig.out then n := n + 1
    else said := said ++ [s!"types not right: {(src.getD i default).1.show st}"]
  let ok := said.isEmpty && P.check
  return (said ++ [s!"types right in {n - bad.length} of {P.fns.size} functions"], ok)
end Ki.Types.Read
