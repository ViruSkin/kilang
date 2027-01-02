import Ki.Check
import Std.Data.HashMap
import Std.Data.HashSet
/-!
From the text of a program of Ki, and the list kic writes of the checks it left out, to the core.

What is said here of the meaning of a form of Ki is taken on trust, like `Ki.Core`. What is taken on trust of kic: the program
passed its checks of types, effects and borrows. Not on trust are the conditions put after `says` and into the `inv` of loops
(`guesses`): the checker shows them or they are dropped.

A form the core has no word for becomes `other`: a value of which only the type is known. A function with a form that cannot be
read at all is left out as a whole: calls of it are `other`, and of its checks nothing is confirmed.
-/
namespace Ki.Read

/-! ### The text -/

/-- A form and its place in the text. -/
inductive S where
  | a (w : String) (p : Nat)
  | l (xs : List S) (p : Nat)
  deriving Inhabited, Repr

def S.pos : S → Nat | .a _ p | .l _ p => p
def S.word : S → String | .a w _ => w | .l .. => ""
def S.kids : S → List S | .l xs _ => xs | .a .. => []
def S.head (s : S) : String := match s with | .l (.a w _ :: _) _ => w | _ => ""
def S.size : S → Nat | .a .. => 1 | .l xs _ => xs.attach.foldl (fun n ⟨x, _⟩ => n + x.size) 1

partial def S.words : S → List String | .a w _ => [w] | .l xs _ => xs.flatMap S.words

/-- The type `s`, where the names in `m` mean what stands beside them. -/
partial def S.mean (m : List (String × S)) : S → S
  | .a w p => (m.lookup w).getD (.a w p)
  | .l xs p => .l (xs.map (S.mean m)) p

/-- The same for the types in the parameters, the result and the expressions of a definition. -/
partial def S.means (m : List (String × S)) : S → S
  | .a w p => .a w p
  | .l (.a w q :: t :: xs) p =>
    if ["the", "cast", "cast%", "arr-of", "slice-as", "load-fn"].contains w then .l (.a w q :: t.mean m :: xs.map (S.means m)) p
    else .l (.a w q :: (t :: xs).map (S.means m)) p
  | .l xs p => .l (xs.map (S.means m)) p

/-- A function made of a closure, or for one, has a field `:is` ((name type) ...): in its types the names mean these. The rest of the
checker reads the function as it is without that field. -/
partial def S.made : S → S
  | .l (.a "publish" q :: d :: xs) p => .l (.a "publish" q :: d.made :: xs) p
  | .l xs p =>
    let is : Option S := (xs.zip (xs.drop 1)).findSome? fun (k, v) => if k.word = ":is" then some v else none
    match is with
    | some i =>
      let m := i.kids.map fun x => ((x.kids.getD 0 default).word, x.kids.getD 1 default)
      let ty (x : S) : S := match x with | .l (n :: t :: r) p => .l (n :: t.mean m :: r) p | x => x
      let rec go : List S → List S
        | .a ":is" _ :: _ :: r => go r
        | .a ":in" q :: v :: r => .a ":in" q :: (match v with | .l ps p => .l (ps.map ty) p | v => v) :: go r
        | .a ":out" q :: v :: r => .a ":out" q :: ty v :: go r
        | x :: r => x.means m :: go r
        | [] => []
      .l (go xs) p
    | none => .l xs p
  | s => s

/-- The forms of a text, as they are written. -/
partial def forms (b : ByteArray) : List S := Id.run do
  let mut stack : List (Nat × Array S) := []
  let mut cur : Array S := #[]
  let mut start := 0
  let mut i := 0
  let n := b.size
  while i < n do
    let c := b.get! i
    if c = 59 then
      while i < n && b.get! i != 10 do i := i + 1
    else if c ≤ 32 then i := i + 1
    else if c = 40 then
      stack := (start, cur) :: stack; cur := #[]; start := i; i := i + 1
    else if c = 41 then
      let x := S.l cur.toList start
      match stack with
      | (s, up) :: r => cur := up.push x; start := s; stack := r
      | [] => cur := #[x]
      i := i + 1
    else if c = 34 then
      let p := i
      i := i + 1
      while i < n && b.get! i != 34 do i := if b.get! i = 92 then i + 2 else i + 1
      i := i + 1
      cur := cur.push (.a ((String.fromUTF8? (b.extract p i)).getD "\"") p)
    else
      let p := i
      while i < n && b.get! i > 32 && b.get! i != 40 && b.get! i != 41 && b.get! i != 59 && b.get! i != 34 do i := i + 1
      cur := cur.push (.a ((String.fromUTF8? (b.extract p i)).getD "?") p)
  return cur.toList

def parse (b : ByteArray) : List S := (forms b).map S.made

/-- A line of the list: the kind of check, its place, the copy of the function. The value: was it left out?
Of the kind `F`: this copy of the function is in the program. Lines of other kinds (`E`, `K`) are for `ki-check code`: no checks. -/
abbrev Claims := Std.HashMap (Char × Nat × Nat) Bool

def claims (t : String) : Claims := Id.run do
  let mut m : Claims := {}
  for l in t.splitOn "\n" do
    match l.splitOn " " with
    | [k, p, c, _, o] =>
      if k.length = 1 && "+-*/%gscpvF".contains k.front then
        match p.toNat?, c.toNat? with
        | some p, some c => m := m.insert (k.front, p, c) (o = "1" || m.getD (k.front, p, c) false)
        | _, _ => pure ()
    | _ => pure ()
  return m

/-! ### Types -/

inductive Ty where
  | int (t : IntTy) | bool | unit | float | str | never
  | ref (t : Ty) | arr (t : Ty) | own (t : Ty)
  | name (n : String) (as : List Ty)
  | fn (ps : List Ty) (out : Ty)
  /-- a function with type parameters, held in a variable -/
  | poly (f : String)
  | unk
  deriving Inhabited, BEq, Repr

def base : String → Option Ty
  | "u8" => some (.int ⟨7, false⟩) | "u16" => some (.int ⟨15, false⟩) | "u32" => some (.int ⟨31, false⟩) | "u64" => some (.int ⟨63, false⟩)
  | "i8" => some (.int ⟨7, true⟩) | "i16" => some (.int ⟨15, true⟩) | "i32" => some (.int ⟨31, true⟩) | "i64" => some (.int ⟨63, true⟩)
  | "bool" => some .bool | "unit" => some .unit | "f16" | "f32" | "f64" => some .float | "str" => some .str | "never" => some .never
  | _ => none

def u64 : IntTy := ⟨63, false⟩
def truth : IntTy := ⟨0, false⟩

partial def typ : S → Ty
  | .a w _ => (base w).getD (.name w [])
  | .l xs _ => match xs with
    | [.a "&" _, _, t] | [.a "&!" _, _, t] => .ref (typ t)
    | [.a "arr" _, t] => .arr (typ t)
    | [.a "own" _, t] => .own (typ t)
    | .a "refine" _ :: .l (_ :: t :: _) _ :: _ => typ t
    -- (-> (regions)? (parameters) result effects ...), the result with a name or without
    | .a "->" _ :: r => match r.takeWhile (fun x => !x.word.startsWith ":") with
      | [_, ps, o, _] | [ps, o, _] => .fn (ps.kids.map fun p => match p with
          -- (name type) or a type
          | .l [.a w _, u] _ => if w = "arr" || w = "own" then typ p else typ u
          | _ => typ p) (match o with
        | .l [.a w _, u] _ => if w = "arr" || w = "own" then typ o else typ u
        | _ => typ o)
      | _ => .unk
    | .a w _ :: r => .name w (r.map typ)
    | _ => .unk

/-- The number a value of the type is, if it is one. -/
def Ty.num : Ty → Option IntTy | .int t => some t | .bool => some truth | _ => none

/-- What the elements are, of a reference to an array; `own` ones may grow, so their length is not taken as fixed. -/
def Ty.elem : Ty → Option Ty
  | .ref (.arr t) | .arr t => some t
  | .str | .ref .str => some (.int ⟨7, false⟩)
  | _ => none

def Ty.fixed (t : Ty) : Bool := t.elem.isSome

def isLit (w : String) : Bool := w.toInt?.isSome

/-! ### The program -/

/-- The value of a field of a definition: `(defn f :in ...)`. -/
def S.field (d : S) (k : String) : Option S :=
  let rec go : List S → Option S
    | .a w _ :: x :: r => if w = k then some x else go (x :: r)
    | _ :: r => go r
    | [] => none
  go d.kids

/-- The type parameters that the type p of a parameter names, as the type u of the argument gives them. -/
partial def bindTys (gs : List String) (p u : Ty) : List (String × Ty) :=
  match p, u with
  | _, .unk | _, .never => []
  | .name n ps, u => if gs.contains n then [(n, u)] else match u with
    | .name m us => if n = m && ps.length = us.length then (ps.zip us).flatMap fun (p, u) => bindTys gs p u else []
    | _ => []
  | .ref p, .ref u | .arr p, .arr u | .own p, .own u => bindTys gs p u
  | .fn ps o, .fn qs v => (ps.zip qs).flatMap (fun (p, q) => bindTys gs p q) ++ bindTys gs o v
  | _, _ => []

/-- `unk` stands for a type parameter that is not known. -/
partial def putTys (gs : List String) (b : List (String × Ty)) (p : Ty) : Ty :=
  match p with
  | .name n ps => if gs.contains n then (b.lookup n).getD .unk else .name n (ps.map (putTys gs b))
  | .ref p => .ref (putTys gs b p)
  | .arr p => .arr (putTys gs b p)
  | .own p => .own (putTys gs b p)
  | .fn ps o => .fn (ps.map (putTys gs b)) (putTys gs b o)
  | p => p

/-- Does it run in `kic` itself, for macros? Then it is no part of the program. -/
def S.expands (d : S) : Bool := ((d.field ":eff").map (·.words.contains "expand")).getD false

/-- The names of the type parameters of a definition. -/
def S.gens (d : S) : List String := ((d.field ":gen").map (fun g => g.kids.map fun x => (x.kids.headD default).word)).getD []

/-- Of the arguments of a type the last ones are for its type parameters, those before for its regions. -/
def argTys (gs : List String) (as : List Ty) : List (String × Ty) :=
  if as.length < gs.length then [] else gs.zip (as.drop (as.length - gs.length))

/-- A variable: its value, its type, and the values of those fields of the struct it refers to that are never written.
`loose`: it may change (it is lent to be written), so its place says nothing. -/
structure Var where
  a : Atom
  ty : Ty
  fs : List (String × Atom) := []
  loose : Bool := false
  /-- a reference to a number that is a field: the kind of the field and the struct -/
  at' : Option (Nat × Atom) := none
  /-- numbers in the struct as they were when the function was called -/
  olds : List (String × Atom) := []
  oldAt : List (Nat × Atom) := []
  deriving Inhabited

abbrev Vars := List (String × Var)

structure Fn where
  idx : Nat
  d : S
  params : List (String × Ty)
  /-- arrays that are fields of the struct a parameter refers to: they are given to the function as parameters too -/
  more : List (Nat × String)
  /-- numbers in structs that `:post` speaks of with `old`: what they were before the call is given as parameters after `more` -/
  olds : List (Nat × String) := []
  /-- the same for elements of arrays, at an index written out -/
  oldAt : List (Nat × Nat) := []
  out : Ty
  /-- what it may write, as its parameters tell -/
  may : Touch := .every
  /-- its type parameters -/
  gens : List String := []
  hasPre : Bool
  ok : Bool

/-- The number that the elements of the array given as parameter i are. -/
def Fn.elemNum (f : Fn) (i : Nat) : Option IntTy := ((f.params.map (·.2)).getD i Ty.unk).elem.bind Ty.num

structure Tab where
  types : Std.HashMap String S := {}
  specs : Std.HashMap String S := {}
  fns : Std.HashMap String Fn := {}
  /-- fields that are written somewhere -/
  written : Std.HashSet String := {}
  claims : Claims := {}
  /-- does some type of functions in the program say a `:pre`? -/
  typePre : Bool := false
  /-- the kinds of memory: 0 for the elements of all arrays, then a number for each name of a field -/
  kinds : Std.HashMap String Nat := {}
  /-- the names of fields that hold a number of the type, as kinds -/
  holds : List (IntTy × Nat) := []
  /-- the kinds of fields whose type is, or has in it, a type parameter -/
  vague : Nat := 0
  /-- numbers written out that fields are compared with somewhere: for guesses -/
  bounds : List (Nat × Int) := []
  /-- functions that are used as values; none is known if the program is not whole -/
  values : Option (List String) := none
  /-- both copies of each function, with nothing in them but what the parameters let them write -/
  mays : List Fun := []

def Tab.fields (t : Tab) (ty : Ty) : List (String × Ty) :=
  match ty with
  | .ref (.name n as) | .name n as => match t.types.get? n with
    | some d => match d.field ":body" with
      | some (.l (.a "struct" _ :: fs) _) => fs.filterMap fun
        | .l [.a f _, u] _ => some (f, putTys d.gens (argTys d.gens as) (typ u))
        | _ => none
      | _ => []
    | none => []
  | _ => []

/-- The fields whose value stays the same as long as the struct is there: arrays, never written. -/
def Tab.stays (t : Tab) (ty : Ty) : List String :=
  match ty with
  | .ref (.name ..) => (t.fields ty).filterMap fun (f, u) => if u.fixed && !t.written.contains f then some f else none
  | _ => []

/-- What may be written through a reference to a number of type t of which nothing else is known. -/
def Tab.through (t : Tab) (u : IntTy) : Touch := ⟨false, t.holds.foldl (fun n (v, k) => if u == v then n ||| 2 ^ k else n) (1 ||| t.vague), .none⟩

/-- The kinds of memory a value of the type takes; all if that is not seen. -/
partial def Tab.takes (t : Tab) (ty : Ty) (deep : Nat := 8) : Touch :=
  match ty with
  -- (an array in a struct is a reference to it)
  | .int _ | .bool | .unit | .float | .str | .never | .ref _ | .arr _ | .fn .. => .none
  | .name .. => match deep, t.fields ty with
    | 0, _ | _, [] => .every
    | d + 1, fs => fs.foldl (fun w (f, u) => (w.join (.one (t.kinds.getD f 0))).join (t.takes u d)) .none
  | _ => .every

mutual
/-- What may be written by who holds a value of the type s: only what a `&!` in it leads to. -/
partial def Tab.gives (t : Tab) (s : S) (deep : Nat := 6) : Touch :=
  match s with
  | .l [.a "&!" _, _, u] _ => t.inner u deep
  | .l (.a "&" _ :: _) _ | .l (.a "->" _ :: _) _ => .none
  | .l (.a "refine" _ :: .l (_ :: u :: _) _ :: _) _ => t.gives u deep
  | .l [.a "own" _, u] _ => t.inner u deep
  | .a w _ => if (base w).isSome then .none else t.parts' s deep
  | _ => t.parts' s deep
/-- What may be written by who may write the value of type s itself. -/
partial def Tab.inner (t : Tab) (s : S) (deep : Nat) : Touch :=
  match typ s with
  | .int u => t.through u
  | .bool => t.through truth
  | .unit | .float | .never => .none
  | .str => .one 0
  | .arr _ => match s with
    | .l [_, u] _ => (Touch.one 0).join (if (typ u).num.isSome || (typ u) == .float then .none else t.inner u deep)
    | _ => .every
  | .ref _ | .fn .. => t.gives s deep
  | .own _ => match s with | .l [_, u] _ => t.inner u deep | _ => .every
  | ty => (t.takes ty).join (t.parts' s deep)
/-- The same for the fields of a struct; all of the memory if it is not one. -/
partial def Tab.parts' (t : Tab) (s : S) (deep : Nat) : Touch :=
  match deep, typ s with
  | d + 1, .name n _ => match (t.types.get? n).bind (·.field ":body") with
    | some (.l (.a "struct" _ :: fs) _) => if ((t.types.get? n).bind (·.field ":gen")).isSome then .every else
      fs.foldl (fun w f => w.join (t.gives (f.kids.getD 1 default) d)) .none
    | _ => .every
  | _, _ => .every
end

/-- The kind of the field f of the struct a reference of type ty refers to, and the type of the number it holds. -/
def Tab.cell (t : Tab) (ty : Ty) (f : String) : Option (Nat × IntTy) :=
  match ty with
  | .ref (.name ..) => do
    let u ← (← (t.fields ty).lookup f).num
    return (← t.kinds.get? f, u)
  | _ => none

/-! ### Conditions: what `:pre`, `:post` and `:inv` say -/

/-- A value in a condition, as far as it is known. -/
structure Sp where
  num : Option Term := none
  len : Option Term := none
  fs : List (String × Atom) := []
  ty : Ty := .unk
  a : Option Atom := none
  at' : Option (Nat × Atom) := none
  olds : List (String × Atom) := []
  oldAt : List (Nat × Atom) := []
  /-- it is spoken of as it was when the function was called -/
  old : Bool := false
  deriving Inhabited

def Var.sp (v : Var) : Sp :=
  if v.loose then { ty := v.ty } else
  { num := if v.ty.num.isSome then some v.a.num else none, len := if v.ty.fixed then some v.a.len else none, fs := v.fs, ty := v.ty, a := some v.a,
    at' := v.at', olds := v.olds, oldAt := v.oldAt }

def Atom.sp (a : Atom) (ty : Ty) : Sp := Var.sp { a, ty }

def Term.scale (a b : Term) : Option Term :=
  match a, b with
  | .lit k, b => some (.mul k b)
  | a, .lit k => some (.mul k a)
  | _, _ => none

mutual
partial def Tab.sval (t : Tab) (env : List (String × Sp)) (s : S) : Sp :=
  match s with
  | .a w _ => match env.lookup w with
    | some v => v
    | none => match w.toInt? with
      | some n => { num := some (.lit n) }
      | none => if w = "true" then { num := some (.lit 1), ty := .bool } else if w = "false" then { num := some (.lit 0), ty := .bool } else {}
  | .l [.a "len" _, x] _ => { num := (t.sval env x).len, ty := .int u64 }
  | .l [.a "deref" _, x] _ =>
    let v := t.sval env x
    match v.ty with
    | .ref u => match u.num, v.at' with
      | some n, some (k, a) => { num := some (.mem n k a (.lit 0)), ty := u }
      | _, _ => if v.old then { v with ty := u } else {}
    | _ => {}
  | .l [.a "old" _, x] _ => t.sval (env.map fun (n, v) => (n, { v with old := true })) x
  | .l [.a op _, x, y] _ =>
    let two (f : Term → Term → Option Term) : Sp := match (t.sval env x).num, (t.sval env y).num with
      | some a, some b => { num := f a b }
      | _, _ => {}
    match op with
    | "+" => two (some <| .add · ·)
    | "-" => two (some <| .sub · ·)
    | "*" => two Term.scale
    | "the" => t.sval env y
    | "get" =>
      let v := t.sval env x
      match v.old, v.a, v.ty.elem, (t.sval env y).num with
      | false, some a, some u, some i => match u.num with
        | some n => { num := some (.mem n 0 a i), ty := u }
        | none => {}
      | true, _, some u, some (.lit i) => match v.oldAt.lookup i.toNat with
        | some a => { num := some a.num, ty := u }
        | none => {}
      | _, _, _, _ => {}
    | "." => let v := t.sval env x
      match v.fs.lookup y.word with
      | some a => { Atom.sp a (((t.fields v.ty).lookup y.word).getD .unk) with old := v.old }
      | none =>
        let ty := Ty.ref (((t.fields v.ty).lookup y.word).getD .unk)
        if v.old then match v.olds.lookup y.word with
          | some a => { num := some a.num, ty, old := true }
          | none => {}
        else match t.cell v.ty y.word, v.a with
          | some (k, _), some a => { ty, at' := some (k, a) }
          | _, _ => {}
    | _ => {}
  | _ => {}

/-- The condition s says, or nothing if a part of it has no words in the core. -/
partial def Tab.scond (t : Tab) (env : List (String × Sp)) (s : S) : Option Cond :=
  let truth := fun (s : S) => (t.sval env s).num.map fun a => Cond.le (.lit 1) a
  let isBool := fun (s : S) => (t.sval env s).ty == .bool || ["and", "or", "not", "<", "<=", ">", ">=", "=", "!="].contains s.head
  match s with
  | .a "true" _ => some .tt
  | .a "false" _ => some .ff
  | .l [.a "old" _, x] _ => t.scond (env.map fun (n, v) => (n, { v with old := true })) x
  | .a .. => if (t.sval env s).ty == .bool then truth s else none
  | .l (.a "and" _ :: xs) _ => (xs.mapM (t.scond env)).map fun cs => cs.foldr .and .tt
  | .l (.a "or" _ :: xs) _ => (xs.mapM (t.scond env)).map fun cs => cs.foldr .or .ff
  | .l [.a "not" _, x] _ => (t.scond env x).map .not
  | .l [.a "if" _, c, a, b] _ => do
    let c ← t.scond env c; let a ← t.scond env a; let b ← t.scond env b
    return .and (.or (.not c) a) (.or c b)
  | .l [.a op _, x, y] _ =>
    if (op = "=" || op = "!=") && (isBool x || isBool y) then do
      let a ← t.scond env x; let b ← t.scond env y
      let c := Cond.and (.or (.not a) b) (.or a (.not b))
      return if op = "=" then c else .not c
    else match (t.sval env x).num, (t.sval env y).num with
      | some a, some b => match op with
        | "<=" => some (.le a b)
        | ">=" => some (.le b a)
        | "<" => some (.le (.add a (.lit 1)) b)
        | ">" => some (.le (.add b (.lit 1)) a)
        | "=" => some (.eq a b)
        | "!=" => some (.or (.le (.add a (.lit 1)) b) (.le (.add b (.lit 1)) a))
        | _ => t.sapp env s
      | _, _ => t.sapp env s
  | .l (.a "deref" _ :: _) _ | .l (.a "get" _ :: _) _ => if (t.sval env s).ty == .bool then truth s else none
  | _ => t.sapp env s

/-- A defspec applied: its body. -/
partial def Tab.sapp (t : Tab) (env : List (String × Sp)) (s : S) : Option Cond := do
  let (d, env) ← t.open env s
  t.scond env d

partial def Tab.open (t : Tab) (env : List (String × Sp)) (s : S) : Option (S × List (String × Sp)) := do
  let d ← t.specs.get? s.head
  let body ← d.field ":body"
  if body.words.contains s.head then none else
  let ps := ((d.field ":in").map S.kids).getD []
  some (body, ps.zip (s.kids.drop 1) |>.map fun (p, x) => ((p.kids.headD default).word, t.sval env x))
end

/-- The parts of a condition that must all hold, each with its words in the core, if it has them. -/
partial def Tab.parts (t : Tab) (env : List (String × Sp)) (s : S) : List (Option Cond) :=
  if s.head = "and" then (s.kids.drop 1).flatMap (t.parts env)
  else match t.open env s with
    | some (b, env) => t.parts env b
    | none => [t.scond env s]

def Vars.sp (env : Vars) : List (String × Sp) := env.map fun (n, v) => (n, v.sp)

/-! ### Bodies -/

structure St where
  /-- the next free place, and what was put at the last ones -/
  n : Nat := 0
  binds : Array (Exp × Cond) := #[]
  site : Nat := 0
  copy : Nat := 0
  /-- is this copy of the function in the program? -/
  there : Bool := true
  /-- conditions about memory said somewhere around: guesses for what holds after a part that writes -/
  mems : List Cond := []
  /-- the results of operations in scope: one written twice is the same number -/
  seen : List (Op × IntTy × Atom × Atom × Atom) := []
  /-- numbers written out that are not below the value at a place -/
  tops : List (Nat × Int) := []
  /-- lengths taken, and where they are -/
  lens : List (Atom × Atom) := []
  /-- structs written as a whole -/
  whole : List String := []
  /-- does it call something the core does not show, a function that is not read? Then nothing is said of its end -/
  hides : Bool := false

abbrev M := ReaderT Tab (StateT St (Except String))

def push (x : Exp) (says : Cond := .tt) : M Atom := modifyGet fun s => (.var s.n, { s with n := s.n + 1, binds := s.binds.push (x, says) })

/-- What m puts at new places is in the expression alone. -/
def scope (m : M (Exp × Ty)) : M (Exp × Ty) := do
  let s ← get
  set { s with binds := #[] }
  let (e, t) ← m
  let r ← get
  -- what the functions called in it say of memory is a guess for what holds after it
  let more := (r.mems.filter fun c => c.fits s.n && !s.mems.contains c)
  set { r with n := s.n, binds := s.binds, mems := s.mems ++ more, lens := s.lens, seen := s.seen, tops := s.tops }
  return (r.binds.foldr (fun (x, c) e => .bind x c e) e, t)

/-- Something of which nothing is known but the type of its value and what kinds of memory it may write. -/
def other (ty : Ty) (args : List Atom := []) (w : Touch := .none) : M Exp := modifyGet fun s => (.other s.site w ty.num args, { s with site := s.site + 1 })

def check (k : Char) (p : Nat) : M Chk := do
  -- a check that the list does not name counts as left out
  return if (← read).claims.getD (k, p, (← get).copy) (← get).there then .left p else .kept

/-- An array in a field that may grow: nothing is known of its length, so its checks must be there. -/
def kept (p : Nat) (k : Char) : M Unit := do
  if let .left _ := ← check k p then throw s!"the length of the array at {p}"

def all (cs : List Cond) : Cond := cs.foldr .and .tt

/-- Guesses of what holds of the number r, made of others: above and below each. -/
def around (r : Term) (ts : List Term) : List Cond := ts.flatMap fun t => [.le r t, .le t r]

/-- The numbers that s names: variables, lengths of arrays, numbers written out. -/
def mentioned (t : Tab) (env : Vars) (s : S) : List Term :=
  let ws := (s.words).eraseDups
  let vs := ws.filterMap fun w => match env.lookup w with
    | some v => if v.loose then none else match v.ty with
      | .int _ => some v.a.num
      | t => if t.fixed then some v.a.len else none
    | none => none
  let ns := ws.filterMap fun w => w.toInt?.map Term.lit
  let bs := ws.flatMap fun w => match t.kinds.get? w with
    | some k => t.bounds.filterMap fun (j, b) => if j = k then some (Term.lit b) else none
    | none => []
  vs.take 10 ++ (ns.take 6 ++ bs.take 6).eraseDups

def overMemory (cs : List Cond) : List Cond := cs.filter fun c => !c.clean .every

/-- With b in place of a. -/
def swap (a b : Term) (t : Term) : Term :=
  if t == a then b else match t with
  | .add x y => .add (swap a b x) (swap a b y)
  | .sub x y => .sub (swap a b x) (swap a b y)
  | .mul k x => .mul k (swap a b x)
  | t => t

def swapIn (a b : Term) : Cond → Cond
  | .le x y => .le (swap a b x) (swap a b y)
  | .and x y => .and (swapIn a b x) (swapIn a b y)
  | .or x y => .or (swapIn a b x) (swapIn a b y)
  | .not x => .not (swapIn a b x)
  | c => c

/-- What is said around of the number at the place m of the memory, said of the value at place p. -/
def same (m : Term) (p : Nat) : M Cond := do
  return all ((← get).mems.filterMap fun c => let d := swapIn m (.val p) c; if d == c then none else some d)

/-- What may hold of the memory after x, if x is made of parts and writes. -/
def after (x : Exp) (p : Nat) : M Cond := do
  match x with
  | .ite .. | .loop .. | .bind .. =>
    let w := writes [] x
    let cs := (← get).mems.filter fun c => c.fits p && !c.clean w
    -- not large, whatever it is
    let ms := (cs.filterMap fun c => match c with | .le (.mem t k a i) (.lit n) => if n < 2 ^ 32 then some (Term.mem t k a i) else none | _ => none).eraseDups
    return all (cs ++ ms.map fun m => .le m (.lit (2 ^ 32)))
  | .set (some t) k _ a i v => return .eq (.mem t k a i.num) v.num
  | .store t k a v => return .eq (.mem t k a (.lit 0)) v.num
  | _ => return .tt

/-- Guesses about the value at place p of type ty, that s gives as x. -/
def about (env : Vars) (s : S) (x : Exp) (ty : Ty) (p : Nat) : M Cond := do
  let r := Term.val p
  match x with
  | .arith op t _ a b => match op with
    | .div => return all ([within t r, .le r a.num] ++ match b with
      | .lit d => [.le (.mul d r) a.num, .le a.num (.add (.mul d r) (.lit (d - 1)))]
      | _ => [])
    | .mod => return all [within t r, .le r a.num, .le (.add r (.lit 1)) b.num]
    | .band => return all [within t r, .le r a.num, .le r b.num]
    | .bor | .bxor => return all [within t r, .le r (.add a.num b.num)]
    | .shl => return all [match b with | .lit k => .eq r (.mul (2 ^ t.count k) a.num) | _ => .tt, .le a.num r]
    | .shr => return all [within t r, .le r a.num]
    | .wadd => return .eq r (.add a.num b.num)
    | .wsub => return .eq r (.sub a.num b.num)
    | _ => return .tt
  | .wrap _ a => return .eq r a.num
  | .load _ k _ => return all ((← read).bounds.filterMap fun (j, b) => if j = k then some (Cond.le r (.lit b)) else none)
  | .ite .. | .loop .. | .bind .. => match ty with
    | .int t => return all (within t r :: .le r (.lit 65535) :: .le r (.lit (2 ^ 32)) :: around r (mentioned (← read) env s))
    | .bool =>
      let ps := ((← read).parts env.sp s).filterMap id
      let ns := ((← read).scond env.sp s).toList
      return all (within truth r :: ps.map (fun c => .or (.le r (.lit 0)) c) ++ ns.map (fun c => .or (.le (.lit 1) r) (.not c)))
    | t => if t.fixed then return all ((s.words.eraseDups.filterMap fun w => match env.lookup w with
        | some v => if v.ty.fixed && !v.loose then some (Cond.eq (.len p) v.a.len) else none
        | none => none).take 6) else return .tt
  | _ => return .tt

/-- A number written out that is not below a. -/
def top (a : Atom) (t : IntTy) : M Int := do
  match a with
  | .lit n => return n
  | .var i => return ((← get).tops.lookup i).getD t.hi

def guesses (env : Vars) (s : S) (x : Exp) (ty : Ty) (p : Nat) : M Cond := do
  let mut more := Cond.tt
  let known : Option Int ← match x with
    | .arith .mod _ _ _ (.lit k) => pure (if 0 < k then some (k - 1) else none)
    | .arith .add t _ a b => return ← sum t a b
    | .arith .band _ _ _ (.lit k) => pure (if 0 ≤ k then some k else none)
    | .cast _ _ a => match a with
      | .var i => pure ((← get).tops.lookup i)
      | _ => pure none
    | .get (some t) _ _ _ _ => pure (some t.hi)
    | _ => pure none
  if let some k := known then
    modify fun s => { s with tops := (p, k) :: s.tops }
    more := .le (.val p) (.lit k)
  let kept ← match x with
    | .load t k a => same (.mem t k a (.lit 0)) p
    | .get (some t) k _ a i => same (.mem t k a i.num) p
    | _ => pure .tt
  return .and (.and more kept) (.and (← after x p) (← about env s x ty p))
where
  sum (t : IntTy) (a b : Atom) : M Cond := do
    let k := (← top a t) + (← top b t)
    if k < t.hi then
      modify fun s => { s with tops := (p, k) :: s.tops }
      return .le (.val p) (.lit k)
    return ← about env s x ty p

/-- Can it run where the program would not run it, with no harm: it stops at nothing and writes nothing? -/
partial def calm : S → Bool
  | .a .. => true
  | .l (.a op _ :: xs) _ => (["and", "or", "not", "<", "<=", ">", ">=", "=", "!=", "len", "+%", "-%", "*%", "bit-and", "bit-or", "bit-xor",
      "shl", "shr", "deref"].contains op && xs.all calm)
      || (match op, xs with | "the", [_, x] | "cast%", [_, x] | ".", [x, _] => calm x | _, _ => false)
  | _ => false

/-- Does `cond` run of s what the program runs, and what it would not run only where that does no harm? -/
partial def safe : S → Bool
  | .l (.a "and" _ :: x :: r) _ | .l (.a "or" _ :: x :: r) _ => safe x && r.all calm
  | .l [.a "not" _, x] _ => safe x
  | _ => true

def opOf : String → Option (Op × Char)
  | "+" => some (.add, '+') | "-" => some (.sub, '-') | "*" => some (.mul, '*') | "/" => some (.div, '/') | "mod" => some (.mod, '%')
  | "+%" => some (.wadd, ' ') | "-%" => some (.wsub, ' ') | "*%" => some (.wmul, ' ')
  | "bit-and" => some (.band, ' ') | "bit-or" => some (.bor, ' ') | "bit-xor" => some (.bxor, ' ') | "shl" => some (.shl, ' ') | "shr" => some (.shr, ' ')
  | _ => none

def compares : List String := ["<", "<=", ">", ">=", "=", "!="]

/-- What a call of a value of the type gives. -/
def Tab.result (t : Tab) (ty : Ty) : Ty :=
  match ty with
  | .fn _ u => u
  | .name n _ | .ref (.name n _) => match (t.types.get? n).bind (·.field ":body") with
    | some b => match typ b with | .fn _ u => u | _ => .unk
    | none => .unk
  | .ref (.fn _ u) => u
  | _ => .unk

/-- What it takes. -/
def Tab.asked (t : Tab) (ty : Ty) : List Ty :=
  match ty with
  | .fn ps _ | .ref (.fn ps _) => ps
  | .name n _ | .ref (.name n _) => match (t.types.get? n).bind (·.field ":body") with
    | some b => match typ b with | .fn ps _ => ps | _ => []
    | none => []
  | _ => []

/-- Is it a number with a point? -/
def isFloat (w : String) : Bool :=
  let c := (if w.startsWith "-" then w.drop 1 else w.drop 0).toString
  !isLit w && c.front.isDigit

/-- What a call of f gives for arguments of such types. -/
def Fn.gives (f : Fn) (us : List Ty) : Ty :=
  if f.gens.isEmpty then f.out else
  putTys f.gens ((f.params.zip us).flatMap fun ((_, p), u) => bindTys f.gens p u) f.out

/-- What a call of a value of type ty gives, for arguments of such types. -/
def Tab.givesAt (t : Tab) (ty : Ty) (us : List Ty) : Ty :=
  match ty with
  | .poly f => ((t.fns.get? f).map (·.gives us)).getD .unk
  | _ => t.result ty

/-- The type of the value made of parts of the types us. -/
def Tab.made (t : Tab) (n : String) (v : Option String) (us : List Ty) : Ty :=
  match t.types.get? n with
  | some d =>
    let gs := d.gens
    if gs.isEmpty then .name n [] else
    let raw := match v, d.field ":body" with
      | some v, some (.l (_ :: vs) _) => match vs.find? (fun (x : S) => x.head = v) with | some x => (S.kids x |>.drop 1).map typ | none => []
      | none, some (.l (_ :: fs) _) => fs.map fun f => typ ((S.kids f).getD 1 default)
      | _, _ => []
    let b := (raw.zip us).flatMap fun (p, u) => bindTys gs p u
    .name n (gs.map fun g => (b.lookup g).getD .unk)
  | none => .unk

/-- May a value of type a be one of type b? What is not known may be anything. -/
partial def Ty.like (t : Tab) : Ty → Ty → Bool
  | .unk, _ | _, .unk | .never, _ | _, .never | .poly _, _ | _, .poly _ => true
  | .name n _, .name m _ => n = m || !t.types.contains n || !t.types.contains m
  | .name n _, b => !t.types.contains n || (match b with | .fn .. => true | _ => false)
  | a, .name m _ => !t.types.contains m || (match a with | .fn .. => true | _ => false)
  | .ref a, .ref b | .arr a, .arr b | .own a, .own b => a.like t b
  | .str, .arr _ | .arr _, .str => true
  | .fn .., .fn .. => true
  | a, b => a == b

/-- The type of s, if it can be seen without a hint from around. -/
partial def Tab.tyOf (t : Tab) (env : Vars) (s : S) : Ty :=
  match s with
  | .a w _ => match env.lookup w with
    | some v => v.ty
    | none => if w = "true" || w = "false" then .bool else if w.startsWith "\"" then .ref .str else if isFloat w then .float else match t.fns.get? w with
      | some f => if f.gens.isEmpty then .fn (f.params.map (·.2)) f.out else .poly w
      | none => .unk
  | .l [] _ => .unit
  | .l (.l (.a "rgn" _ :: f :: _) _ :: xs) p => t.tyOf env (.l (f :: xs) p)
  -- a program may have a function of its own with the name at
  | .l (h :: xs) _ => match if h.word = "at" && t.fns.contains "at" then "" else h.word, xs with
    | "box", [x] => .own (t.tyOf env x)
    | "new", [_, x] => .ref (t.tyOf env x)
    | "unbox", [x] => match t.tyOf env x with | .own u => u | _ => .unk
    | "map-file", _ => .ref (.arr (.int ⟨7, false⟩))
    | "load-fn", u :: _ => typ u
    | "slot!", _ => .unit
    | "fn-addr", _ | "mul-hi", _ | "bit-len", _ | "div-wide", _ => .int u64
    | "dot", a :: _ => if (t.tyOf env a).elem == some (.int ⟨7, true⟩) && xs.length < 9 then .int ⟨31, true⟩ else .float
    | "the", [u, _] | "cast", [u, _] | "cast%", [u, _] => typ u
    | "len", _ => .int u64
    | "at", [a, _] => match t.tyOf env a with | .ref (.own (.arr u)) => .ref u | v => (v.elem.map Ty.ref).getD .unk
    | "get", a :: _ => match t.tyOf env a with | .ref (.own (.arr u)) | .own (.arr u) => u | v => v.elem.getD .unk
    | ".", [a, f] => match (t.fields (t.tyOf env a)).lookup f.word with
      | some u => if u.fixed then (match u with | .arr _ => .ref u | _ => u) else match u with | .ref _ => u | _ => .ref u
      | none => .unk
    | "deref", [a] => match t.tyOf env a with | .ref u => u | _ => .unk
    | "if", [_, a, b] => match t.tyOf env a with | .unk | .never => t.tyOf env b | u => u
    | "do", _ => t.tyOf env (xs.getLastD default)
    | "raise", _ | "recur", _ | "hole", _ => .never
    | "oom", [] => typ (.a "oom" 0)
    | "borrow", [p, .a b _, e] | "borrow!", [p, .a b _, e] =>
      t.tyOf ((b, { a := .lit 0, ty := match t.tyOf env p with | .ref u => .ref u | .own u => .ref u | u => .ref u }) :: env) e
    | "slice", [a, _, _, .a r _, e] => t.tyOf ((r, { a := .lit 0, ty := t.tyOf env a }) :: env) e
    | "slice-as", [u, _, _, _, .a r _, e] => t.tyOf ((r, { a := .lit 0, ty := .ref (.arr (typ u)) }) :: env) e
    | "slice2", [a, _, _, .a l _, _, _, .a r _, e] | "split", [a, _, .a l _, .a r _, e] =>
      let u := t.tyOf env a
      t.tyOf ((l, { a := .lit 0, ty := u }) :: (r, { a := .lit 0, ty := u }) :: env) e
    | "device", [_, .l [.a u _, ty, _] _, e] => t.tyOf ((u, { a := .lit 0, ty := .ref (typ ty) }) :: env) e
    | "mmio-load", [a] => match t.tyOf env a with | .ref u => u | _ => .unk
    | "region", _ => t.tyOf env (xs.getLastD default)
    | "try", e :: _ => t.tyOf env e
    | "guard", [_, _, e] => t.tyOf env e
    | "new-arr", [_, _, x] => .ref (.arr (t.tyOf env x))
    | "arr-of", u :: _ => .ref (.arr (typ u))
    | "match", _ :: arms => (arms.map fun x => t.tyOf env (x.kids.getLastD default)).find? (fun u => u != .unk && u != .never) |>.getD .unk
    | "let", [.l bs _, b] => t.tyOf (bs.foldl (fun env x => match x with
        | .l [.a n _, e] _ => (n, { a := .lit 0, ty := t.tyOf env e }) :: env
        | _ => env) env) b
    | "loop", .l bs _ :: r => t.tyOf (bs.foldl (fun env x => match x with
        | .l [.a n _, e] _ => (n, { a := .lit 0, ty := t.tyOf env e }) :: env
        | _ => env) env) (r.getLastD default)
    | _, _ =>
      let w := h.word
      if (compares ++ ["and", "or", "not"]).contains w then .bool
      else if (opOf w).isSome then match xs.map (t.tyOf env) with
        | [.unk, u] => u
        | u :: _ => u
        | _ => .unk
      else if let some v := env.lookup w then t.givesAt v.ty (xs.map (t.tyOf env))
      else match t.fns.get? w with
        | some f => f.gives (if f.gens.isEmpty then [] else xs.map (t.tyOf env))
        | none => if t.types.contains w then t.made w none (xs.map (t.tyOf env)) else match w.splitOn "." with
          | [n, v] => if t.types.contains n then t.made n (some v) (xs.map (t.tyOf env)) else .unk
          | _ => .unk

def lit (w : String) : Option Atom := if w = "true" then some (.lit 1) else if w = "false" then some (.lit 0) else w.toInt?.map .lit

/-- What the parts of a value are: of a struct, or of the variant v of an enum. -/
def Tab.insides (t : Tab) (n : String) (v : Option String) (as : List Ty) : List Ty :=
  match t.types.get? n with
  | some d => match v, d.field ":body" with
    | some v, some (.l (_ :: vs) _) => match vs.find? (fun x => x.head = v) with
      | some x => (x.kids.drop 1).map fun u => putTys d.gens (argTys d.gens as) (typ u)
      | none => []
    | none, _ => (t.fields (.name n as)).map (·.2)
    | _, _ => []
  | none => []

/-- The names a pattern gives, with the types the parts have. -/
partial def Tab.names (t : Tab) (p : S) (ty : Ty) : List (String × Ty) :=
  match p with
  | .a w _ => if w = "_" || w.contains '.' || isLit w || w = "true" || w = "false" || t.types.contains w then [] else [(w, ty)]
  | .l (h :: ps) _ =>
    let as := match ty with | .name _ as | .ref (.name _ as) => as | _ => []
    let tys := match h.word.splitOn "." with
      | [n, v] => t.insides n (some v) as
      | _ => t.insides h.word none as
    (ps.zipIdx.map fun (q, i) => t.names q (tys.getD i .unk)).flatten
  | _ => []

/-- Is the variable n lent to be written, or written, in s? (References to arrays and structs stay what they are.) -/
partial def lent (n : String) (s : S) (ty : Ty) : Bool := match ty with
  | .ref _ => false
  | _ => match s with
    | .l (.a "borrow!" _ :: .a m _ :: r) _ => m = n || r.any (lent n · ty)
    | .l (.a "set!" _ :: .a m _ :: r) _ => m = n || r.any (lent n · ty)
    | .l xs _ => xs.any (lent n · ty)
    | _ => false

mutual
/-- The value of s as a variable. -/
partial def value (env : Vars) (s : S) (want : Ty) : M Var := do
  match s with
  | .a w _ =>
    match env.lookup w with
    | some v => if v.loose then return { a := ← push (← other v.ty), ty := v.ty } else return v
    | none => match lit w with
      | some a => return { a, ty := if w = "true" || w = "false" then .bool else want }
      | none => pure ()
  | .l [.a "the" _, u, x] _ => return { ← value env x (typ u) with ty := typ u }
  | .l [.a "new" _, _, .l (h :: xs) _] _ =>
    -- a struct: its parts are known
    let t ← read
    let ty := match want with
      | .ref (.name n as) => if n = h.word then Ty.name n as else t.made h.word none (xs.map (t.tyOf env))
      | _ => t.made h.word none (xs.map (t.tyOf env))
    let fs := t.fields ty
    if t.types.contains h.word && !fs.isEmpty && fs.length = xs.length then
      let vs ← (xs.zip fs).mapM fun (x, _, u) => value env x u
      let a ← push (← other .unk (vs.map (·.a)) (t.takes ty))
      let mut st : List (String × Atom) := []
      for (v, f, u) in vs.zip fs do
        match u.num with
        | some n => if v.ty.num == some n then let _ ← push (.store n (t.kinds.getD f 0) a v.a)
        | none => if (t.stays (Ty.ref ty)).contains f && v.ty.fixed then st := (f, v.a) :: st
      return { a, ty := Ty.ref ty, fs := st }
  | .l [.a "." _, x, f] _ =>
    let v ← value env x .unk
    let t ← read
    let ty := t.tyOf [("x", v)] (.l [.a "." 0, .a "x" 0, f] 0)
    match v.fs.lookup f.word with
    | some a => return { a, ty }
    | none => return { a := ← push (← other ty [v.a]), ty, at' := (t.cell v.ty f.word).map fun (k, _) => (k, v.a) }
  | _ => pure ()
  let (x, ty) ← ex env s want
  let p := (← get).n
  let g ← guesses env s x ty p
  let a ← push x g
  if let .len x := x then
    if let some b := (← get).lens.lookup x then return { a := b, ty }
    modify fun s => { s with lens := (x, a) :: s.lens }
  if let .arith op t _ x y := x then
    if let some (_, _, _, _, b) := (← get).seen.find? (fun (o, u, v, w, _) => o == op && u == t && v == x && w == y) then return { a := b, ty }
    modify fun s => { s with seen := (op, t, x, y, a) :: s.seen }
  return { a, ty }

/-- A number for an operation. -/
partial def number (env : Vars) (s : S) (t : IntTy) : M Atom := do
  let v ← value env s (.int t)
  if v.ty == .int t || v.ty == .unk then return v.a else throw s!"the type of an operand at {s.pos}"

/-- The type two operands have in common. -/
partial def common (env : Vars) (x y : S) : M Ty := do
  let t ← read
  return match t.tyOf env x with | .unk | .never => t.tyOf env y | u => u

/-- The condition s, where all of it can be run beforehand (`calm`, or it is one comparison). -/
partial def cond (env : Vars) (s : S) : M Cond := do
  match s with
  | .a "true" _ => return .tt
  | .a "false" _ => return .ff
  | .l (.a "and" _ :: xs) _ => return all (← xs.mapM (cond env))
  | .l (.a "or" _ :: xs) _ => return (← xs.mapM (cond env)).foldr .or .ff
  | .l [.a "not" _, x] _ => return .not (← cond env x)
  | .l [.a op _, x, y] _ =>
    if compares.contains op && !env.any (·.1 = op) then
      match ← common env x y with
      | .int t =>
        let a := (← number env x t).num; let b := (← number env y t).num
        return match op with
        | "<" => .le (.add a (.lit 1)) b
        | "<=" => .le a b
        | ">" => .le (.add b (.lit 1)) a
        | ">=" => .le b a
        | "=" => .eq a b
        | _ => .or (.le (.add a (.lit 1)) b) (.le (.add b (.lit 1)) a)
      | .bool =>
        let a := (← value env x .bool).a.num; let b := (← value env y .bool).a.num
        return if op = "=" then .eq a b else .not (.eq a b)
      | .float =>
        let a := (← value env x .float).a; let b := (← value env y .float).a
        return .le (.lit 1) (← push (← other .bool [a, b])).num
      | .unit => let _ ← value env x .unit; let _ ← value env y .unit; return if op = "=" then .tt else .ff
      | _ =>
        throw s!"the type of a comparison at {s.pos}"
    else pure ()
  | _ => pure ()
  let v ← value env s .bool
  if v.ty == .bool || v.ty == .unk then return .le (.lit 1) v.a.num else throw s!"a condition at {s.pos}"

/-- If s then x else y; what only sometimes runs stays so. nx, ny: how large x and y are. -/
partial def cut (env : Vars) (s : S) (x y : M (Exp × Ty)) (nx ny : Nat) : M (Exp × Ty) := do
  match s with
  | .l (.a "and" p :: a :: b :: r) q =>
    if !safe s then
      if ny ≤ 60 then return ← cut env a (cut env (.l (.a "and" p :: b :: r) q) x y nx ny) y (s.size + nx) ny
      else return ← whole
  | .l [.a "and" _, a] _ => return ← cut env a x y nx ny
  | .l (.a "or" p :: a :: b :: r) q =>
    if !safe s then
      if nx ≤ 60 then return ← cut env a x (cut env (.l (.a "or" p :: b :: r) q) x y nx ny) nx (s.size + ny)
      else return ← whole
  | .l [.a "or" _, a] _ => return ← cut env a x y nx ny
  | .l [.a "not" _, a] _ => return ← cut env a y x ny nx
  | _ => pure ()
  let c ← cond env s
  let (a, t) ← scope x
  let (b, u) ← scope y
  return (.ite c a b, if t == .never || t == .unk then u else t)
where
  whole : M (Exp × Ty) := do
    let v ← value env s .bool
    let (a, t) ← scope x
    let (b, u) ← scope y
    return (.ite (.le (.lit 1) v.a.num) a b, if t == .never || t == .unk then u else t)

partial def body (env : Vars) (ss : List S) (want : Ty) : M (Exp × Ty) := do
  match ss with
  | [] => return (.unit, .unit)
  | [s] => ex env s want
  | s :: r =>
    let (x, t) ← ex env s .unit
    let _ ← push x (← after x (← get).n)
    if t == .never then return (.halt, .never)
    body env r want

/-- Something of which nothing is known but its type: its parts are run, in order. -/
partial def unknown (env : Vars) (xs : List S) (ty : Ty) (w : Touch := .none) : M (Exp × Ty) := do
  let as ← xs.mapM fun x => return (← value env x .unk).a
  return (← other ty as w, ty)

/-- A struct, or the variant v of an enum, made of xs. -/
partial def make (env : Vars) (xs : List S) (n : String) (v : Option String) (want : Ty) : M (Exp × Ty) := do
  let t ← read
  let ty := match want with
    | .name m (a :: as) => if m = n && !(a :: as).contains .unk then want else t.made n v (xs.map (t.tyOf env))
    | _ => t.made n v (xs.map (t.tyOf env))
  let us := t.insides n v (match ty with | .name _ as => as | _ => [])
  let vs ← xs.zipIdx.mapM fun (x, i) => value env x (us.getD i .unk)
  return (← other ty (vs.map (·.a)), ty)

/-- An array of n elements that hold anything. -/
partial def array (n : Atom) : M Atom := do
  let a ← push (.new 0 n (.lit 0))
  let _ ← push (← other .unit [a] (.one 0))
  return a

partial def call (env : Vars) (s : S) (f : Fn) (xs : List S) (want : Ty) : M (Exp × Ty) := do
  if xs.length != f.params.length then throw s!"a call at {s.pos}"
  let (x, ty) ← callWith s 'p' f (← (xs.zip f.params).mapM fun (x, _, u) => value env x (if f.gens.isEmpty then u else putTys f.gens [] u))
  -- the arguments do not tell the type of what a generic function gives: the place does
  if ty == .unk && !f.gens.isEmpty then
    match want.num with
    | some n => return (.cast n .kept (← push x), want)
    | none => return (x, want)
  return (x, ty)

/-- A call through a value: it is one of the functions of the program that are used as values and take and give such types. -/
partial def through (s : S) (vs : List Var) (ty : Ty) : M (Exp × Ty) := do
  let t ← read
  let like := fun (f : Fn) => f.params.length = vs.length && f.out.like t ty &&
    (vs.zip f.params).all fun (v, _, u) => v.ty.like t u
  let fs := t.values.map fun ns => (ns.filterMap t.fns.get?).filter like
  if fs.isNone || (fs.getD []).any (!·.ok) then modify fun s => { s with hides := true }
  match fs with
  | none | some [] => return (← other ty (vs.map (·.a)) .every, ty)
  | some fs =>
    if fs.any (!·.ok) then return (← other ty (vs.map (·.a)) .every, ty)
    let rec one : List Fn → M (Exp × Ty)
      | [] => return (.halt, ty)
      | [f] => callWith s 'v' f vs
      | f :: r => do
        let c ← push (← other .bool)
        let (x, _) ← scope (callWith s 'v' f vs)
        let (y, _) ← scope (one r)
        return (.ite (.le (.lit 1) c.num) x y, ty)
    one fs

/-- `k`: the kind of the claim, `p` or, through a value, `v`. -/
partial def callWith (s : S) (k : Char) (f : Fn) (vs : List Var) : M (Exp × Ty) := do
  let t ← read
  let ty := f.gives (vs.map (·.ty))
  if !f.ok then
    if f.d.head != "extern" then modify fun s => { s with hides := true }
    let x ← other ty (vs.map (·.a)) f.may
    if ty == .never then let _ ← push x; return (.halt, .never)
    return (x, ty)
  -- a number whose type is not the one of the parameter was not read right
  let written := fun (v : Var) => v.ty == .unk && match v.a with | .lit _ => true | _ => false
  for (v, _, u) in vs.zip f.params do
    if u.num.isSome && !written v && v.ty != .unk && v.ty.num != u.num then throw s!"the type of an argument ({repr v.ty}) at {s.pos}"
  let more ← f.more.mapM fun (i, g) => do
    let v := vs.getD i default
    match v.fs.lookup g with
    | some a => pure a
    | none => push (← other .unk [v.a])
  let olds ← f.olds.mapM fun (i, g) => do
    match t.cell ((f.params.map (·.2)).getD i .unk) g with
    | some (k, n) =>
      let a := (vs.getD i default).a
      push (.load n k a) (← same (.mem n k a (.lit 0)) (← get).n)
    | none => throw s!"old at {s.pos}"
  let ats ← f.oldAt.mapM fun (i, j) => do
    match f.elemNum i with
    -- a value like any, if there is no such element
    | some n =>
      let a := (vs.getD i default).a
      let l ← push (.len a)
      push (.ite (.le (.add (.lit j) (.lit 1)) l.num) (.get (some n) 0 .kept a (.lit j)) (.atom (.lit 0)))
        (.and (← same (.mem n 0 a (.lit j)) (← get).n) (.or (.le l.num (.lit j)) (.eq (.val ((← get).n)) (.mem n 0 a (.lit j)))))
    | none => throw s!"old at {s.pos}"
  let args := vs.map (·.a) ++ more ++ olds ++ ats
  if let some q := f.d.field ":post" then
    let here := (f.params.zip vs).map fun ((n, _), v) => (n, Var.sp v)
    let said := (overMemory ((t.parts here q).filterMap id)).eraseDups
    modify fun s => { s with mems := s.mems ++ said.filter fun c => !s.mems.contains c }
  let c := (← get).copy
  let there := (← get).there
  let gone := Chk.left (if k = 'v' then s.pos + 2 ^ 40 else s.pos)
  let (chk, i) := match t.claims.get? (k, s.pos, c) with
    | some true => (gone, 2 * f.idx)
    | some false => (Chk.kept, 2 * f.idx + 1)
    | none =>
      -- a value whose type says no `:pre` looks at that of its function itself, always: the copy that trusts nothing is taken here
      if k = 'v' && !t.typePre then (Chk.kept, if f.hasPre then 2 * f.idx + 1 else 2 * f.idx)
      else (if f.hasPre && there then gone else .kept, 2 * f.idx)
  if ty == .never then
    let _ ← push (.call chk i args)
    return (.halt, .never)
  -- what a generic function gives here is a number of the type the call has
  if let some n := ty.num then if f.out.num.isNone then return (.cast n .kept (← push (.call chk i args)), ty)
  return (.call chk i args, ty)

/-- What s does; `want`: the type asked for, for numbers written out. -/
partial def ex (env : Vars) (s : S) (want : Ty) : M (Exp × Ty) := do
  let t ← read
  match s with
  | .a w _ =>
    if (env.lookup w).isSome || (lit w).isSome then
      let v ← value env s want
      return (.atom v.a, v.ty)
    if w.startsWith "\"" then
      let a ← if w.contains '\\' then push (← other (.ref .str)) else array (.lit (w.utf8ByteSize - 2))
      return (.atom a, .ref .str)
    match w.splitOn "." with
    | [n, v] => if t.types.contains n then return ← make env [] n (some v) want
    | _ => pure ()
    if t.fns.contains w || isFloat w then
      let ty := t.tyOf env s
      return (← other ty, ty)
    throw s!"the word {w} at {s.pos}"
  | .l [] _ => return (.unit, .unit)
  | .l (.l (.a "rgn" _ :: f :: _) _ :: xs) p => ex env (.l (f :: xs) p) want
  | .l (h :: xs) _ =>
  let w := h.word
  if (w != "len" && env.any (·.1 = w)) || w = "" then
    -- a call through a value: any function
    let ty := match t.givesAt (((env.lookup w).map (·.ty)).getD .unk) (xs.map (t.tyOf env)) with | .unk => want | u => u
    if w = "" then let _ ← value env h .unk
    let ps := t.asked (((env.lookup w).map (·.ty)).getD .unk)
    return ← through s (← xs.zipIdx.mapM fun (x, i) => value env x (ps.getD i .unk)) ty
  match if w = "at" && t.fns.contains w then "" else w, xs with
  | "let", [.l bs _, b] =>
    let mut e := env
    for x in bs do
      match x with
      | .l [.a n _, v] _ =>
        let v ← value e v .unk
        e := (n, { v with loose := !v.ty.fixed && lent n s v.ty }) :: e
      | _ => throw s!"let at {s.pos}"
    ex e b want
  | "do", _ => body env xs want
  | "the", [u, x] =>
    let (e, _) ← ex env x (typ u)
    return (e, typ u)
  | "if", [c, a, b] =>
    let ty := if want == .unk then match t.tyOf env a with | .unk | .never => t.tyOf env b | u => u else want
    cut env c (ex env a ty) (ex env b ty) a.size b.size
  | "loop", .l bs _ :: r =>
    let vs ← bs.mapM fun
      | .l [.a n _, v] _ => return (n, ← value env v .unk)
      | _ => throw s!"loop at {s.pos}"
    let base := (← get).n
    let b := r.getLastD default
    let new : Vars := vs.zipIdx.map fun ((n, v), i) => (n, { a := .var (base + i), ty := v.ty, loose := !v.ty.fixed && lent n b v.ty })
    let e := new.reverse ++ env
    -- `:tinv`: what the types of its references say, written there by kic; both are only guesses, shown again by the checker
    let said := [":inv", ":tinv"].flatMap fun f => match S.field s f with
      | some c => (t.parts (Vars.sp e) c).filterMap id
      | none => []
    let dec := (S.field s ":dec").bind fun ms => ms.kids.mapM fun m => (t.sval (Vars.sp e) m).num
    let near := mentioned t env b
    let mine := new.filterMap fun (_, v) => match v.ty with | .int _ => some v.a.num | _ => none
    let gs := (vs.zip new).flatMap fun ((_, v), _, x) => match v.ty with
      | .int u => within u x.a.num :: around x.a.num ((v.a.num :: near ++ mine.filter (· != x.a.num)).eraseDups)
      | .bool => [within truth x.a.num]
      | u => if u.fixed then [Cond.eq x.a.len v.a.len] else []
    let mems := (← get).mems
    modify fun s => { s with n := base + vs.length, mems := (overMemory said ++ mems).eraseDups }
    let (x, ty) ← scope (ex e b want)
    modify fun s => { s with n := base, mems := (overMemory said ++ mems).eraseDups }
    return (.loop (vs.map (·.2.a)) (all (said ++ gs)) dec x, ty)
  | "recur", _ =>
    return (.recur (← xs.mapM fun x => return (← value env x .unk).a), .never)
  | "and", _ | "or", _ | "not", _ =>
    if safe s then return (.test (← cond env s), .bool)
    cut env s (return (.atom (.lit 1), .bool)) (return (.atom (.lit 0), .bool)) 1 1
  | "len", [a] =>
    let v ← value env a .unk
    if v.ty.fixed then return (.len v.a, .int u64) else return (← other (.int u64) [v.a], .int u64)
  | "get", [a, i] | "take%", [a, i] =>
    let v ← value env a .unk
    let i ← number env i u64
    if let .ref (.own (.arr u)) := v.ty then
      kept s.pos 'g'
      return (← other u [v.a, i], u)
    let some u := v.ty.elem | throw s!"get at {s.pos}"
    return (.get u.num 0 (← check 'g' s.pos) v.a i, u)
  | "at", [a, i] =>
    -- the place of the element: the check of the index, then a reference of which nothing is known
    let v ← value env a .unk
    let i ← number env i u64
    if let .ref (.own (.arr u)) := v.ty then
      kept s.pos 'g'
      return (← other .unk [v.a, i], .ref u)
    let some u := v.ty.elem | throw s!"at at {s.pos}"
    let _ ← push (.get u.num 0 (← check 'g' s.pos) v.a i)
    return (← other .unk [v.a, i], .ref u)
  | "set-at", [a, i, x] =>
    let v ← value env a .unk
    let i ← number env i u64
    -- an array that is owned: its length may change, so nothing is known of it, and its check stays
    if let .ref (.own (.arr u)) := v.ty then
      let x ← value env x u
      kept s.pos 's'
      if let .name n _ := u then modify fun s => { s with whole := n :: s.whole }
      return (← other .unit [v.a, i, x.a], .unit)
    let some u := v.ty.elem | throw s!"set-at at {s.pos}"
    let x ← value env x u
    match u with
    | .name n _ => modify fun s => { s with whole := n :: s.whole }
    | _ => pure ()
    return (.set u.num 0 (← check 's' s.pos) v.a i x.a, .unit)
  | "new-arr", [_, n, x] =>
    let n ← number env n u64
    let v ← value env x .unk
    return (.new 0 n v.a, .ref (.arr v.ty))
  | "arr-of", u :: xs => return (.atom (← array (.lit xs.length)), .ref (.arr (typ u)))
  | "region", _ => match xs with
    | [_, b] => ex env b want
    | _ => throw s!"region at {s.pos}"
  | "new", [_, x] =>
    match x with
    | .l (h :: xs) _ =>
      if (t.fields (.name h.word [])).length = xs.length && t.types.contains h.word && !xs.isEmpty then
        let v ← value env s want
        return (.atom v.a, v.ty)
    | _ => pure ()
    let v ← value env x .unk
    return (← other .unk [v.a] (t.takes v.ty), .ref v.ty)
  | ".", [_, _] => let v ← value env s want; return (.atom v.a, v.ty)
  | "deref", [a] =>
    let v ← value env a .unk
    let ty := match v.ty with | Ty.ref u => if u.fixed then Ty.ref u else u | _ => .unk
    if v.ty.fixed then return (.atom v.a, v.ty)
    match ty.num, v.at' with
    | some n, some (k, a) => return (.load n k a, ty)
    | _, _ => return (← other ty [v.a], ty)
  | "set!", [p, x] =>
    let v ← value env p .unk
    let u := match v.ty with | .ref u => u | _ => .unk
    match u with
    | .name n _ => modify fun s => { s with whole := n :: s.whole }
    | .unk => throw s!"set! at {s.pos}"
    | _ => pure ()
    let x ← value env x u
    match u.num, v.at' with
    | some n, some (k, a) => return (.store n k a x.a, .unit)
    | some n, none => return (← other .unit [v.a, x.a] (t.through n), .unit)
    | none, _ => match u with
      | .ref _ | .own _ | .float | .unit | .fn .. => return (← other .unit [v.a, x.a], .unit)
      | _ => return (← other .unit [v.a, x.a] .every, .unit)
  | "swap!", [p, x] =>
    let v ← value env p .unk
    let u := match v.ty with | .ref u => u | _ => .unk
    match u with
    | .name n _ => modify fun s => { s with whole := n :: s.whole }
    | .unk => throw s!"swap! at {s.pos}"
    | _ => pure ()
    let x ← value env x u
    let touch := match u.num, u with
      | some n, _ => t.through n
      | none, .ref _ | none, .own _ | none, .float | none, .unit | none, .fn .. => .none
      | _, _ => .every
    return (← other u [v.a, x.a] touch, u)
  | "borrow", [p, .a b _, e] | "borrow!", [p, .a b _, e] =>
    let v ← value env p .unk
    let ty := match v.ty with | .ref _ => v.ty | .own u => .ref u | u => .ref u
    if let .own (.name ..) := v.ty then return ← ex ((b, { v with ty }) :: env) e want
    if v.ty.fixed then ex ((b, { v with ty }) :: env) e want
    else match v.ty with
      | .ref _ => ex ((b, v) :: env) e want
      | _ => ex ((b, { a := ← push (← other .unk [v.a]), ty }) :: env) e want
  | "slice", [a, off, n, .a r _, e] =>
    let v ← value env a .unk
    let off ← number env off u64
    let n ← number env n u64
    if !v.ty.fixed then throw s!"slice at {s.pos}"
    let l ← push (.len v.a)
    part env v.a (.le (.add off.num n.num) l.num) [(r, n)] v.ty e want
  | "slice-as", [u, a, off, n, .a r _, e] =>
    let v ← value env a .unk
    let _ ← number env off u64
    let n ← number env n u64
    part env v.a .tt [(r, n)] (.ref (.arr (typ u))) e want
  | "slice2", [a, i, n, .a x _, j, m, .a y _, e] =>
    let v ← value env a .unk
    let i ← number env i u64
    let n ← number env n u64
    let j ← number env j u64
    let m ← number env m u64
    if !v.ty.fixed then throw s!"slice2 at {s.pos}"
    let l ← push (.len v.a)
    part env v.a (.and (.not (.le j.num (.add i.num n.num))) (.le (.add j.num m.num) l.num)) [(x, n), (y, m)] v.ty e want
  | "oom", [] => return (← other (typ (.a "oom" 0)), typ (.a "oom" 0))
  | "split", [a, k, .a l _, .a r _, e] =>
    let v ← value env a .unk
    let k ← number env k u64
    if !v.ty.fixed then throw s!"split at {s.pos}"
    let n ← push (.len v.a)
    let m ← push (.arith .wsub u64 .kept n k) (.eq (.val (← get).n) (.sub n.num k.num))
    part env v.a (.le k.num n.num) [(l, k), (r, m)] v.ty e want
  | "rgn", _ => return (← other .unk, .unk)
  | "box", [.l [.a "new-arr" _, n, x] _] =>
    let _ ← number env n u64
    let v ← value env x .unk
    return (← other .unk [v.a], .own (.arr v.ty))
  | "box", [x] =>
    let v ← value env x (match want with | .own u => u | _ => .unk)
    return (← other .unk [v.a] (t.takes v.ty), .own v.ty)
  | "unbox", [x] | "free%", [x] =>
    let v ← value env x .unk
    let ty := match v.ty with | .own u => u | _ => want
    return (← other ty [v.a], ty)
  | "grow!", [p, n, x] =>
    let v ← value env p .unk
    let n ← number env n u64
    let x ← value env x (match v.ty with | .own (.arr u) => u | t => t.elem.getD .unk)
    -- the value (own (arr T)) gives the array back
    if let .own (.arr _) := v.ty then return (← other v.ty [v.a, n, x.a] (.one 0), v.ty)
    return (← other .unit [v.a, n, x.a] (.one 0), .unit)
  | "slot!", [_, f] =>
    -- nothing is known of a call of a function with :slot but its type, which is that of f (E-SLOT: it has no :post)
    let _ ← value env f .unk
    return (← other .unit, .unit)
  | "fn-addr", [f] =>
    -- where the code lies: nothing is known of the number
    let _ ← value env f .unk
    return (← other (.int u64), .int u64)
  | "load-fn", [u, b] =>
    let b ← value env b .unk
    return (← other (typ u) [b.a], typ u)
  | "map-file", [_, fd, off, n] =>
    let _ ← number env fd u64
    let _ ← number env off u64
    let _ ← number env n u64
    -- it is empty if the file is shorter: nothing is said of its length
    return (.atom (← array (← push (← other (.int u64)))), .ref (.arr (.int ⟨7, false⟩)))
  | "dot", _ => return ← unknown env xs (t.tyOf env s)
  | "guard", [n, m, e] =>
    -- e writes nothing outside it (E-GUARD): when it is stopped nothing has changed, and what comes after it is not reached
    let _ ← number env n u64
    let _ ← number env m u64
    ex env e want
  | "par", [a, b] =>
    let (x, _) ← ex env a .unit
    let _ ← push x
    let (y, _) ← ex env b .unit
    let _ ← push y
    return (← other .unit, .unit)
  | "device", [_, .l [.a u _, ty, p] _, e] =>
    let p ← value env p (.int u64)
    ex ((u, { a := ← push (← other .unk [p.a]), ty := .ref (typ ty) }) :: env) e want
  | "mmio-load", [p] =>
    let v ← value env p .unk
    let ty := match v.ty with | .ref u => u | _ => .unk
    -- the address of `device` is believed to be that of a device (docs/trust.md): what is read or written there is no memory of the program
    return (← other ty [v.a], ty)
  | "mmio-store", [p, x] =>
    let v ← value env p .unk
    let x ← value env x (match v.ty with | .ref u => u | _ => .unk)
    return (← other .unit [v.a, x.a], .unit)
  | "raise", _ | "hole", _ =>
    for x in xs do let _ ← value env x .unk
    return (.halt, .never)
  | "try", e :: cs =>
    -- an error may come from anywhere in e: what e writes may then hold anything
    let mut r : M (Exp × Ty) := ex env e want
    for c in cs do
      match c with
      | .l [.a "catch" _, .l [.a x _, u] _, h] _ =>
        let before := r
        r := do
          let c ← push (← other .bool)
          let (a, ta) ← scope before
          let (b, tb) ← scope (do
            let _ ← push (← other .unit [] (writes t.mays a))
            let v ← push (← other (typ u))
            ex ((x, { a := v, ty := typ u, loose := (typ u).num.isSome && lent x h (typ u) }) :: env) h want)
          return (.ite (.le c.num (.lit 0)) a b, if ta == .never || ta == .unk then tb else ta)
      | _ => throw s!"try at {s.pos}"
    r
  | "match", e :: arms =>
    let v ← value env e .unk
    let byRef := match v.ty with | .ref _ => true | _ => false
    arm env v byRef arms want
  | "admit", [p] =>
    -- taken on trust, as the program says
    match t.scond (Vars.sp env) p with
    | some c => let _ ← push (.ite c .unit .halt) c; return (.unit, .unit)
    | none => return (.unit, .unit)
  | "assert", [p] =>
    let _ ← push .unit (all ((t.parts (Vars.sp env) p).filterMap id))
    return (.unit, .unit)
  | "assert", _ | "admit", _ | "unfold", _ | "use", _ | "intro", _ | "inst", _ | "witness", _ | "obtain", _ => return (.unit, .unit)
  | "cast", [u, x] | "cast%", [u, x] =>
    let v ← value env x .unk
    match typ u, v.ty with
    | .int t, .int _ | .int t, .unk | .int t, .bool =>
      if w = "cast" then return (.cast t (← check 'c' s.pos) v.a, .int t) else return (.wrap t v.a, .int t)
    | u, .float => return (← other u [v.a], u)
    | .float, _ => return (← other .float [v.a], .float)
    | _, _ => throw s!"cast at {s.pos}"
  | _, _ =>
    if let some (op, k) := opOf w then
      match xs with
      | [x, y] =>
        let ty ← match ← common env x y with | .unk => pure want | u => pure u
        match ty with
        | .int u =>
          let a ← number env x u
          let b ← number env y u
          return (.arith op u (← if k = ' ' then pure .kept else check k s.pos) a b, ty)
        | .float => return ← unknown env xs .float
        | _ => throw s!"the type of an operation at {s.pos}"
      | _ => throw s!"an operation at {s.pos}"
    if compares.contains w then return (.test (← cond env s), .bool)
    if let some f := t.fns.get? w then
      if f.params.length = xs.length || !t.types.contains w then return ← call env s f xs want
    if t.types.contains w then return ← make env xs w none want
    match w.splitOn "." with
    | [n, v] => if t.types.contains n then return ← make env xs n (some v) want
    | _ => pure ()
    if w = "drop" || w = "drop%" then if let [x] := xs then
      let v ← value env x .unk
      return (← other .unit [v.a], .unit)
    -- known to kic without a declaration: a u64 of which nothing more is known
    if ["mul-hi", "bit-len", "div-wide"].contains w then
      let vs ← xs.mapM fun x => number env x ⟨63, false⟩
      return (← other (.int ⟨63, false⟩) vs, .int ⟨63, false⟩)
    throw s!"the form {w} at {s.pos}"
where
  /-- Parts of the array a as arrays of their own, if c holds; what is written to them is written to a. -/
  part (env : Vars) (a : Atom) (c : Cond) (ps : List (String × Atom)) (ty : Ty) (e : S) (want : Ty) : M (Exp × Ty) := do
    let (x, t) ← scope do
      let mut env := env
      for (r, n) in ps do
        env := (r, { a := ← array n, ty }) :: env
      let (x, t) ← ex env e want
      let v ← push x (← guesses env e x t (← get).n)
      let _ ← push (← other .unit [a] (.one 0))
      return (.atom v, t)
    return (.ite c x .halt, t)
  arm (env : Vars) (v : Var) (byRef : Bool) (arms : List S) (want : Ty) : M (Exp × Ty) := do
    match arms with
    | [] => return (.halt, .never)
    | .l [p, b] _ :: r =>
      let run : M (Exp × Ty) := do
        let mut e := env
        match p with
        | .a w _ => if (((← read).names p v.ty).any (·.1 = w)) then e := (w, { v with loose := v.ty.num.isSome && lent w b v.ty }) :: e
        | _ =>
          for (n, u) in (← read).names p v.ty do
            let u := if byRef then .unk else u
            e := (n, { a := ← push (← other u [v.a]), ty := if u.fixed then (match u with | .arr _ => .ref u | _ => u) else u, loose := u.num.isSome && lent n b u }) :: e
        ex e b want
      let c ← match p with
        | .a w _ => match lit w with
          | some k => if v.ty.num.isSome then pure (Cond.eq v.a.num k.num) else throw s!"match at {p.pos}"
          | none =>
            if ((← read).names p v.ty).any (·.1 = w) || w = "_" then return (← run)
            pure (.le (.lit 1) (← push (← other .bool [v.a])).num)
        | _ => pure (.le (.lit 1) (← push (← other .bool [v.a])).num)
      let (x, t) ← scope run
      let (y, u) ← scope (arm env v byRef r want)
      return (.ite c x y, if t == .never || t == .unk then u else t)
    | s :: _ => throw s!"match at {s.pos}"
end

/-! ### Functions -/

/-- Is copy c of f in the program, as the list says? -/
def Tab.there (t : Tab) (f : Fn) (c : Nat) : Bool := t.claims.contains ('F', (f.d.kids.headD default).pos + 4, c)

/-- The core of copy c of the function f. -/
def Tab.fn (t : Tab) (f : Fn) (c : Nat) : Except String (Fun × List String) := do
  let ps := f.params.zipIdx
  let k := f.params.length
  let env : Vars := ps.map fun ((n, u), i) => (n, {
    a := .var i, ty := u,
    fs := f.more.zipIdx.filterMap fun ((j, g), m) => if i = j then some (g, .var (k + m)) else none,
    olds := f.olds.zipIdx.filterMap fun ((j, g), m) => if i = j then some (g, .var (k + f.more.length + m)) else none,
    oldAt := f.oldAt.zipIdx.filterMap fun ((j, e), m) => if i = j then some (e, .var (k + f.more.length + f.olds.length + m)) else none,
    loose := match u with | .ref _ => false | _ => !u.fixed && lent n ((f.d.field ":body").getD default) u })
  let arity := k + f.more.length + f.olds.length + f.oldAt.length
  let before := f.olds.zipIdx.filterMap fun ((j, g), m) => (t.cell ((f.params.map (·.2)).getD j .unk) g).map fun (c, n) =>
    Cond.eq (.val (k + f.more.length + m)) (.mem n c (.var j) (.lit 0))
  let before := before ++ f.oldAt.zipIdx.filterMap fun ((j, i), m) => (f.elemNum j).map fun n =>
    Cond.or (.le (.len j) (.lit i)) (.eq (.val (k + f.more.length + f.olds.length + m)) (.mem n 0 (.var j) (.lit i)))
  let types := ps.filterMap fun ((_, u), i) => u.num.map fun t => within t (.val i)
  -- the values at the start: `:pre` and `:post` speak of them
  let start : List (String × Sp) := env.map fun (n, v) => (n, Var.sp { v with loose := false })
  let pre := match c, f.d.field ":pre" with
    | 0, some p => (t.parts start p).filterMap id
    | _, _ => []
  -- what `:pre` says of memory at the start, said of the values `old` stands for: they stay when the memory is written
  let pre := pre ++ (before.flatMap fun b => match b with
    | .and (.le x m) _ => pre.filterMap fun c => let d := swapIn m x c; if d == c then none else some d
    | _ => [])
  let r := ((f.d.field ":out").bind (·.kids.head?)).getD default
  let post := match f.d.field ":post" with
    | some q => (t.parts ((r.word, Atom.sp (.var arity) f.out) :: start) q).filterMap id
    | none => []
  let ((x, ty), s) ← ((scope (ex env ((f.d.field ":body").getD default) f.out)).run t).run { n := arity, copy := c, there := t.there f c, mems := (overMemory (pre ++ post.filter (·.fits arity))).eraseDups }
  let dec := if s.hides then none else match f.d.field ":dec" with
    | some ms => ms.kids.mapM fun m => (t.sval start m).num
    | none => some []
  if f.out.num.isSome && ty != .never && ty != .unk && ty.num != f.out.num then throw "the type of the result"
  return ({ arity, pre := all (types ++ before ++ pre), post := all ((f.out.num.map fun t => within t (.val arity)).toList ++ post), touch := .none, body := x, dec }, s.whole)

/-- May a claim that the `:pre` of f holds be looked at: does the core have words for all of it? -/
def Tab.fullPre (t : Tab) (f : Fn) : Bool :=
  let k := f.params.length
  let start : List (String × Sp) := f.params.zipIdx.map fun ((n, u), i) => (n, Var.sp {
    a := .var i, ty := u,
    fs := f.more.zipIdx.filterMap fun ((j, g), m) => if i = j then some (g, .var (k + m)) else none })
  match f.d.field ":pre" with | some p => (t.parts start p).all (·.isSome) | none => true

/-- The same for calls through values. -/
def Tab.wholeValues (t : Tab) : Bool :=
  ((t.values.getD []).filterMap t.fns.get?).all fun f => !f.ok || t.fullPre f

partial def S.each (s : S) (f : S → List α) : List α := f s ++ s.kids.flatMap (·.each f)

/-- The definitions of the text. -/
def table (forms : List S) (cl : Claims) : Tab × List String := Id.run do
  let mut t : Tab := { claims := cl, typePre := !(forms.flatMap fun x => x.each fun s => if s.head = "->" && s.kids.any (·.word = ":pre") then [()] else []).isEmpty }
  let mut order : List String := []
  for x in forms do
    let d := if x.head = "publish" then x.kids.getD 1 default else x
    let n := (d.kids.getD 1 default).word
    match d.head with
    | "deftype" => t := { t with types := t.types.insert n d }
    | "defspec" => t := { t with specs := t.specs.insert n d }
    | "defn" | "extern" =>
      let ps := ((d.field ":in").map S.kids).getD [] |>.map fun p => ((p.kids.getD 0 default).word, typ (p.kids.getD 1 default))
      let names := d.gens
      let o := typ (((d.field ":out").map (·.kids.getD 1 default)).getD default)
      let out := o
      t := { t with fns := t.fns.insert n { idx := order.length, d, params := ps, more := [], out, hasPre := (d.field ":pre").isSome, ok := d.head = "defn" && !d.expands, gens := names } }
      order := n :: order
    | _ => pure ()
    for f in x.each fun s => if s.head = "set!" || s.head = "grow!" || s.head = "borrow!" then (match s.kids.getD 1 default with
        | .l [.a "." _, _, .a f _] _ => [f] | _ => []) else [] do
      t := { t with written := t.written.insert f }
  for (n, _) in t.types.toList do
    for (f, u) in t.fields (.name n []) do
      let k := t.kinds.getD f (t.kinds.size + 1)
      t := { t with kinds := t.kinds.insert f k }
      if !(((t.types.get? n).map S.gens).getD []).isEmpty then t := { t with vague := t.vague ||| 2 ^ k }
      if let some i := u.num then if !t.holds.contains (i, k) then t := { t with holds := (i, k) :: t.holds }
  for (n, f) in t.fns.toList do
    let ps := ((f.d.field ":in").map S.kids).getD []
    t := { t with fns := t.fns.insert n { f with may := ps.foldl (fun w p => w.join (t.gives (p.kids.getD 1 default))) .none } }
  -- numbers fields are compared with
  for x in forms do
    for (f, b) in x.each fun s => match s with
        | .l [.a op _, .l [.a "deref" _, .l [.a "." _, _, .a f _] _] _, .a w _] _ => if compares.contains op then (w.toInt?.map fun b => (f, b)).toList else []
        | _ => [] do
      if let some k := t.kinds.get? f then if !t.bounds.contains (k, b) then t := { t with bounds := (k, b) :: t.bounds }
  -- functions used as values
  if t.fns.contains "main" || t.fns.contains "kic-main" then
    let names := t.fns
    let used := forms.flatMap fun x => x.each fun s => match s with
      | .l (.a "defn" _ :: _ :: xs) _ | .l (.a "extern" _ :: _ :: xs) _ | .l (_ :: xs) _ => xs.filterMap fun a => match a with | .a w _ => if names.contains w then some w else none | _ => none
      | _ => []
    t := { t with values := some used.eraseDups }
  -- the numbers `:post` speaks of with `old`
  for (n, f) in t.fns.toList do
    if let some q := f.d.field ":post" then
      let os := (q.each fun s => if s.head = "old" then s.each fun x => match x with
        | .l [.a "." _, .a p _, .a g _] _ => match f.params.findIdx? (·.1 = p) with
          | some i => if (t.cell ((f.params.map (·.2)).getD i .unk) g).isSome then [(i, g)] else []
          | none => []
        | _ => [] else []).eraseDups
      let es := (q.each fun s => if s.head = "old" then s.each fun x => match x with
        | .l [.a "get" _, .a p _, .a i _] _ => match f.params.findIdx? (·.1 = p), i.toNat? with
          | some k, some i => if (f.elemNum k).isSome then [(k, i)] else []
          | _, _ => []
        | _ => [] else []).eraseDups
      t := { t with fns := t.fns.insert n { f with olds := os, oldAt := es } }
  order := order.reverse
  t := { t with mays := order.flatMap fun n =>
    let f : Fun := { arity := 0, pre := .tt, post := .tt, touch := ((t.fns.get? n).map (·.may)).getD .every, body := .halt }
    [f, f] }
  return (t, order)

/-- Which fields a function needs of the structs its parameters refer to: those it names, and those the functions it calls need. -/
def Tab.needs (t : Tab) (order : List String) : Tab := Id.run do
  let mut t := t
  let mut need : Std.HashMap String (List String) := {}
  let mut spec : Std.HashMap String (List String) := {}
  let named := fun (s : S) => (s.each fun s => match s with | .l [.a "." _, _, .a f _] _ => [f] | _ => []).eraseDups
  for (n, d) in t.specs.toList do spec := spec.insert n (named d)
  for n in order do
    let some f := t.fns.get? n | continue
    if !f.ok then continue
    let ws := f.d.words.eraseDups
    let mine := (named f.d ++ ws.flatMap (fun w => need.getD w [] ++ spec.getD w [])).eraseDups
    let more := f.params.zipIdx.flatMap fun ((_, u), i) => (t.stays u).filterMap fun g => if mine.contains g then some (i, g) else none
    need := need.insert n (more.map (·.2)).eraseDups
    t := { t with fns := t.fns.insert n { f with more } }
  return t

end Ki.Read
