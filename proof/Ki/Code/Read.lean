import Ki.Read
import Ki.Code.Low
/-!
From the text of a program of Ki to `Low`. What is said here of the meaning of a form is taken on trust, like `Low` itself; that the
program passed the checks of types, effects and borrows of kic is taken on trust too. A form that is not here makes the reader refuse the
function: nothing is then said of its code.
-/
namespace Ki.Code.Read
open Ki.Read (S Ty typ base u64 opOf compares Claims)

/-- A function: its parameters, those that take space, and its result. -/
structure Def where
  name : String
  d : S
  params : List (String × Ty)
  out : Ty
  pre : Bool
  raises : Bool
  /-- it takes memory of regions -/
  heap : Bool

structure Tab where
  types : Std.HashMap String S := {}
  fns : Std.HashMap String Def := {}
  /-- the place of copy c of a function in the program -/
  at' : Std.HashMap (String × Nat) Nat := {}
  claims : Claims := {}
  /-- the file and where it lies in memory; where strings may lie in the code of the copies of the functions (a guess: it is looked at) -/
  file : ByteArray := .empty
  base : Nat := 0
  /-- the numbers of the types, as errors carry them; the addresses of functions with `:pre` as values -/
  nums : Std.HashMap String Nat := {}
  vals : Std.HashMap String Nat := {}
  strs : Std.HashMap (String × Nat) (List Nat) := {}
  /-- the functions in which a region is not given back where that is not plain from the text (a guess: it is looked at) -/
  keeps : Std.HashSet String := {}

structure St where
  n : Nat
  copy : Nat
  name : String := ""
  /-- the string read last lies here; they lie in the order of the text -/
  last : Nat := 0
  /-- the types of the variables of the loop around -/
  loop : List Ty := []
  /-- where the memory for values of structs and enums is free, now and where the loop around began -/
  cur : Atom := .var 0
  base : Atom := .var 0
  /-- where the memory of regions is free, if the function takes any -/
  hp : Option Atom := none
  /-- does an error that is not caught here go on? -/
  raises : Bool := false
  binds : Array Exp := #[]

abbrev M := StateT St (ReaderT Tab (Except String))

/-- A value: its word (`none`: it takes no space) and its type. -/
structure Val where
  a : Option Atom
  ty : Ty
  deriving Inhabited

abbrev Vars := List (String × Val)

def bool : IntTy := ⟨0, false⟩

/-- The type of the word of a value; `none` for what is not one word. -/
def word : Ty → Option IntTy
  | .int t => some t
  | .bool => some bool
  | .ref _ => some u64
  -- a struct or an enum: its address
  | .name _ _ | .fn .. => some u64
  | _ => none

/-- What an expression gives: its value, if that takes space; then, if `ar`, where the memory for values is free after it (else it is
where it was). A form that has ways of its own (`if`, `match`, a loop) says it always. -/
structure R where
  x : Exp
  ty : Ty
  ar : Bool := false

def isName : Ty → Bool | .name _ _ => true | _ => false

/-- A type of functions: whether they have `:pre` and may raise errors is kept beside the result. -/
def fnTy (ps : List Ty) (out : Ty) (pre raises heap : Bool) : Ty :=
  .fn ps (.name (if pre then "pre" else "") [out, if raises then .unit else .never, if heap then .unit else .never])

/-- A type as it is written. -/
partial def typ' (s : S) : Ty :=
  match s with
  | .l (.a "->" _ :: r) _ =>
    match typ s with
    | .fn ps out =>
      let eff (n : String) := (r.takeWhile fun x => !x.word.startsWith ":").getLast?.any fun e => e.words.contains n
      fnTy ps out (r.any (·.word = ":pre")) (eff "err" && !eff "never") (eff "heap" || eff "alloc")
    | t => t
  | _ => typ s

/-- The names of types that are other names (`:body` no struct and no enum) are gone; what is not known is `unk`. -/
partial def resolve (types : Std.HashMap String S) : Ty → Ty
  | .ref t => .ref (resolve types t)
  | .arr t => .arr (resolve types t)
  | .own t => .own (resolve types t)
  | .fn ps (.name w [o, e, h]) => .fn (ps.map (resolve types)) (.name w [resolve types o, e, h])
  | .name n as => match types.get? n with
    | none => .unk
    | some d => match d.field ":body" with
      | some b => if b.head = "struct" || b.head = "enum" then .name n (as.map (resolve types)) else if as.isEmpty then resolve types (typ' b) else .unk
      | none => .unk
  | t => t

def push (x : Exp) : M Atom := modifyGet fun s => (.var s.n, { s with n := s.n + 1, binds := s.binds.push x })
/-- For what gives nothing. -/
def run (x : Exp) : M Unit := modify fun s => { s with binds := s.binds.push x }

/-- Where the two memories are free: what each way tells besides its value. -/
def free : M (List Atom) := return (← get).hp.toList ++ [(← get).cur]
def setFree (as : List Atom) : M Unit := modify fun s => match s.hp, as with
  | some _, [h, c] => { s with hp := some h, cur := c }
  | none, [c] => { s with cur := c }
  | _, _ => s

/-- The value of what was read, in a variable; where the memory for values is free is kept. -/
def take (r : R) : M Val := do
  if r.ty == .never then run r.x; return { a := none, ty := .never }
  let k := if (word r.ty).isSome then 1 else 0
  match r.x with
  | .ret as =>
    if r.ar then setFree (as.drop k)
    return { a := if k = 1 then as.head? else none, ty := r.ty }
  | x =>
    let n := (← get).n
    let fr ← free
    let j := if r.ar then fr.length else 0
    modify fun s => { s with n := n + k + j, binds := s.binds.push x }
    if r.ar then setFree ((List.range j).map fun i => .var (n + k + i))
    return { a := if k = 1 then some (.var n) else none, ty := r.ty }

def leaf (r : R) : M Exp := do
  if r.ar || r.ty == .never then return r.x
  let v ← take r
  return .ret (v.a.toList ++ (← free))

def closed {α} (m : M (Exp × α)) : M (Exp × α) := do
  let s ← get
  set { s with binds := #[] }
  let (x, t) ← m
  let bs := (← get).binds
  modify fun t => { s with last := t.last }
  return (bs.foldr .bind x, t)

/-- One of the ways: it says where the memory for values is free. -/
def scope (m : M R) : M (Exp × Ty) := closed do let r ← m; return (← leaf r, r.ty)

def check (k : Char) (p : Nat) : M Chk := do
  return if (← read).claims.getD (k, p, (← get).copy) false then .left p else .kept

def lit (n : Int) : Atom := .lit (BitVec.ofInt 64 n)

def up (n k : Nat) : Nat := (n + k - 1) / k * k

mutual
/-- Size and alignment of a value in memory. -/
partial def lay (types : Std.HashMap String S) (t : Ty) : Option (Nat × Nat) :=
  match t with
  | .int t => some (t.bytes, t.bytes)
  | .bool => some (1, 1)
  | .unit => some (0, 1)
  | .ref _ | .arr _ | .own _ | .fn .. => some (8, 8)
  | .name n [] => do
    let (en, vs) ← shape types n
    let al := vs.foldl (fun m (_, _, _, a) => max m a) (if en then 4 else 1)
    let e := vs.foldl (fun m (_, _, e, a) => max m (up e a)) (if en then 4 else 0)
    return (max 1 (up e al), al)
  | _ => none

/-- Is it an enum? Its variants (a struct has one): their fields with types and places, where they end, their alignment. -/
partial def shape (types : Std.HashMap String S) (n : String) : Option (Bool × List (String × List (String × Ty × Nat) × Nat × Nat)) := do
  let d ← types.get? n
  if (d.field ":gen").isSome then none
  let run (start : Nat) (fs : List (String × Ty)) : Option (List (String × Ty × Nat) × Nat × Nat) := do
    let mut o := start
    let mut al := 1
    let mut r := []
    for (n, u) in fs do
      let (s, a) ← lay types u
      o := up o a
      r := (n, u, o) :: r
      o := o + s
      al := max al a
    return (r.reverse, o, al)
  match ← d.field ":body" with
  | .l (.a "struct" _ :: fs) _ =>
    let (r, e, a) ← run 0 (fs.map fun f => ((f.kids.getD 0 default).word, resolve types (typ' (f.kids.getD 1 default))))
    return (false, [(n, r, e, a)])
  | .l (.a "enum" _ :: vs) _ =>
    let vs := vs.map fun v => ((v.kids.getD 0 default).word, (v.kids.drop 1).map fun u => ("", resolve types (typ' u)))
    let al ← vs.foldlM (fun m (_, us) => return max m (← run 0 us).2.2) 4
    return (true, ← vs.mapM fun (n, us) => return (n, ← run (up 4 al) us))
  | _ => none
end

/-- Must a value of it be used exactly once? Then it is not copied where it is read. -/
partial def once (types : Std.HashMap String S) : Ty → Bool
  | .own _ | .arr _ => true
  | .name n _ => ((types.get? n).bind (·.field ":univ")).isSome || match shape types n with
    | some (_, vs) => vs.any fun (_, fs, _) => fs.any fun (_, u, _) => once types u
    | none => false
  | _ => false

/-- The bytes of a string literal, with its quotes; the escapes are those of JSON (of `\\u` the reader has no word). -/
def unquote (w : String) : Option (List UInt8) :=
  let rec go : List UInt8 → Option (List UInt8)
    | [] => none
    | [34] => some []
    | 92 :: c :: r => do
      let b ← match c with | 34 => some 34 | 92 => some 92 | 47 => some 47 | 98 => some 8 | 102 => some 12 | 110 => some 10 | 114 => some 13 | 116 => some 9 | _ => none
      return b :: (← go r)
    | c :: r => do return c :: (← go r)
  match w.toUTF8.toList with | 34 :: r => go r | _ => none

/-- Do these bytes lie at the address a of the file, after their number? -/
def Tab.holds (t : Tab) (a : Nat) (bs : List UInt8) : Bool :=
  let byte (i : Nat) : Option UInt8 := if a < t.base then none else t.file[a - t.base + i]?
  (List.range 8).all (fun i => byte i == some (UInt8.ofNat (bs.length / 256 ^ i % 256))) && bs.zipIdx.all fun (b, i) => byte (8 + i) == some b

/-- A string is the address of an array of bytes that lies in the file. -/
def string (w : String) (p : Nat) : M Atom := do
  let some bs := unquote w | throw s!"the string at {p}"
  let s ← get
  let t ← read
  let some a := ((t.strs.getD (s.name, s.copy) []).find? fun a => s.last < a && t.holds a bs) | throw s!"where the string at {p} lies"
  set { s with last := a }
  return .lit (BitVec.ofNat 64 a)

def size (t : Ty) (p : Nat) : M Nat := do
  match lay (← read).types t with | some (s, _) => return s | none => throw s!"the layout of a type at {p}"

/-- The bytes that a value of a struct or an enum takes in the memory for values. -/
def room (n : Nat) : Nat := up (max n 1) 16

def plus (a : Atom) (n : Nat) : M Atom := if n = 0 then pure a else push (.arith .wadd u64 .kept a (lit n))

def alloc (n : Nat) : M Atom := do
  let a := (← get).cur
  let c ← plus a (room n)
  run .room
  modify fun s => { s with cur := c }
  return a

/-- n bytes from a to b, by 8, then by 4, 2, 1. -/
def copy (a b : Atom) (n : Nat) (p : Nat) : M Unit := do
  if n > 2032 then throw s!"a large copy at {p}"
  let mut o := 0
  while o < n do
    let k := if n - o ≥ 8 then 8 else if n - o ≥ 4 then 4 else if n - o ≥ 2 then 2 else 1
    let t : IntTy := ⟨8 * k - 1, false⟩
    let v ← push (.load t (← plus a o))
    run (.store t (← plus b o) v)
    o := o + k

/-- What is read from where it is kept: a struct or an enum gets a copy of its own. -/
def fresh (a : Atom) (t : Ty) (p : Nat) : M Atom := do
  if !isName t || once (← read).types t then return a
  let n ← size t p
  let b ← alloc n
  copy a b n p
  return b

/-- The value of type t at the address a. -/
def fetch (a : Atom) (t : Ty) (p : Nat) : M R := do
  if t == .unit then return { x := .ret [], ty := t }
  if isName t then return { x := .ret [← fresh a t p], ty := t }
  let some w := word t | throw s!"the type of what is read at {p}"
  return { x := .load w a, ty := t }

def put (a v : Atom) (t : Ty) (p : Nat) : M Unit := do
  if isName t then copy v a (← size t p) p
  else match (match t with | .arr _ => some u64 | _ => word t) with
    | some w => run (.store w a v)
    | none => throw s!"the type of what is written at {p}"

/-- A new struct or variant (with its number) of type t; the last field is written first. -/
def build (t : Ty) (tag : Option Nat) (fs : List (Val × Nat)) (p : Nat) : M R := do
  let a ← alloc (← size t p)
  for (v, o) in fs.reverse do
    if v.ty != .unit then
      let some x := v.a | throw s!"no value at {p}"
      put (← plus a o) x v.ty p
  if let some k := tag then run (.store ⟨31, false⟩ a (lit k))
  return { x := .ret [a], ty := t }

/-- `T.v`: its type, its number, its fields. -/
def variant (w : String) : M (Option (Ty × Nat × List (String × Ty × Nat))) := do
  let [t, v] := w.splitOn "." | return none
  let some (true, vs) := shape (← read).types t | return none
  let some i := vs.findIdx? (·.1 = v) | return none
  return some (.name t [], i, (vs.getD i default).2.1)

def tyM (s : S) : M Ty := do return resolve (← read).types (typ' s)

/-- The number that an error of type t carries. -/
def tag (t : Ty) (p : Nat) : M Nat := do
  let .name n _ := t | throw s!"an error that is no declared type at {p}"
  if n = "oom" then return 1000000001
  let some i := (← read).nums.get? n | throw s!"the number of a type at {p}"
  return if i < 48 then i else i + 64

/-- A function as a value: the address of its code, or of what stands for it. -/
def fnVal (f : Def) (want : Ty) (p : Nat) : M Val := do
  let t := fnTy (f.params.map (·.2)) f.out f.pre f.raises f.heap
  if want != t then throw s!"the function {f.name} as a value of another type at {p}"
  let some a := (← read).vals.get? f.name | throw s!"where the function {f.name} is as a value at {p}"
  return { a := some (lit a), ty := t }

/-- A call x of what gives a value of type t (and `grow` bytes), and says where the memory of regions is free then. -/
def answer (x : Exp) (t : Ty) (grow : Nat) (heap : Bool) (p : Nat) : M R := do
  if !heap && grow = 0 then return { x, ty := t }
  let n := (← get).n
  let k := if (word t).isSome then 1 else 0
  modify fun s => { s with n := n + k + (if heap then 1 else 0), binds := s.binds.push x }
  if heap then
    if (← get).hp.isNone then throw s!"the effect of the call at {p}"
    modify fun s => { s with hp := some (.var (n + k)) }
  let c ← plus (← get).cur grow
  modify fun s => { s with cur := c }
  return { x := .ret (if k = 1 then [.var n] else []), ty := t }

/-- The words before those of the parameters. -/
def hidden (heap : Bool) (p : Nat) : M (List Atom) := do
  let cur := (← get).cur
  if !heap then return [cur]
  let some h := (← get).hp | throw s!"the effect of the call at {p}"
  return [cur, h]

/-- Memory of regions for n values of `size` bytes: where it is free. If there is not enough, `oom`. -/
def heapFor (n : Atom) (size : Nat) (p : Nat) : M Atom := do
  let some h := (← get).hp | throw s!"the memory of a region at {p}"
  let e ← push .heapEnd
  let e ← push (.arith .wsub u64 .kept e h)
  let e ← push (.arith .wsub u64 .kept e (lit 16))
  let q ← push (.arith .div u64 (.left 0) e (lit size))
  let c ← push (.cmp .gt u64 n q)
  let (x, _) ← closed do
    let a ← alloc 16
    run (.store u64 a (lit 1000000001))
    return (.raise a (← get).cur, ())
  run (.ite c x (.ret []))
  return h

/-- Does the text take memory of a region that begins outside of it? What it calls is not looked at. -/
partial def outside (rs : List String) : S → Bool
  | .l (.a "region" _ :: r :: xs) _ => xs.any (outside (r.word :: rs))
  | .l (.a "new" _ :: r :: xs) _ | .l (.a "new-arr" _ :: r :: xs) _ => !rs.contains r.word || xs.any (outside rs)
  | .l xs _ => xs.any (outside rs)
  | _ => false

def atomOf (v : Val) (p : Nat) : M Atom := match v.a with | some a => return a | none => throw s!"no value at {p}"

mutual
partial def value (env : Vars) (s : S) (want : Ty) : M Val := do
  if let .a w _ := s then
    if let some v := env.lookup w then
      match v.a with | some a => return { v with a := some (← fresh a v.ty s.pos) } | none => return v
    if w = "true" then return { a := some (.lit 1), ty := .bool }
    if w = "false" then return { a := some (.lit 0), ty := .bool }
    if w.startsWith "\"" then return { a := some (← string w s.pos), ty := .ref .str }
    if let some f := (← read).fns.get? w then return ← fnVal f want s.pos
    if let some n := w.toInt? then
      let .int t := want | throw s!"the type of {w} at {s.pos}"
      if t.has n then return { a := some (lit n), ty := want } else throw s!"the number at {s.pos}"
  take (← ex env s want)

partial def tyOf (env : Vars) (s : S) : M Ty := do
  let st ← get
  let t ← (try return (← value env s .unk).ty catch _ => pure .unk)
  set st
  return t

partial def common (env : Vars) (x y : S) (want : Ty) : M Ty := do
  if want != .unk then return want
  match ← tyOf env x with
  | .unk | .never => tyOf env y
  | t => return t

partial def number (env : Vars) (s : S) (t : Ty) : M Atom := do
  let v ← value env s t
  if v.ty != t then throw s!"the type of an operand at {s.pos}"
  atomOf v s.pos

/-- Where a reference points to: the address of a field or what a variable holds; the type is that of what is there. -/
partial def ref (env : Vars) (s : S) : M (Atom × Ty) := do
  let v ← value env s .unk
  let .ref t := v.ty | throw s!"not a reference at {s.pos}"
  return (← atomOf v s.pos, t)

partial def elem (env : Vars) (a : S) : M (Atom × Ty) := do
  let v ← value env a .unk
  let u ← match v.ty with | .ref (.arr u) => pure u | .ref .str => pure (Ty.int ⟨7, false⟩) | _ => throw s!"not an array at {a.pos}"
  return (← atomOf v a.pos, u)

partial def place (a i : Atom) (w : Nat) : M Atom := do
  let b ← push (.arith .wadd u64 .kept a (lit 8))
  let o ← push (.arith .wmul u64 .kept i (lit w))
  push (.arith .wadd u64 .kept b o)

partial def field (env : Vars) (s : S) (t : Ty) : M Val := do
  -- a field that is an array takes a reference to one: both are its address
  let v ← value env s (match t with | .arr _ => .ref t | _ => t)
  let v := match t with | .arr _ => if v.ty == .ref t then { v with ty := t } else v | _ => v
  if v.ty != t then throw s!"the type of a field at {s.pos}"
  return v

partial def body (env : Vars) (ss : List S) (want : Ty) : M R := do
  match ss with
  | [] => return { x := .ret [], ty := .unit }
  | [s] => ex env s want
  | s :: r =>
    let v ← value env s .unit
    if v.ty == .never then return { x := .ret [], ty := .never }
    body env r want

/-- The two ways of a condition. -/
partial def ways (c : Atom) (x : M R) (y : Ty → M R) (p : Nat) : M R := do
  let (x, t) ← scope x
  let (y, u) ← scope (y t)
  if t != u && t != .never && u != .never then throw s!"the types of the ways at {p}"
  return { x := .ite c x y, ty := if t == .never then u else t, ar := true }

/-- The value v is matched with the pattern s: `yes` with the variables it names, or `no`. -/
partial def pat (env : Vars) (v : Val) (s : S) (yes : Vars → M R) (no : Ty → M R) : M R := do
  let tag (k : Nat) (yes : M R) : M R := do
    let g ← push (.load ⟨31, true⟩ (← atomOf v s.pos))
    ways (← push (.cmp .eq ⟨31, true⟩ g (lit k))) yes no s.pos
  match s with
  | .a w _ =>
    if w = "_" then return ← yes env
    if w = "true" then return ← ways (← atomOf v s.pos) (yes env) no s.pos
    if w = "false" then return ← ways (← push (.arith .bxor bool .kept (← atomOf v s.pos) (.lit 1))) (yes env) no s.pos
    if let some n := w.toInt? then
      let .int t := v.ty | throw s!"the pattern at {s.pos}"
      return ← ways (← push (.cmp .eq t (← atomOf v s.pos) (lit n))) (yes env) no s.pos
    if let some (t, k, _) ← variant w then
      if v.ty != t then throw s!"the pattern at {s.pos}"
      return ← tag k (yes env)
    if w.contains '.' then throw s!"the pattern at {s.pos}"
    yes ((w, v) :: env)
  | .l (h :: ps) _ =>
    let (t, k, fs) ← match ← variant h.word with
      | some (t, k, fs) => pure (t, some k, fs)
      | none => match shape (← read).types h.word with
        | some (false, [(_, fs, _)]) => pure (.name h.word [], none, fs)
        | _ => throw s!"the pattern at {s.pos}"
    if v.ty != t || fs.length != ps.length then throw s!"the pattern at {s.pos}"
    let rec go : List (S × String × Ty × Nat) → Vars → M R
      | [], env => yes env
      | (.a "_" _, _) :: r, env => go r env
      | (q, _, u, o) :: r, env => do
        let a ← plus (← atomOf v s.pos) o
        -- a struct inside stays where it is
        let x ← if isName u then pure { a := some a, ty := u } else match u with
          | .arr _ => pure { a := some (← push (.load u64 a)), ty := .ref u }
          | _ => take (← fetch a u s.pos)
        pat env x q (go r) no
    match k with
    | some k => tag k (go (ps.zip fs) env)
    | none => go (ps.zip fs) env
  | _ => throw s!"the pattern at {s.pos}"

partial def ex (env : Vars) (s : S) (want : Ty) : M R := do
  match s with
  | .a w _ =>
    if (env.lookup w).isSome || w = "true" || w = "false" || w.toInt?.isSome || w.startsWith "\"" then
      let v ← value env s want
      return { x := .ret v.a.toList, ty := v.ty }
    if let some (t, k, []) ← variant w then return ← build t (some k) [] s.pos
    throw s!"the word {w} at {s.pos}"
  | .l [] _ => return { x := .ret [], ty := .unit }
  | .l (h :: xs) _ =>
  let h := match h with | .l (.a "rgn" _ :: f :: _) _ => f | _ => h
  let w := h.word
  if let some g := env.lookup w then
    let .fn ps (.name pre [out, e, hs]) := g.ty | throw s!"a call of what at {s.pos}"
    if ps.length != xs.length then throw s!"a call at {s.pos}"
    let as ← (xs.zip ps).mapM fun (x, u) => number env x u
    -- with `:pre` shown at the call it goes to the jump before the address
    let a ← atomOf g s.pos
    let shown := (← read).claims.getD ('v', s.pos, (← get).copy) false
    let a ← if pre = "pre" && shown then push (.arith .wsub u64 .kept a (lit 9)) else pure a
    let grow ← if isName out then do pure (room (← size out s.pos)) else pure 0
    let heap := hs == .unit
    let more := if heap then [u64] else []
    let sg : Sig := { params := u64 :: more ++ ps.filterMap word, outs := (word out).toList ++ more, grow, raises := e == .unit, heap }
    return ← answer (.callv sg a ((← hidden heap s.pos) ++ as)) out grow heap s.pos
  if w = "" then throw s!"a call through a value at {s.pos}"
  match w, xs with
  | "let", [.l bs _, b] =>
    let mut e := env
    for x in bs do
      match x with
      | .l [.a n _, v] _ => e := (n, ← value e v .unk) :: e
      | _ => throw s!"let at {s.pos}"
    ex e b want
  | "do", _ => body env xs want
  | "the", [u, x] =>
    let u ← tyM u
    let v ← value env x u
    if v.ty != u then throw s!"the type at {s.pos}"
    return { x := .ret v.a.toList, ty := v.ty }
  | "if", [c, a, b] =>
    let ty ← common env a b want
    let c ← number env c .bool
    ways c (ex env a ty) (fun _ => ex env b ty) s.pos
  | "match", e :: arms =>
    let v ← value env e .unk
    let rec go : List S → Ty → M R
      | [], _ => return { x := .halt, ty := .never }
      | .l (p :: b) _ :: r, t => pat env v p (fun env => body env b t) (fun u => go r (if t == .unk && u != .never then u else t))
      | _, _ => throw s!"match at {s.pos}"
    go arms want
  | "loop", .l bs _ :: r =>
    let vs ← bs.mapM fun
      | .l [.a n _, v] _ => return (n, ← value env v .unk)
      | _ => throw s!"loop at {s.pos}"
    let ts ← vs.mapM fun (_, v) => match word v.ty with | some t => pure t | none => throw s!"a variable of a loop at {s.pos}"
    let s0 ← get
    let n := s0.n
    let new := vs.zipIdx.map fun ((x, v), i) => (x, { a := some (.var (n + i)), ty := v.ty : Val })
    -- with structs among the variables, where the memory for values is free is one more of them
    let more := vs.any fun (_, v) => isName v.ty
    let k := vs.length
    let hs := s0.hp.toList
    let j := k + hs.length
    modify fun s => { s with n := n + j + (if more then 1 else 0), loop := vs.map (·.2.ty), base := s0.cur, hp := s0.hp.map fun _ => .var (n + k), cur := if more then .var (n + j) else s0.cur }
    let (x, ty) ← scope (ex (new.reverse ++ env) (r.getLastD default) want)
    modify fun s => { s with n, loop := s0.loop, base := s0.base, cur := s0.cur, hp := s0.hp }
    return { x := .loop (ts ++ hs.map (fun _ => u64) ++ if more then [u64] else []) (vs.filterMap (·.2.a) ++ hs ++ if more then [s0.cur] else []) x, ty, ar := true }
  | "recur", _ =>
    let ts := (← get).loop
    if ts.length != xs.length then throw s!"recur at {s.pos}"
    let vs ← (xs.zip ts).mapM fun (x, u) => number env x u
    let hs := (← get).hp.toList
    if !ts.any isName then return { x := .recur (vs ++ hs), ty := .never }
    -- the structs are copied past everything, then down to where the loop began
    let vs ← (vs.zip ts).mapM fun (v, u) => do
      if !isName u then return v
      let n ← size u s.pos
      let b ← alloc n
      copy v b n s.pos
      return b
    let mut at' := (← get).base
    let mut out := []
    for (v, u) in vs.zip ts do
      if isName u then
        let n ← size u s.pos
        copy v at' n s.pos
        out := at' :: out
        at' ← plus at' (room n)
      else out := v :: out
    return { x := .recur (out.reverse ++ hs ++ [at']), ty := .never }
  | "raise", [e] =>
    let v ← value env e .unk
    let a ← alloc 16
    run (.store u64 (← plus a 8) (← atomOf v s.pos))
    run (.store u64 a (lit (← tag v.ty s.pos)))
    return { x := .raise a (← get).cur, ty := .never }
  | "try", b :: cs =>
    let s0 ← get
    modify fun s => { s with loop := [], raises := true }
    let (x, t) ← scope (ex env b want)
    let e := Atom.var s0.n
    modify fun s => { s with n := s0.n + 2, loop := s0.loop, raises := s0.raises, hp := s0.hp, cur := .var (s0.n + 1) }
    let rec hands : List S → Ty → M R
      | [], _ => do
        let s ← get
        return { x := if s.raises then .raise e s.cur else .never, ty := .never }
      | .l [_, .l [.a n' _, u] _, h] _ :: r, t => do
        let oom := u.word = "oom"
        let u ← if oom then pure (.name "oom" []) else tyM u
        let c ← push (.cmp .eq u64 (← push (.load u64 e)) (lit (← tag u s.pos)))
        -- the value of the error moves down to where the memory for values was free as the body began
        let one : M R := do
          if oom then
            modify fun s => { s with cur := s0.cur }
            return ← ex env h (if want == .unk && t != .never then t else want)
          let v ← push (.load u64 (← plus e 8))
          let n ← size u s.pos
          copy v s0.cur n s.pos
          let c ← plus s0.cur (room n)
          modify fun s => { s with cur := c }
          ex ((n', { a := some s0.cur, ty := u }) :: env) h (if want == .unk && t != .never then t else want)
        ways c one (fun u => hands r (if t == .never then u else t)) s.pos
      | _, _ => throw s!"try at {s.pos}"
    let (y, u) ← scope (hands cs t)
    modify fun s => { s with n := s0.n, cur := s0.cur, hp := s0.hp }
    if t != u && t != .never && u != .never then throw s!"the types of try at {s.pos}"
    return { x := .try x y, ty := if t == .never then u else t, ar := true }
  | "region", [r, b] =>
    let s0 ← get
    if s0.hp.isNone then throw s!"a region at {s.pos}"
    let v ← value env b want
    -- what was taken from the region is free again, unless there is something of another region above
    if v.ty != .never && !outside [r.word] b && !(← read).keeps.contains s0.name then modify fun s => { s with hp := s0.hp }
    return { x := .ret v.a.toList, ty := v.ty }
  | "new", [_, e] =>
    let v ← value env e .unk
    let n := room (← size v.ty s.pos)
    let h ← heapFor (.lit 1) n s.pos
    let c ← plus h n
    modify fun s => { s with hp := some c }
    if let some x := v.a then put h x v.ty s.pos
    return { x := .ret [h], ty := .ref v.ty }
  | "new-arr", [_, n, e] =>
    let n ← number env n (.int u64)
    let v ← value env e .unk
    let some x := v.a | throw s!"the elements at {s.pos}"
    let z ← size v.ty s.pos
    let h ← heapFor n z s.pos
    run (.store u64 h n)
    let q ← plus h 8
    -- count elements from p on: where they end
    let fill (count p x : Atom) : M Atom := do
      let m := (← get).n
      let (b, _) ← closed do
        modify fun s => { s with n := m + 2 }
        let (one, _) ← closed do
          put (.var (m + 1)) x v.ty s.pos
          let p ← plus (.var (m + 1)) z
          let c ← push (.arith .wsub u64 .kept (.var m) (lit 1))
          return (.recur [c, p], ())
        return (.ite (.var m) one (.ret [.var (m + 1)]), ())
      push (.loop [u64, u64] [count, p] b)
    let fast := v.ty == .int u64 || v.ty == .int ⟨7, false⟩
    let (n, p, x) ← if !(fast && x == .lit 0) then pure (n, q, x) else do
      -- many zeros: new pages from the system, and the ends by hand
      let sh (o : Op) (a : Atom) (k : Nat) : M Atom := if k = 0 then pure a else push (.arith o u64 .kept a (lit k))
      let page (a : Atom) := do sh .shl (← sh .shr (← sh .shl (← sh .shr a 12) 12) 12) 12
      let (k, big) := if z = 1 then (0, 18) else (3, 15)
      let c ← sh .shr n big
      let m := (← get).n
      let c ← push (.ite x (.ret [lit 0]) (.ret [c]))
      let (some', _) ← closed do
        let a ← page (← plus q 4095)
        let b ← page (← push (.arith .wadd u64 .kept q (← sh .shl n k)))
        let w ← push (.sys 9 a (← push (.arith .wsub u64 .kept b a)) (lit 0) (lit 0))
        let d ← push (.arith .wsub u64 .kept w a)
        let n ← push (.load u64 h)
        let (y, _) ← closed do
          let _ ← fill (← sh .shr (← push (.arith .wsub u64 .kept a q)) k) q (lit 0)
          let e ← push (.arith .wadd u64 .kept q (← sh .shl n k))
          return (.ret [← sh .shr (← push (.arith .wsub u64 .kept e b)) k, b, lit 0], ())
        return (.ite d (.ret [n, q, lit 0]) y, ())
      let _ := m
      run (.ite c some' (.ret [n, q, x]))
      let m := (← get).n
      modify fun s => { s with n := m + 3 }
      pure (.var m, .var (m + 1), .var (m + 2))
    let p ← fill n p x
    let p ← push (.arith .band u64 .kept (← plus p 15) (lit (-16)))
    modify fun s => { s with hp := some p }
    return { x := .ret [h], ty := .ref (.arr v.ty) }
  -- of more than two: the first two, then the next
  | "and", [a] | "or", [a] => ex env a .bool
  | "and", a :: b :: c :: r | "or", a :: b :: c :: r => ex env (.l (h :: .l [h, a, b] s.pos :: c :: r) s.pos) .bool
  | "and", [a, b] =>
    let c ← number env a .bool
    ways c (ex env b .bool) (fun _ => return { x := .ret [.lit 0], ty := .bool }) s.pos
  | "or", [a, b] =>
    let c ← number env a .bool
    ways c (return { x := .ret [.lit 1], ty := .bool }) (fun _ => ex env b .bool) s.pos
  | "not", [a] => return { x := .arith .bxor bool .kept (← number env a .bool) (.lit 1), ty := .bool }
  | "len", [a] =>
    let (a, _) ← elem env a
    return { x := .load u64 a, ty := .int u64 }
  | "get", [a, i] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    run (.within (← check 'g' s.pos) a i)
    fetch (← place a i (← size u s.pos)) u s.pos
  | "set-at", [a, i, x] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    let x ← number env x u
    run (.within (← check 's' s.pos) a i)
    put (← place a i (← size u s.pos)) x u s.pos
    return { x := .ret [], ty := .unit }
  | ".", [p, f] =>
    let (a, t) ← ref env p
    let .name n [] := t | throw s!"a field of what at {s.pos}"
    let some (false, [(_, fs, _)]) := shape (← read).types n | throw s!"the layout of {n} at {s.pos}"
    let some (u, o) := fs.lookup f.word | throw s!"the field at {s.pos}"
    let a ← plus a o
    -- a field that is a reference is read; so is the address of an array
    match u with
    | .ref _ => return { x := .load u64 a, ty := u }
    | .arr _ => return { x := .load u64 a, ty := .ref u }
    | _ => return { x := .ret [a], ty := .ref u }
  | "deref", [p] =>
    let (a, t) ← ref env p
    fetch a t s.pos
  | "set!", [p, x] =>
    let (a, t) ← ref env p
    put a (← number env x t) t s.pos
    return { x := .ret [], ty := .unit }
  | "borrow", [p, .a b _, e] | "borrow!", [p, .a b _, e] =>
    let some v := env.lookup p.word | throw s!"borrow at {s.pos}"
    match v.ty with
    | .name _ _ => ex ((b, { v with ty := .ref v.ty }) :: env) e want
    | .ref _ => ex ((b, v) :: env) e want
    | _ => throw s!"borrow at {s.pos}"
  | "cast", [u, x] | "cast%", [u, x] =>
    let v ← value env x .unk
    match ← tyM u, v.ty with
    | .int u, .int t => if w = "cast" then return { x := .cast t u (← check 'c' s.pos) (← atomOf v s.pos), ty := .int u } else return { x := .wrap t u (← atomOf v s.pos), ty := .int u }
    | .int u, .bool => if w = "cast" then return { x := .cast bool u .kept (← atomOf v s.pos), ty := .int u } else throw s!"cast at {s.pos}"
    | _, _ => throw s!"cast at {s.pos}"
  | "os-put", [c] => return { x := .put (← number env c (.int u64)), ty := .unit }
  | "os-close", [x] | "os-exit", [x] =>
    let a ← number env x (.int u64)
    let _ ← push (.sys (if w = "os-close" then 3 else 231) a (lit 0) (lit 0) (lit 0))
    return { x := .ret [], ty := .unit }
  | "os-clock", [] => return { x := .piece 1 [], ty := .int u64 }
  | "os-spawn", [a, b] | "os-exec", [a, b] =>
    let a ← if w = "os-exec" then number env a (.int u64) else do pure (← elem env a).1
    let b ← number env b (.int u64)
    return { x := .piece (if w = "os-exec" then 2 else 0) [b, a], ty := .int u64 }
  -- the numbers with a point have no words here, but for this way from the bits of an f64 to those of an f32
  | "f32-bits", [.l [.a "cast" _, .a "f32" _, .l [.a "bits-f64" _, x] _] _] =>
    return { x := .piece 3 [← number env x (.int u64)], ty := .int ⟨31, false⟩ }
  | "os-argc", [] => return { x := .load u64 (← push (.load u64 (lit 0x800000))), ty := .int u64 }
  | "os-arg", [i, j] =>
    let i ← number env i (.int u64)
    let j ← number env j (.int u64)
    let c ← push (.load u64 (← push (.load u64 (lit 0x800000))))
    let c ← push (.cmp .ge u64 i c)
    let (x, _) ← closed do
      let i ← plus i 1
      let a ← push (.load u64 (lit 0x800000))
      let q ← push (.load u64 (← push (.arith .wadd u64 .kept a (← push (.arith .wmul u64 .kept i (lit 8))))))
      let m := (← get).n
      let (b, _) ← closed do
        modify fun s => { s with n := m + 2 }
        let b ← push (.load ⟨7, false⟩ (.var (m + 1)))
        let q ← plus (.var (m + 1)) 1
        let (x, _) ← closed do
          let (x, _) ← closed do return (.recur [← push (.arith .wsub u64 .kept (.var m) (lit 1)), q], ())
          return (.ite (.var m) x (.ret [b]), ())
        return (.ite b x (.ret [lit 0]), ())
      return (.loop [u64, u64] [j, q] b, ())
    return { x := .ite c (.ret [lit 0]) x, ty := .int ⟨7, false⟩ }
  | "os-open", p :: r | "os-rm", p :: r =>
    -- the name must have a 0 in the array; else -1
    let (a, _) ← elem env p
    let fs ← r.mapM fun x => number env x (.int u64)
    let l ← push (.load u64 a)
    let q ← plus a 8
    let e ← push (.arith .wadd u64 .kept l q)
    let m := (← get).n
    let (b, _) ← closed do
      modify fun s => { s with n := m + 1 }
      let c ← push (.cmp .ge u64 (.var m) e)
      let (x, _) ← closed do
        let b ← push (.load ⟨7, false⟩ (.var m))
        let i ← plus (.var m) 1
        return (.ite b (.recur [i]) (.sys (if w = "os-open" then 257 else 263) (lit (-100)) q (fs.getD 0 (lit 0)) (fs.getD 1 (lit 0))), ())
      return (.ite c (.ret [lit (-1)]) x, ())
    return { x := .loop [u64] [q] b, ty := .int u64 }
  | "os-write", [d, p, i, n] | "os-read", [d, p, i, n] | "os-dents", [d, p, i, n] =>
    -- the n bytes from the element i on, if they are in the array; else -1
    let d ← number env d (.int u64)
    let (a, _) ← elem env p
    let i ← number env i (.int u64)
    let n ← number env n (.int u64)
    let l ← push (.load u64 a)
    let c ← push (.cmp .gt u64 i l)
    let (x, _) ← closed do
      let r ← push (.arith .wsub u64 .kept l i)
      let c ← push (.cmp .le u64 n r)
      let (x, _) ← closed do
        let b ← push (.arith .wadd u64 .kept a (lit 8))
        let q ← push (.arith .wadd u64 .kept b i)
        return (.sys (if w = "os-write" then 1 else if w = "os-read" then 0 else 217) d q n (lit 0), ())
      return (.ite c x (.ret [lit (-1)]), ())
    return { x := .ite c (.ret [lit (-1)]) x, ty := .int u64 }
  | _, _ =>
    if let some (op, k) := opOf w then
      let [x, y] := xs | throw s!"an operation at {s.pos}"
      let ty ← common env x y want
      let .int t := ty | throw s!"the type of an operation at {s.pos}"
      let a ← number env x ty
      let b ← number env y ty
      return { x := .arith op t (← if k = ' ' then pure .kept else check k s.pos) a b, ty := ty }
    if compares.contains w then
      let [x, y] := xs | throw s!"a comparison at {s.pos}"
      let ty ← common env x y .unk
      let t ← match ty with | .int t => pure t | .bool => pure bool | _ => throw s!"the type of a comparison at {s.pos}"
      let a ← number env x ty
      let b ← number env y ty
      return { x := .cmp (match w with | "<" => .lt | "<=" => .le | ">" => .gt | ">=" => .ge | "=" => .eq | _ => .ne) t a b, ty := .bool }
    if let some f := (← read).fns.get? w then
      if f.params.length != xs.length then throw s!"a call at {s.pos}"
      let as ← (xs.zip f.params).mapM fun (x, _, u) => number env x u
      let said := (← read).claims.get? ('p', s.pos, (← get).copy)
      let c := if f.pre && said != some true then 1 else 0
      let some i := (← read).at'.get? (w, c) | throw s!"a call of {w}, which is not read, at {s.pos}"
      let grow ← if isName f.out then do pure (room (← size f.out s.pos)) else pure 0
      return ← answer (.call i ((← hidden f.heap s.pos) ++ as)) f.out grow f.heap s.pos
    let ts := (← read).types
    if let some (false, [(_, fs, _)]) := shape ts w then
      if fs.length != xs.length then throw s!"the struct at {s.pos}"
      let vs ← (xs.zip fs).mapM fun (x, _, u, o) => return (← field env x u, o)
      return ← build (.name w []) none vs s.pos
    if let some (t, k, fs) ← variant w then
      if fs.length != xs.length then throw s!"the variant at {s.pos}"
      let vs ← (xs.zip fs).mapM fun (x, _, u, o) => return (← field env x u, o)
      return ← build t (some k) vs s.pos
    throw s!"the form {w} at {s.pos}"
end

/-- What the reader has words for, seen from outside of a function: parameters and a result of one word, no errors, no type parameters. -/
def define (types : Std.HashMap String S) (x : S) : Except String Def := do
  let d := if x.head = "publish" then x.kids.getD 1 default else x
  let name := (d.kids.getD 1 default).word
  if d.head != "defn" then throw "not a function"
  if (d.field ":gen").isSome then throw "type parameters"
  if d.expands then throw "it runs in the compiler"
  let eff := ((d.field ":eff").map (·.words)).getD []
  for e in ["dyn"] do if eff.contains e then throw s!"the effect {e}"
  let params := ((d.field ":in").map S.kids).getD [] |>.map fun p => ((p.kids.getD 0 default).word, resolve types (typ' (p.kids.getD 1 default)))
  let out := resolve types (typ' (((d.field ":out").map (·.kids.getD 1 default)).getD default))
  for (p, t) in params do if (word t).isNone then throw s!"the type of the parameter {p}"
  if (word out).isNone && out != .unit then throw "the type of the result"
  return { name, d, params, out, pre := (d.field ":pre").isSome, raises := eff.contains "err" && !eff.contains "never", heap := eff.contains "heap" || eff.contains "alloc" }

def Tab.fn (t : Tab) (f : Def) (c : Nat) : Except String Fun := do
  let env : Vars := f.params.zipIdx.map fun ((n, u), i) => (n, { a := some (.var (i + if f.heap then 2 else 1)), ty := u })
  let grow ← if isName f.out then match lay t.types f.out with | some (n, _) => pure (room n) | none => throw "the layout of the result" else pure 0
  let whole : M (Exp × Unit) := closed do
    let r ← ex env.reverse ((f.d.field ":body").getD default) f.out
    if r.ty == .never then return (r.x, ())
    if r.ty != f.out then throw "the type of the result"
    let v ← take r
    let hs := (← get).hp.toList
    if !isName f.out then return (.ret (v.a.toList ++ hs), ())
    -- the result moves down to where the memory for values was free at the call
    copy (← atomOf v 0) (.var 0) (← size f.out 0) 0
    return (.ret (.var 0 :: hs), ())
  let ((x, _), _) ← (whole.run { n := f.params.length + (if f.heap then 2 else 1), hp := if f.heap then some (.var 1) else none, copy := c, name := f.name, raises := f.raises }).run t
  let more := if f.heap then [u64] else []
  return { params := u64 :: more ++ f.params.filterMap (word ·.2), outs := (word f.out).toList ++ more, body := x, grow, raises := f.raises, heap := f.heap }

end Ki.Code.Read
