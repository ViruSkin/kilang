import Ki.Read
import Ki.Code.Low
/-!
From the text of a program of Ki to `Low`. What is said here of the meaning of a form is taken on trust, like `Low` itself; that the
program passed the checks of types, effects and borrows of kic is taken on trust too. A form that is not here makes the reader refuse the
function: nothing is then said of its code.
-/
namespace Ki.Code.Read
open Ki.Read (S Ty typ base u64 opOf compares Claims)

/-- A function: its parameters, those that take space, and its result. One with type parameters is a function for each choice of types:
`sub` says what they stand for, `name` has them in it, `inst` is the number that kic gives the choice (0: no type parameters). -/
structure Def where
  name : String
  sub : List (String × Ty) := []
  inst : Nat := 0
  d : S
  params : List (String × Ty)
  out : Ty
  pre : Bool
  raises : Bool
  /-- it is told where the memory of regions is free, and tells it after: so of every function, for a region of its own is no effect. Only what frees a value (`drop%`) takes none. -/
  heap : Bool

/-- The number of copy c (1: the one that does not trust `:pre`) in the list of checks. -/
def Def.copy (f : Def) (c : Nat) : Nat := c + 2 * f.inst

/-- n bytes of b at i as a number, the lowest first. -/
def le (b : ByteArray) (i n : Nat) : Nat := (List.range n).foldr (fun j v => v * 256 + ((b[i + j]?).map UInt8.toNat).getD 0) 0

/-- The type written at p as a number (`ty-hash` in kic.ki): its text, a space for each gap that is not before a `)`. -/
partial def tyHash (b : ByteArray) (p : Nat) : Nat :=
  let at' (i : Nat) : Nat := ((b[i]?).map UInt8.toNat).getD 0
  let rec skip (i : Nat) : Nat :=
    if i ≥ b.size then i
    else if at' i = 59 then skip (line i)
    else if at' i ≤ 32 then skip (i + 1) else i
  let rec go (i deep h : Nat) : Nat :=
    let mix (h c : Nat) := (h ^^^ c) * 1099511628211 % 2 ^ 64
    if i ≥ b.size then h else
    let c := at' i; let j := skip i
    if j > i then (if at' j = 41 then go j deep h else go j deep (mix h 32))
    else if c = 41 then (if deep ≤ 1 then mix h c else go (i + 1) (deep - 1) (mix h c))
    else go (i + 1) (if c = 40 then deep + 1 else deep) (mix h c)
  go p 0 14695981039346656037 ||| 1
where line (i : Nat) : Nat := if i ≥ b.size || ((b[i]?).map UInt8.toNat).getD 0 = 10 then i else line (i + 1)

structure Tab where
  types : Std.HashMap String S := {}
  fns : Std.HashMap String Def := {}
  /-- the functions with type parameters, as they are written -/
  gens : Std.HashMap String S := {}
  /-- the place of copy c of a function in the program -/
  at' : Std.HashMap (String × Nat) Nat := {}
  claims : Claims := {}
  /-- the file and where it lies in memory; where strings may lie in the code of the copies of the functions (a guess: it is looked at) -/
  file : ByteArray := .empty
  base : Nat := 0
  /-- the text of the program -/
  text : ByteArray := .empty
  /-- what the program says of itself to `load-fn` (kl-id) -/
  id : Nat := 0
  /-- the numbers of the types, as errors carry them; the addresses of functions with `:pre` as values -/
  nums : Std.HashMap String Nat := {}
  vals : Std.HashMap String Nat := {}
  strs : Std.HashMap (String × Nat) (List Nat) := {}
  /-- the bytes of the frames of the copies of the functions (a guess: it is looked at) -/
  frames : Std.HashMap (String × Nat) Nat := {}
  /-- the machine is AArch64 or RISC-V -/
  arm : Bool := false
  rv : Bool := false
  /-- where in the text a `grow!` is of an array on the heap -/
  heaps : List Nat := []
  /-- the arrays in fields of structs whose addresses a function keeps from its beginning on (lines E): where the name of the parameter stands, in this copy, and the number of the field;
  and where the address is not read again (lines K) -/
  held : Std.HashMap (Nat × Nat) (List Nat) := {}
  keep' : Std.HashSet (Nat × Nat) := {}
  /-- the fields of structs of which some function keeps an address so: nothing may replace the array there (`still`) -/
  fixed : Std.HashSet (String × String) := {}
  /-- the variables that `kic` frees when an error leaves the form that begins here, in this copy of a function: the name, and how many with
  this name were made after it; the last made first -/
  cleans : Std.HashMap (Nat × Nat) (List (String × Nat)) := {}
  /-- the types of a name that only a later place tells, in this copy of a function: those that the type parameters of a function stand for, or
  the type of a variant (a guess: what is made with it is looked at as any other) -/
  told' : Std.HashMap (Nat × Nat) (List Ty) := {}

/-- A value: its word (`none`: it takes no space) and its type. -/
structure Val where
  a : Option Atom
  ty : Ty
  deriving Inhabited

structure St where
  n : Nat
  copy : Nat
  name : String := ""
  /-- what the type parameters of the function stand for -/
  sub : List (String × Ty) := []
  /-- the string read last lies here; they lie in the order of the text -/
  last : Nat := 0
  /-- the types of the variables of the loop around -/
  loop : List Ty := []
  /-- where the memory for values of structs and enums is free, now and where the loop around began -/
  cur : Atom := .var 0
  /-- the address of a struct, the number of bytes before a field of it, the address of the array there, read at the beginning (`Tab.held`) -/
  kept : List ((Atom × String) × Atom) := []
  /-- of the forms around: what is freed when an error leaves them (`Tab.cleans`) -/
  lost : List (Nat × List Val) := []
  base : Atom := .var 0
  /-- where the memory of regions is free, if the function takes any -/
  hp : Option Atom := none
  /-- does an error that is not caught here go on? -/
  raises : Bool := false
  binds : Array Exp := #[]
  heaps : List Nat := []
  /-- the types found so far, by where the form stands: a form in forms is not read again for each of them -/
  known' : Std.HashMap Nat Ty := {}

abbrev M := StateT St (ReaderT Tab (Except String))

abbrev Vars := List (String × Val)

def bool : IntTy := ⟨0, false⟩

/-- Numbers with a point of 64, 32 and 16 bits. The reader of the text does not tell the narrow ones apart: here they have names of their own. -/
def f64 : Ty := .float
def f32 : Ty := .name "float32" []
def f16 : Ty := .name "float16" []

/-- The type of the word of a value; `none` for what is not one word. -/
def word : Ty → Option IntTy
  | .int t => some t
  | .bool => some bool
  | .ref _ | .own _ => some u64
  | .float => some u64
  | .name "float32" _ => some ⟨31, false⟩
  | .name "float16" _ => some ⟨15, false⟩
  -- a struct or an enum: its address
  | .name _ _ | .fn .. => some u64
  | _ => none

/-- What an expression gives: its value, if that takes space; then, if `ar`, where the memory for values is free after it (else it is
where it was). A form that has ways of its own (`if`, `match`, a loop) says it always. -/
structure R where
  x : Exp
  ty : Ty
  ar : Bool := false

/-- Is it a struct or an enum? (Not of oom, which says nothing: a word.) -/
def isName : Ty → Bool | .name "float32" _ | .name "float16" _ | .name "oom" _ => false | .name _ _ => true | _ => false

/-- A type of functions: whether they have `:pre` and may raise errors is kept beside the result. -/
def fnTy (ps : List Ty) (out : Ty) (pre raises heap : Bool) : Ty :=
  .fn ps (.name (if pre then "pre" else "") [out, if raises then .unit else .never, if heap then .unit else .never])

/-- The names f32 and f16 are those of the types of this reader. -/
partial def narrow : S → S
  | .a "f32" p => .a "float32" p
  | .a "f16" p => .a "float16" p
  | .l xs p => .l (xs.map narrow) p
  | s => s

/-- A type as it is written. -/
partial def typ' (s : S) : Ty :=
  let s := narrow s
  match s with
  | .l (.a "->" _ :: r) _ =>
    match typ s with
    | .fn ps out =>
      let eff (n : String) := (r.takeWhile fun x => !x.word.startsWith ":").getLast?.any fun e => e.words.contains n
      fnTy ps out (r.any (·.word = ":pre")) (eff "err" && !eff "never") true
    | t => t
  | _ => typ s

/-- The names of the type parameters of a definition. -/
def genNames (d : S) : List String := ((d.field ":gen").map fun g => g.kids.map fun x => (x.kids.headD default).word).getD []

/-- The names of types that are other names (`:body` no struct and no enum) are gone, and type parameters are what `sub` says; what is
not known is `unk`. -/
partial def resolve (types : Std.HashMap String S) (sub : List (String × Ty) := []) : Ty → Ty
  -- a string is an array of bytes
  | .str => .arr (.int ⟨7, false⟩)
  | .ref t => .ref (resolve types sub t)
  | .arr t => .arr (resolve types sub t)
  | .own t => .own (resolve types sub t)
  | .fn ps (.name w [o, e, h]) => .fn (ps.map (resolve types sub)) (.name w [resolve types sub o, e, h])
  | .name n as => match if as.isEmpty then sub.lookup n else none with
    | some t => t
    | none => if n = "float32" || n = "float16" || n = "oom" then .name n [] else match types.get? n with
      | none => .unk
      | some d => match d.field ":body" with
        | some b =>
          let gs := genNames d
          -- regions come before the types, and say nothing here
          let as := (as.drop (as.length - gs.length)).map (resolve types sub)
          if b.head = "struct" || b.head = "enum" then .name n as
          else if as.length = gs.length then resolve types (gs.zip as) (typ' b) else .unk
        | none => .unk
  | t => t

/-- Is all of the type known? While the types that type parameters stand for are looked for, such a parameter is `poly`. -/
partial def known : Ty → Bool
  | .unk | .poly _ => false
  | .ref t | .arr t | .own t => known t
  | .name _ as => as.all known
  | .fn ps o => ps.all known && known o
  | _ => true

/-- What the type parameters in the first type must be for it to be the second. -/
partial def meet : Ty → Ty → List (String × Ty) → List (String × Ty)
  | .poly a, t, m => if known t && t != .never && (m.lookup a).isNone then (a, t) :: m else m
  | .ref t, .ref u, m | .arr t, .arr u, m | .own t, .own u, m => meet t u m
  | .name n as, .name k bs, m => if n = k then (as.zip bs).foldl (fun m (a, b) => meet a b m) m else m
  | .fn ps (.name _ (o :: _)), .fn qs (.name _ (u :: _)), m => meet o u ((ps.zip qs).foldl (fun m (a, b) => meet a b m) m)
  | _, _, m => m

/-- The type with what is known of the type parameters. -/
partial def put' (m : List (String × Ty)) : Ty → Ty
  | .poly a => (m.lookup a).getD .unk
  | .ref t => .ref (put' m t)
  | .arr t => .arr (put' m t)
  | .own t => .own (put' m t)
  | .name n as => .name n (as.map (put' m))
  | .fn ps o => .fn (ps.map (put' m)) (put' m o)
  | t => t

/-- The name of a function with type parameters for these types. -/
def instName (n : String) (ts : List Ty) : String := n ++ toString (repr ts)

/-- Is it an enum? Its variants (a struct has one, of its own name) with the names and types of their fields. -/
def parts (types : Std.HashMap String S) (n : String) (as : List Ty) : Option (Bool × List (String × List (String × Ty))) := do
  let d ← types.get? n
  let gs := genNames d
  if gs.length != as.length then none
  let ty (s : S) := resolve types (gs.zip as) (typ' s)
  match ← d.field ":body" with
  | .l (.a "struct" _ :: fs) _ => return (false, [(n, fs.map fun f => ((f.kids.getD 0 default).word, ty (f.kids.getD 1 default)))])
  | .l (.a "enum" _ :: vs) _ => return (true, vs.map fun v => ((v.kids.getD 0 default).word, (v.kids.drop 1).map fun u => ("", ty u)))
  | _ => none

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
  modify fun t => { s with last := t.last, heaps := t.heaps, known' := t.known' }
  return (bs.foldr .bind x, t)

/-- Is this the number d, written out: d or (the T d)? -/
def digit (d : String) : S → Bool
  | .a w _ => w == d
  | .l [.a "the" _, _, .a w _] _ => w == d
  | _ => false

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
  | .float => some (8, 8)
  | .name "float32" _ => some (4, 4)
  | .name "float16" _ => some (2, 2)
  | .name "oom" _ => some (8, 8)
  | .ref _ | .arr _ | .own _ | .fn .. => some (8, 8)
  | .name n as => do
    let (en, vs) ← shape types n as
    let al := vs.foldl (fun m (_, _, _, a) => max m a) (if en then 4 else 1)
    let e := vs.foldl (fun m (_, _, e, a) => max m (up e a)) (if en then 4 else 0)
    return (max 1 (up e al), al)
  | _ => none

/-- As `parts`, with the places of the fields, where they end, their alignment. -/
partial def shape (types : Std.HashMap String S) (n : String) (as : List Ty) : Option (Bool × List (String × List (String × Ty × Nat) × Nat × Nat)) := do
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
  let (en, vs) ← parts types n as
  let al ← if en then vs.foldlM (fun m (_, us) => return max m (← run 0 us).2.2) 4 else pure 0
  return (en, ← vs.mapM fun (n, us) => return (n, ← run (if en then up 4 al else 0) us))
end

/-- Must a value of it be used exactly once? Then it is not copied where it is read. -/
partial def once (types : Std.HashMap String S) : Ty → Bool
  | .own _ | .arr _ => true
  | .name n as => ((types.get? n).bind (·.field ":univ")).any (·.word != "val") || match shape types n as with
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

/-- Do these bytes lie at the address a of the file, after the number n? -/
def Tab.holds (t : Tab) (a n : Nat) (bs : List UInt8) : Bool :=
  let byte (i : Nat) : Option UInt8 := if a < t.base then none else t.file[a - t.base + i]?
  (List.range 8).all (fun i => byte i == some (UInt8.ofNat (n / 256 ^ i % 256))) && bs.zipIdx.all fun (b, i) => byte (8 + i) == some b

/-- An array of n elements that lies in the file with these bytes: its address. -/
def written (n : Nat) (bs : List UInt8) (p : Nat) : M Atom := do
  let s ← get
  let t ← read
  let some a := ((t.strs.getD (s.name, s.copy) []).find? fun a => s.last < a && t.holds a n bs) | throw s!"where the string at {p} lies"
  set { s with last := a }
  return .lit (BitVec.ofNat 64 a)

/-- A string is the address of an array of bytes that lies in the file. -/
def string (w : String) (p : Nat) : M Atom := do
  let some bs := unquote w | throw s!"the string at {p}"
  written bs.length bs p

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

/-- n bytes from a to b, by 8, then by 4, 2, 1; more than 2032 in a loop, by 8 if n allows it, else by 4, else by 1. -/
def copy (a b : Atom) (n : Nat) (p : Nat) : M Unit := do
  if n > 2032 then
    if n > 16777200 then throw s!"a copy of {n} bytes at {p}"
    let k := if n % 8 = 0 then 8 else if n % 4 = 0 then 4 else 1
    let t : IntTy := ⟨8 * k - 1, false⟩
    let i := (← get).n
    modify fun s => { s with n := i + 1 }
    let (x, _) ← closed do
      let v ← push (.load t (← push (.arith .wadd u64 .kept a (.var i))))
      run (.store t (← push (.arith .wadd u64 .kept b (.var i))) v)
      let j ← plus (.var i) k
      return (.ite (← push (.cmp .lt u64 j (lit n))) (.recur [j]) (.ret []), ())
    modify fun s => { s with n := i }
    run (.loop [u64] [lit 0] x)
    return
  let mut o := 0
  while o < n do
    let k := if n - o ≥ 8 then 8 else if n - o ≥ 4 then 4 else if n - o ≥ 2 then 2 else 1
    let t : IntTy := ⟨8 * k - 1, false⟩
    let v ← push (.load t (← plus a o))
    run (.store t (← plus b o) v)
    o := o + k

/-- What is read from where it is kept: a struct or an enum gets a copy of its own. -/
def fresh (a : Atom) (t : Ty) (p : Nat) : M Atom := do
  if !isName t || t == .name "oom" [] || once (← read).types t then return a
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

/-- `T` or `T.v`: the name of the type and whether it is a struct. -/
def maker (types : Std.HashMap String S) (w : String) : Option (String × Bool) :=
  let body (t : String) := ((types.get? t).bind (·.field ":body")).map S.head
  match w.splitOn "." with
  | [t] => if body t = some "struct" then some (t, true) else none
  | [t, v] => if body t = some "enum" && (((types.get? t).bind (·.field ":body")).map fun b => (b.kids.drop 1).any fun x => (x.kids.headD default).word = v) = some true then some (t, false) else none
  | _ => none

/-- `T` or `T.v` where the type has these arguments: the number of the variant, its fields. -/
def variant (w : String) (as : List Ty) : M (Option (Option Nat × List (String × Ty × Nat))) := do
  match w.splitOn ".", shape (← read).types ((w.splitOn ".").headD "") as with
  | [_], some (false, [(_, fs, _)]) => return some (none, fs)
  | [_, v], some (true, vs) =>
    let some i := vs.findIdx? (·.1 = v) | return none
    return some (some i, (vs.getD i default).2.1)
  | _, _ => return none

def tyM (s : S) : M Ty := do return resolve (← read).types (← get).sub (typ' s)

/-- The number that an error of type t carries. -/
def tag (t : Ty) (p : Nat) : M Nat := do
  if let .int i := t then
    -- the numbers of the types of the language (err-bit in kic.ki)
    let some k := [(⟨63, false⟩, 48), (⟨7, false⟩, 49), (⟨63, true⟩, 50), (⟨7, true⟩, 51), (⟨15, true⟩, 52), (⟨31, true⟩, 53), (⟨15, false⟩, 54), (⟨31, false⟩, 55)].lookup i
      | throw s!"an error of a type of the language at {p}"
    return k
  if t == .bool then return 56
  if t == .float then return 57
  if let .name "float32" _ := t then return 58
  let .name n _ := t | throw s!"an error that is no declared type at {p}"
  if n = "oom" then return 1000000001
  let some i := (← read).nums.get? n | throw s!"the number of a type at {p}"
  return if i < 48 then i else i + 64

/-- The type of a function with type parameters, which are `poly` in it. -/
def polyTy (types : Std.HashMap String S) (d : S) : List Ty × Ty :=
  let ty (s : S) := resolve types ((genNames d).map fun a => (a, .poly a)) (typ' s)
  ((((d.field ":in").map S.kids).getD []).map fun p => ty (p.kids.getD 1 default), ty (((d.field ":out").map (·.kids.getD 1 default)).getD default))

/-- The function that w names, for these types if it has type parameters. -/
def inst (w : String) (m : List (String × Ty)) (p : Nat) : M Def := do
  let some d := (← read).gens.get? w | throw s!"the function {w} at {p}"
  let some ts := (genNames d).mapM fun a => m.lookup a | throw s!"the types for {w} at {p}"
  let some f := (← read).fns.get? (instName w ts) | throw s!"a call of {w}, which is not read, at {p}"
  return f

/-- A function as a value: the address of its code, or of what stands for it. -/
def fnVal (f : Def) (want : Ty) (p : Nat) : M Val := do
  let t := fnTy (f.params.map (·.2)) f.out f.pre f.raises f.heap
  if want != t && want != .unk then throw s!"the function {f.name} as a value of another type at {p}"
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

/-- The region of what an expression refers to, if that is plain to see: its name, or nothing for what is made before; `bs`: the names given
since, each with its region. -/
partial def rgnOf (bs : List (String × Option String)) : S → Option String
  | .a w _ => (bs.lookup w).getD (some "")
  | .l (.a h _ :: xs) _ =>
    if h = "new" || h = "new-arr" || h = "map-file" then xs.head?.map S.word
    else if h = "." then xs.head?.bind (rgnOf bs)
    else if h = "the" || h = "do" then xs.getLast?.bind (rgnOf bs)
    else if h = "if" then xs[1]?.bind (rgnOf bs)
    else none
  | _ => none

/-- Does the text take memory of a region that begins outside of it, itself or in what it calls? `rs`: the regions that begin in it. -/
partial def outside (t : Tab) (rs : List String) (bs : List (String × Option String)) (s : S) : Bool :=
  let all (bs : List (String × Option String)) (xs : List S) := xs.any (outside t rs bs)
  match s with
  | .a _ _ => false
  | .l (.a "region" _ :: r :: xs) _ => xs.any (outside t (r.word :: rs) bs)
  | .l [.a "box" _, .l [.a "new-arr" _, n, e] _] _ => all bs [n, e]
  | .l [.a "let" _, .l vs _, b] _ | .l (.a "loop" _ :: .l vs _ :: b :: _) _ =>
    let (bs', any) := vs.foldl (fun (bs, any) v => match v with | .l [.a n _, e] _ => ((n, rgnOf bs e) :: bs, any || outside t rs bs e) | _ => (bs, any)) (bs, false)
    any || all bs' (b :: (if s.head = "loop" then s.kids.drop 3 else []))
  | .l (.a "match" _ :: e :: arms) _ =>
    let r := rgnOf bs e
    outside t rs bs e || arms.any fun a => all ((((a.kids.headD default).words).map (·, r)) ++ bs) (a.kids.drop 1)
  | .l [.a h _, p, .a b _, e] _ =>
    if h = "borrow" || h = "borrow!" then outside t rs ((b, rgnOf bs p) :: bs) e else call t rs bs s
  | _ => call t rs bs s
where
  call (t : Tab) (rs : List String) (bs : List (String × Option String)) (s : S) : Bool :=
    let out (r : Option String) : Bool := match r with | some r => !rs.contains r | none => false
    let xs := s.kids.drop 1
    let f := match s.kids.headD default with | .l (.a "rgn" _ :: f :: _) _ => f.word | h => h.word
    let here := if f = "new" || f = "new-arr" || f = "map-file" then out (xs.head?.map S.word) else if f = "grow!" then !t.heaps.contains s.pos && out (xs.head?.bind (rgnOf bs)) else
      match ((t.fns.get? f).map (·.d)).orElse fun _ => t.gens.get? f with
      | none => false
      | some d =>
        let as := (((d.field ":eff").map S.kids).getD []).filterMap fun e => if e.head = "alloc" then some ((e.kids.drop 1).map S.word) else none
        let ps := ((d.field ":in").map S.kids).getD []
        -- the regions that are named, ((rgn f g) x)
        let gs := match s.kids.headD default with | .l (.a "rgn" _ :: _ :: gs) _ => ((((d.field ":rgn").map S.kids).getD []).map S.word).zip (gs.map S.word) | _ => []
        as.flatten.any fun a => out (gs.lookup a) || (xs.zip ps).any fun (x, p) => (p.kids.getD 1 default).words.contains a && out (rgnOf bs x)
    here || xs.any (outside t rs bs)

def atomOf (v : Val) (p : Nat) : M Atom := match v.a with | some a => return a | none => throw s!"no value at {p}"

/-- The bits of the f64 next to the number m / 10^e, of two at the same distance the even one. -/
def f64Bits (m e : Nat) : Option Nat := do
  if m = 0 then return 0
  let d := 10 ^ e
  -- 2^k ≤ m / d < 2^(k+1)
  let k0 : Int := (m.log2 : Int) - d.log2
  let below (k : Int) : Bool := if k ≥ 0 then m < d * 2 ^ k.toNat else m * 2 ^ (-k).toNat < d
  let k := if below k0 then k0 - 1 else k0
  if k > 1023 then none
  -- in units of 2^u: 53 bits, less for the smallest numbers
  let u := max (k - 52) (-1074)
  let (a, b) := if u ≥ 0 then (m, d * 2 ^ u.toNat) else (m * 2 ^ (-u).toNat, d)
  let q := a / b
  let x := 2 * (a % b)
  let q := if x > b || x = b && q % 2 = 1 then q + 1 else q
  -- the exponent and the 52 bits after the first; a carry goes from these to that
  let r := if k < -1022 then q else (k + 1022).toNat * 2 ^ 52 + q
  if r ≥ 2047 * 2 ^ 52 then none else return r

/-- The bits of the f64 that is written so: digits, a point, digits, an exponent (e, with a sign or without). -/
def floatBits (w : String) : Option Nat := do
  let neg := w.startsWith "-"
  let w := (if neg then w.drop 1 else w.drop 0).toString
  let (x, e) ← (match (w.replace "E" "e").splitOn "e" with
    | [x] => some (x, 0)
    | [x, e] => ((if e.startsWith "+" then (e.drop 1).toString else e).toInt?).map fun e => (x, e)
    | _ => none : Option (String × Int))
  let (m, f) ← (match x.splitOn "." with
    | [a] => a.toNat?.map fun m => (m, 0)
    | [a, b] => (a ++ b).toNat?.map fun m => (m, b.length)
    | _ => none : Option (Nat × Nat))
  if e.natAbs > 5000 then none
  let e := e - f
  let r ← if e ≥ 0 then f64Bits (m * 10 ^ e.toNat) 0 else f64Bits m (-e).toNat
  return if neg then r + 2 ^ 63 else r

/-- The piece of code that the program has by this name (`ops`), for the machine that it is written for. -/
def floatOp (w : String) (as : List Atom) (p : Nat) : M Exp := do
  let arm := (← read).arm
  if !arm then if let some k := ["os-spawn", "os-clock", "os-exec", "f64-to-f32"].findIdx? (· = w) then return .piece k as
  let w := if (← read).rv then "rv " ++ w else if arm then "arm " ++ w else w
  let some k := ops.findIdx? (·.name = w) | throw s!"the operation {w} at {p}"
  return .piece (k + 4) as

/-- Where the arguments of the program lie: how many there are, then the address of each. -/
def argsAt : M Atom := do push (if (← read).arm then .args else .load u64 (lit 0x800000))

/-- The end of the names of the operations in `floats` for the type. -/
def floatName : Ty → Option String | .float => some "f64" | .name "float32" _ => some "f32" | _ => none

/-- The bytes of the cell for a value of n bytes, and where the list of the free ones is (`box-size`, `box-list` in kic.ki). -/
def cell (n : Nat) : Nat × Nat :=
  let r := room n
  if r ≤ 1024 then (r, 144 + r / 2) else
    let k := (List.range 14).find? (fun k => r ≤ 2048 * 2 ^ k) |>.getD 13
    (2048 * 2 ^ k, 664 + 8 * k)

/-- A struct or an enum in bytes of its own, whatever it is. -/
def copied (a : Atom) (t : Ty) (p : Nat) : M Atom := do
  if !isName t then return a
  let n ← size t p
  let b ← alloc n
  copy a b n p
  return b

/-- The bytes of an element of an array on the heap. -/
def el (t : Ty) (p : Nat) : M Nat := do return max 1 (← size t p)

/-- What lies at a, taken from there: a struct in bytes of its own. -/
def held (a : Atom) (t : Ty) (p : Nat) : M Atom := do
  if isName t then copied a t p else
    let some w := word t | throw s!"the type of what is read at {p}"
    push (.load w a)

/-- The function that `kic` adds to free a value of the declared type n, with the types it is made from. -/
def dropFn (n : String) (as : List Ty) (p : Nat) : M (Option Def) := do
  let w := "drop%" ++ n
  if let some d := (← read).gens.get? w then return some (← inst w ((genNames d).zip as) p)
  return (← read).fns.get? w

/-- A value is given back to the heap with all it holds (`emit-drop` in kic.ki). -/
partial def dropOf (v : Val) (p : Nat) : M Unit := do
  let some a := v.a | return ()
  match v.ty with
  | .own (.arr u) =>
    if once (← read).types u then
      let some d := (← read).gens.get? "dropa%" | throw s!"an array of values of the heap is freed at {p}"
      let f ← inst "dropa%" ((genNames d).zip [u]) p
      let some i := (← read).at'.get? (f.name, 0) | throw s!"a call of {f.name}, which is not read, at {p}"
      let _ ← take (← answer (.call i [(← get).cur, a]) .unit 0 false p)
    else let _ ← push (← floatOp "arr-free" [a, lit (← el u p)] p)
  | .own t =>
    let more ← match t with | .own _ => pure true | .name n as => return ← next a t (← dropFn n as p).isSome | _ => pure false
    next a t more
  | .name n as =>
    let some f ← dropFn n as p | return ()
    let some i := (← read).at'.get? (f.name, 0) | throw s!"a call of {f.name}, which is not read, at {p}"
    let _ ← take (← answer (.call i [(← get).cur, a]) .unit 0 false p)
  | _ => return ()
where
  next (a : Atom) (t : Ty) (more : Bool) : M Unit := do
    let x ← if more then some <$> held a t p else pure none
    let _ ← push (← floatOp "box-give" [a, lit (cell (← size t p)).2] p)
    if let some x := x then dropOf { a := some x, ty := t } p

/-- The error whose two words are at a goes on: what is free of the two memories is told with it. -/
def raised (a : Atom) (p : Nat) : M Exp := do
  let some h := (← get).hp | throw s!"where the memory of regions is free after an error, at {p}"
  return .raise a (← get).cur h

/-- An error leaves the form at p: the variables that are lost then are freed, the last made first. -/
def cleanup (p : Nat) : M Unit := do for v in ((← get).lost.lookup p).getD [] do dropOf v p

/-- What may end with an error, of the form at p: then `cleanup` is done, and the error goes on. -/
def mayFail (p : Nat) (m : M R) : M R := do
  if (((← get).lost.lookup p).getD []).isEmpty then return ← m
  let s0 ← get
  let (x, t) ← scope m
  let (y, _) ← closed do
    modify fun s => { s with n := s0.n + 3, cur := .var (s0.n + 1), hp := s0.hp.map fun _ => .var (s0.n + 2) }
    cleanup p
    return (← raised (.var s0.n) p, ())
  return { x := .try x y, ty := t, ar := true }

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
    cleanup p
    return (← raised a p, ())
  run (.ite c x (.ret []))
  return h

/-- What the form gives is what this part of it gives. -/
partial def ending : S → S
  | .l (.a w p :: xs) q => if ["do", "let", "region", "borrow", "borrow!"].contains w then ending (xs.getLastD default) else .l (.a w p :: xs) q
  | s => s

/-- Is the form a number, not 0, as it is written? -/
partial def writtenOut : S → Bool
  | .a w _ => (w.toInt?.map (· != 0)).getD false
  | .l [.a "the" _, _, e] _ => writtenOut e
  | _ => false

/-- A new array of n elements v in the memory of regions: its address. `full`: no new pages are taken
from the system for zeros: for `grow!`, and where the value is written out and is not 0. -/
def newArr (n : Atom) (v : Val) (p₀ : Nat) (full : Bool := false) : M Atom := do
  let some x := v.a | throw s!"the elements at {p₀}"
  let z ← size v.ty p₀
  let h ← heapFor n z p₀
  run (.store u64 h n)
  let q ← plus h 8
  -- count elements from p on: where they end
  let fill (count p x : Atom) : M Atom := do
    let m := (← get).n
    let (b, _) ← closed do
      modify fun s => { s with n := m + 2 }
      let (one, _) ← closed do
        put (.var (m + 1)) x v.ty p₀
        let p ← plus (.var (m + 1)) z
        let c ← push (.arith .wsub u64 .kept (.var m) (lit 1))
        return (.recur [c, p], ())
      return (.ite (.var m) one (.ret [.var (m + 1)]), ())
    push (.loop [u64, u64] [count, p] b)
  let fast := !full && (v.ty == .int u64 || v.ty == .int ⟨7, false⟩)
  let (n, p, x) ← if !fast then pure (n, q, x) else do
    -- many zeros: new pages from the system, and the ends by hand
    let sh (o : Op) (a : Atom) (k : Nat) : M Atom := if k = 0 then pure a else push (.arith o u64 .kept a (lit k))
    let page (a : Atom) := do sh .shl (← sh .shr (← sh .shl (← sh .shr a 12) 12) 12) 12
    let (k, big) := if z = 1 then (0, 18) else (3, 15)
    let c ← sh .shr n big
    -- the value too: where it is 0 the machine knows so
    let m := (← get).n
    run (.ite x (.ret [lit 0, x]) (.ret [c, lit 0]))
    modify fun s => { s with n := m + 2 }
    let c := Atom.var m
    let x := Atom.var (m + 1)
    let (some', _) ← closed do
      let a ← page (← plus q 4095)
      let b ← page (← push (.arith .wadd u64 .kept q (← sh .shl n k)))
      let size ← push (.arith .wsub u64 .kept b a)
      let w ← push (.sys 9 a size (lit 0) (lit 0))
      let _ ← push (.sys 28 a size (lit 16) (lit 0))
      let d ← push (.arith .wsub u64 .kept w a)
      let n ← push (.load u64 h)
      let (y, _) ← closed do
        let _ ← fill (← sh .shr (← push (.arith .wsub u64 .kept a q)) k) q (lit 0)
        let e ← push (.arith .wadd u64 .kept q (← sh .shl n k))
        return (.ret [← sh .shr (← push (.arith .wsub u64 .kept e b)) k, b, lit 0], ())
      return (.ite d (.ret [n, q, lit 0]) y, ())
    run (.ite c some' (.ret [n, q, x]))
    let m := (← get).n
    modify fun s => { s with n := m + 3 }
    pure (.var m, .var (m + 1), .var (m + 2))
  let p ← fill n p x
  let p ← push (.arith .band u64 .kept (← plus p 15) (lit (-16)))
  modify fun s => { s with hp := some p }
  return h

/-- Does the form end in a `raise`? -/
partial def raising : S → Bool
  | .l (.a "raise" _ :: _) _ => true
  | .l (.a "the" _ :: _ :: b :: _) _ => raising b
  | .l (.a "let" _ :: _ :: b :: r) _ => raising ((b :: r).getLastD b)
  | .l (.a "do" _ :: b :: r) _ => raising ((b :: r).getLastD b)
  | .l (.a "borrow" _ :: _ :: _ :: b :: r) _ => raising ((b :: r).getLastD b)
  | .l (.a "borrow!" _ :: _ :: _ :: b :: r) _ => raising ((b :: r).getLastD b)
  | _ => false
/-- The type that a form says it has: `(the T e)`, also as the last form of what is around it. (Who asks compares it with that of the value.) -/
partial def said : S → Option S
  | .l [.a "the" _, _, .l (.a "raise" _ :: _) _] _ => none
  | .l [.a "the" _, u, _] _ => some u
  | .l (.a "let" _ :: _ :: b :: r) _ => said ((b :: r).getLastD b)
  | .l (.a "do" _ :: b :: r) _ => said ((b :: r).getLastD b)
  | .l (.a "borrow" _ :: _ :: _ :: b :: r) _ => said ((b :: r).getLastD b)
  | .l (.a "borrow!" _ :: _ :: _ :: b :: r) _ => said ((b :: r).getLastD b)
  | _ => none

mutual
partial def value (env : Vars) (s : S) (want : Ty) : M Val := do
  if let .a w _ := s then
    if let some v := env.lookup w then
      match v.a with | some a => return { v with a := some (← fresh a v.ty s.pos) } | none => return v
    if w = "true" then return { a := some (.lit 1), ty := .bool }
    if w = "false" then return { a := some (.lit 0), ty := .bool }
    if w.startsWith "\"" then return { a := some (← string w s.pos), ty := .ref (.arr (.int ⟨7, false⟩)) }
    if let some f := (← read).fns.get? w then return ← fnVal f want s.pos
    if let some d := (← read).gens.get? w then
      let (ps, o) := polyTy (← read).types d
      let m := match want, (← read).told'.get? (s.pos, (← get).copy) with
        | .unk, some ts => (genNames d).zip ts
        | _, _ => meet (.fn ps (.name "" [o])) want []
      return ← fnVal (← inst w m s.pos) want s.pos
    if let some n := w.toInt? then
      if floatName want |>.isSome then return ← real w want s.pos
      let .int t := want | throw s!"the type of {w} at {s.pos}"
      if t.has n then return { a := some (lit n), ty := want } else throw s!"the number at {s.pos}"
    if Ki.Read.isFloat w then return ← real w want s.pos
  take (← ex env s want)

/-- A number with a point as it is written. -/
partial def real (w : String) (want : Ty) (p : Nat) : M Val := do
  let some b := floatBits w | throw s!"the number at {p}"
  let b : Atom := .lit (BitVec.ofNat 64 b)
  match floatName want with
  | some "f64" => return { a := some b, ty := want }
  -- written as an f64, made an f32 when the program runs
  | some _ => return { a := some (← push (← floatOp "f64-to-f32" [b] p)), ty := want }
  | none => throw s!"the type of {w} at {p}"

partial def tyOf (env : Vars) (s : S) : M Ty := do
  if let some u := said s then return ← tyM u
  let p := s.pos
  if let some t := (← get).known'.get? p then return t
  let st ← get
  let (t, k) ← tyIn env s st
  set { st with known' := if p = 0 then k else k.insert p t }
  return t

partial def tyIn (env : Vars) (s : S) (st : St) : M (Ty × Std.HashMap Nat Ty) := do
  try
    let v ← value env s .unk
    return (v.ty, (← get).known')
  catch _ => return (.unk, st.known')

/-- What the type parameters of a call or of a value made here are: `out` must be the type asked for, if there is one; then the arguments
tell, from the first on. -/
partial def told (env : Vars) (xs : List (S × Ty)) (out want : Ty) : M (List (String × Ty)) := do
  let mut m := if known want then meet out want [] else []
  for (x, t) in xs do
    if !known (put' m t) then
      let u ← tyOf env x
      -- a field that is an array takes a reference to one
      m := match t, u with | .arr _, .ref v => meet t v m | _, _ => meet t u m
  return m

/-- Operands from the first on. One that must be used exactly once waits for those after it as a variable `%`: it is freed when one of them
raises an error (`hold-arg` in kic.ki). -/
partial def inTurn {α : Type} (env : Vars) (ps : List (S × Ty)) (f : Vars → S → Ty → M α) (v : α → Option Atom) : M (List α) := do
  match ps with
  | [] => return []
  | [(x, u)] => return [← f env x u]
  | (x, u) :: r =>
    let a ← f env x u
    let env := if once (← read).types u then ("%", { a := v a, ty := u }) :: env else env
    return a :: (← inTurn env r f v)

/-- A struct or a variant is made: w names it. -/
partial def make (env : Vars) (w t : String) (xs : List S) (want : Ty) (p : Nat) : M R := do
  let types := (← read).types
  let gs := genNames ((types.get? t).getD default)
  let as ← if gs.isEmpty then pure [] else do
    let some (_, vs) := parts types t (gs.map .poly) | throw s!"the layout of {t} at {p}"
    let some fs := vs.lookup ((w.splitOn ".").getLastD "") | throw s!"the layout of {t} at {p}"
    let m ← told env (xs.zip (fs.map (·.2))) (.name t (gs.map .poly)) want
    let some as := gs.mapM fun a => m.lookup a | throw s!"the types for {w} at {p}"
    pure as
  let some (k, fs) ← variant w as | throw s!"the layout of {t} at {p}"
  if fs.length != xs.length then throw s!"the fields of {w} at {p}"
  let vs := (← inTurn env (xs.zip (fs.map fun (_, u, _) => u)) field (·.a)).zip (fs.map fun (_, _, o) => o)
  build (.name t as) k vs p

partial def common (env : Vars) (x y : S) (want : Ty) : M Ty := do
  if want != .unk then return want
  match ← tyOf env x with
  | .unk | .never => tyOf env y
  | t => return t

/-- Both operands of an operation on numbers with a point, and what its name in `floats` ends with: a number written out has no effect, and
where it is the first operand and the second gives it its type, it comes after that. -/
partial def reals (env : Vars) (x y : S) (t : Ty) (last : Bool) : M (List Atom × String) := do
  if last && Ki.Read.isFloat x.word then
    let b ← number env y t
    return ([← number env x t, b], "-lit")
  let a ← number env x t
  return ([a, ← number env y t], "")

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

/-- A place whose value is replaced: a field that is an (own T), or what a reference leads to. -/
partial def own (env : Vars) (s : S) : M (Atom × Ty) := do
  if let .l [.a "." _, c, f] p := s then
    let (a, u) ← fieldAt env c f p
    match u with
    | .ref _ | .arr _ | .fn .. => throw s!"the place at {p}"
    | _ => return (a, u)
  ref env s

/-- The array on the heap to which the word at q leads gets n elements of type e if it has fewer, the new ones x. -/
partial def grown (env : Vars) (q : Atom) (e : Ty) (n x : S) (p : Nat) : M Unit := do
  modify fun s => { s with heaps := p :: s.heaps }
  let n ← number env n (.int u64)
  let v ← value env x e
  if v.ty != e then throw s!"the elements at {p}"
  let z ← el e p
  let r ← push (← floatOp "arr-grow" [q, n, lit z] p)
  let (y, _) ← closed do
    let i ← op .wsub r (lit 1)
    let o ← op .wmul i (lit z)
    let a ← push (.load u64 q)
    let b ← plus (← op .wadd a o) 8
    if let some x := v.a then put b x e p
    let _ ← push (← floatOp "arr-fill" [← push (.load u64 q), i, lit z] p)
    return (.ret [], ())
  run (.ite r y (.ret []))

/-- The program stops unless a is not 0. -/
partial def must (a : Atom) : M Unit := run (.ite a (.ret []) .halt)

/-- It stops unless the n elements from o on lie within the len there are. -/
partial def inside (o n len : Atom) : M Unit := do
  must (← push (.cmp .le u64 n len))
  must (← push (.cmp .le u64 o (← push (.arith .wsub u64 .kept len n))))

/-- The address of element o, of z bytes, less 8. -/
partial def before (a o : Atom) (z : Nat) : M Atom := do
  let o ← push (.arith .wmul u64 .kept o (lit z))
  push (.arith .wadd u64 .kept a o)

/-- The address of the element o bytes after the first. -/
partial def from1 (a o : Atom) : M Atom := do plus (← op .wadd a o) 8

/-- The address of element o, of 2^z bytes. -/
partial def from' (a o : Atom) (z : Nat) : M Atom := do
  let a ← plus a 8
  let o ← if z = 0 then pure o else push (.arith .shl u64 .kept o (lit z))
  push (.arith .wadd u64 .kept a o)

partial def op (o : Op) (a b : Atom) : M Atom := push (.arith o u64 .kept a b)
/-- The address of element o, of 8 bytes, as the loops over parts of arrays of u64 take it. -/
partial def word' (a o : Atom) : M Atom := do if (← read).arm then from' a o 3 else from1 a (← op .wmul o (lit 8))

/-- The start of (split a k l r body): a is k elements long from here on; r, the n that come after them, is put where the memory of regions is
free. If they fill 64 KiB of whole pages or more, those pages are moved there (`mremap`), to a place as far into a page, and only what lies
before and after them is copied; else, or if the system does not move them, all of it is copied. Before r (before its length) lie how many bytes
of pages were moved and where the memory of regions was free. The result: r. -/
partial def halve (a k : Atom) (z p : Nat) : M Atom := do
  let some h := (← get).hp | throw s!"the memory of a region at {p}"
  let page (a : Atom) := op .band a (lit (-4096))
  let len ← push (.load u64 a)
  must (← push (.cmp .le u64 k len))
  let n ← op .wsub len k
  run (.store u64 a k)
  let s ← from1 a (← op .wmul k (lit z))
  let bytes ← op .wmul n (lit z)
  let c ← page (← plus s 4095)
  let e ← page (← op .wadd s bytes)
  let mid ← op .wsub e c
  -- is there the room from q on? where it ends
  let fits (q : Atom) : M Atom := do
    let f ← op .band (← plus (← op .wadd q bytes) 15) (lit (-16))
    let e ← push .heapEnd
    run (.ite (← push (.cmp .gt u64 f e)) .halt (.ret []))
    return f
  let head (q n mid h : Atom) : M Unit := do
    run (.store u64 (← op .wadd q (lit (-8))) n)
    run (.store u64 (← op .wadd q (lit (-16))) mid)
    run (.store u64 (← op .wadd q (lit (-24))) h)
  let all (n h : Atom) : M (Exp × Unit) := closed do
    let q ← plus h 40
    let f ← fits q
    head q n (lit 0) h
    run (.move q s bytes)
    return (.ret [← op .wadd q (lit (-8)), f], ())
  let small ← push (.cmp .lt ⟨63, true⟩ mid (lit 65536))
  let (x, _) ← all n h
  let (y, _) ← closed do
    let q ← plus (← op .wadd (← page (← plus h 4095)) (← op .band s (lit 4095))) 4096
    let f ← fits q
    head q n mid h
    run (.move q s (← op .wsub c s))
    run (.move (← op .wadd (← op .wsub e s) q) e (← op .wsub (← op .wadd s bytes) e))
    let t ← op .wadd (← op .wsub c s) q
    let w ← push (.sys 25 c mid (lit 0) t)
    let there ← push (.cmp .eq u64 w t)
    let r ← op .wadd q (lit (-8))
    let (no, _) ← closed do
      let n ← push (.load u64 (← op .wadd q (lit (-8))))
      let h ← push (.load u64 (← op .wadd q (lit (-24))))
      all n h
    return (.ite there (.ret [r, f]) no, ())
  let m := (← get).n
  run (.ite small x y)
  modify fun s => { s with n := m + 2, hp := some (.var (m + 1)) }
  return .var m

/-- The end of it: a is whole again, what was in r is back in its place, and new pages lie where moved ones were. -/
partial def whole (a k r : Atom) (z : Nat) : M Unit := do
  let n ← push (.load u64 r)
  run (.store u64 a (← op .wadd k n))
  let s ← from1 a (← op .wmul k (lit z))
  let bytes ← op .wmul n (lit z)
  let q ← plus r 8
  let mid ← push (.load u64 (← op .wadd r (lit (-8))))
  let (x, _) ← closed do
    let c ← op .band (← plus s 4095) (lit (-4096))
    run (.move s q (← op .wsub c s))
    let e ← op .wadd c mid
    run (.move e (← op .wadd (← op .wsub e s) q) (← op .wsub (← op .wadd s bytes) e))
    let t ← op .wadd (← op .wsub c s) q
    must (← push (.cmp .eq u64 (← push (.sys 25 t mid (lit 0) c)) c))
    let w ← push (.sys 9 t mid (lit 0) (lit 0))
    let _ ← push (.sys 28 t mid (lit 16) (lit 0))
    must (← push (.cmp .eq u64 w t))
    return (.ret [], ())
  run (.ite mid x (.move s q bytes))
  let h ← push (.load u64 (← op .wadd q (lit (-24))))
  modify fun s => { s with hp := some h }

/-- The sum of products over n elements of type u from a[i] and b[j] on. -/
partial def dot (u : Ty) (a i b j n : Atom) (p : Nat) : M R := do
  if u == f32 then return { x := ← floatOp "dot-f32" [← from' a i 2, ← from' b j 2, n] p, ty := f32 }
  if u == f64 then return { x := ← floatOp "dot-f64" [← from' a i 3, ← from' b j 3, n] p, ty := f64 }
  must (← push (.cmp .le u64 n (lit 65536)))
  return { x := ← floatOp "dot-i8" [← from' a i 0, ← from' b j 0, n] p, ty := .int ⟨31, true⟩ }

/-- `dot` over i8 is a call of a function that `kic` adds, which adds up pieces of 65536 elements (`add-runtime` in kic.ki); in that function it is
what the machine does. -/
partial def dot8 (u : Ty) (w : String) (as : List Atom) (p : Nat) (els : M R) : M R := do
  let me := (← get).name
  if u != .int ⟨7, true⟩ || me = "dot8%" || me = "dotw%" || !(← read).fns.contains w then return ← els
  let some i := (← read).at'.get? (w, 0) | throw s!"a call of {w}, which is not read, at {p}"
  answer (.call i ((← get).cur :: as)) (.int ⟨31, true⟩) 0 false p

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
  -- behind a reference: numbers are read, the parts of a struct are references
  let (back, t) := match v.ty with | .ref t => (true, t) | t => (false, t)
  let v0 := v
  let v ← match back, s with
    | true, .a w _ => if w = "true" || w = "false" || w.toInt?.isSome then take (← fetch (← atomOf v s.pos) t s.pos) else pure { v with ty := t }
    | _, _ => pure { v with ty := t }
  match s with
  | .a w _ =>
    if w = "_" then return ← yes env
    if w = "true" then return ← ways (← atomOf v s.pos) (yes env) no s.pos
    if w = "false" then return ← ways (← push (.arith .bxor bool .kept (← atomOf v s.pos) (.lit 1))) (yes env) no s.pos
    if let some n := w.toInt? then
      let .int t := v.ty | throw s!"the pattern at {s.pos}"
      return ← ways (← push (.cmp .eq t (← atomOf v s.pos) (lit n))) (yes env) no s.pos
    if let (some (t, false), .name n as) := (maker (← read).types w, v.ty) then
      if n != t then throw s!"the pattern at {s.pos}"
      let some (some k, _) ← variant w as | throw s!"the pattern at {s.pos}"
      return ← tag k (yes env)
    if w.contains '.' then throw s!"the pattern at {s.pos}"
    yes ((w, v0) :: env)
  | .l (h :: ps) _ =>
    let (some (t, _), .name n as) := (maker (← read).types h.word, v.ty) | throw s!"the pattern at {s.pos}"
    let some (k, fs) ← variant h.word as | throw s!"the pattern at {s.pos}"
    if n != t || fs.length != ps.length then throw s!"the pattern at {s.pos}"
    let rec go : List (S × String × Ty × Nat) → Vars → M R
      | [], env => yes env
      | (.a "_" _, _) :: r, env => go r env
      | (q, _, u, o) :: r, env => do
        let a ← plus (← atomOf v s.pos) o
        -- a struct inside stays where it is
        let x ← if isName u then pure { a := some a, ty := if back then .ref u else u } else match u with
          | .own t => pure { a := some (← push (.load u64 a)), ty := if back then .ref t else u }
          | .arr _ => pure { a := some (← push (.load u64 a)), ty := .ref u }
          | .ref _ | .fn .. => take (← fetch a u s.pos)
          | _ => if back then pure { a := some a, ty := .ref u } else take (← fetch a u s.pos)
        pat env x q (go r) no
    match k with
    | some k => tag k (go (ps.zip fs) env)
    | none => go (ps.zip fs) env
  | _ => throw s!"the pattern at {s.pos}"

/-- The place of the field f of the struct that c refers to, and its type. -/
partial def fieldAt (env : Vars) (c f : S) (p : Nat) : M (Atom × Ty) := do
  let (a, t) ← ref env c
  let .name n as := t | throw s!"a field of what at {p}"
  let some (false, [(_, fs, _)]) := shape (← read).types n as | throw s!"the layout of {n} at {p}"
  let some (u, o) := fs.lookup f.word | throw s!"the field at {p}"
  return (← plus a o, u)

/-- The array in the field f of c is replaced: no function may keep its address. -/
partial def still (env : Vars) (c f : S) (p : Nat) : M Unit := do
  let st ← get
  let (_, t) ← ref env c
  set st
  if let .name n _ := t then if (← read).fixed.contains (n, f.word) then throw s!"an array is replaced whose address is kept, at {p}"

partial def ex (env : Vars) (s : S) (want : Ty) : M R := do
  match s with
  | .a w _ =>
    if (env.lookup w).isSome || w = "true" || w = "false" || w.toInt?.isSome || Ki.Read.isFloat w || w.startsWith "\"" then
      let v ← value env s want
      return { x := .ret v.a.toList, ty := v.ty }
    if let some (t, false) := maker (← read).types w then
      let want := match (← read).told'.get? (s.pos, (← get).copy) with | some [u] => if known want then want else u | _ => want
      return ← make env w t [] want s.pos
    if (← read).fns.contains w || (← read).gens.contains w then
      let v ← value env s want
      return { x := .ret v.a.toList, ty := v.ty }
    throw s!"the word {w} at {s.pos}"
  | .l [] _ => return { x := .ret [], ty := .unit }
  | .l (h :: xs) _ =>
  if let some vs := (← read).cleans.get? (s.pos, (← get).copy) then
    let mut vals : List Val := []
    for (n, k) in vs do
      let some (_, v) := (env.filter (·.1 = n))[k]? | throw s!"the variable {n}, freed at {s.pos}"
      vals := vals ++ [v]
    modify fun t => { t with lost := (s.pos, vals) :: t.lost }
  let h := match h with | .l (.a "rgn" _ :: f :: _) _ => f | _ => h
  let w := h.word
  -- (a variable may have the name of a word of the language, as len: that is no call of it)
  if let some g := (env.lookup w).filter fun g => w != "len" || (match g.ty with | .fn .. => true | _ => false) then
    let .fn ps (.name pre [out, e, hs]) := g.ty | throw s!"a call of what at {s.pos}"
    if ps.length != xs.length then throw s!"a call at {s.pos}"
    let as ← inTurn env (xs.zip ps) number some
    -- with `:pre` shown at the call it goes to the jump before the address
    let a ← atomOf g s.pos
    let shown := (← read).claims.getD ('v', s.pos, (← get).copy) false
    let a ← if pre = "pre" && shown then push (.arith .wsub u64 .kept a (lit (if (← read).arm then 4 else 9))) else pure a
    let grow ← if isName out then do pure (room (← size out s.pos)) else pure 0
    let heap := hs == .unit
    let more := if heap then [u64] else []
    let sg : Sig := { params := u64 :: more ++ ps.filterMap word, outs := (word out).toList ++ more, grow, raises := e == .unit, heap }
    return ← mayFail s.pos do answer (.callv sg a ((← hidden heap s.pos) ++ as)) out grow heap s.pos
  if w = "" then throw s!"a call through a value at {s.pos}"
  -- a program may have a function of its own with one of these names
  let mine := (w = "print-str" || w = "print-u64" || w = "print-i64" || w = "at") && ((← read).fns.contains w || (← read).gens.contains w)
  match if mine then "" else w, xs with
  | "let", [.l bs _, b] =>
    let mut e := env
    for x in bs do
      match x with
      | .l [.a n _, v] _ => e := (n, ← value e v .unk) :: e
      | _ => throw s!"let at {s.pos}"
    ex e b want
  | "do", _ => body env xs want
  -- steps of a proof: nothing is run
  | "assert", _ | "admit", _ | "unfold", _ | "use", _ | "intro", _ | "inst", _ | "witness", _ | "obtain", _ => return { x := .ret [], ty := .unit }
  | "the", [u, x] =>
    let u ← tyM u
    -- what gives no value, for it raises, is of any type
    if raising x then return ← ex env x u
    let v ← value env x u
    if v.ty != u then throw s!"the type at {s.pos}"
    return { x := .ret v.a.toList, ty := v.ty }
  | "if", [c, a, b] =>
    let ty ← common env a b want
    let c0 := c
    let c ← number env c .bool
    -- a comparison just made (not the variable that holds it) is 1 or 0 already, and kic makes no jump for it (if-plain)
    if digit "1" a && digit "0" b && ty matches .int _ && c0 matches .l .. then
      if let some (.cmp ..) := (← get).binds.back? then return { x := .ret [c], ty }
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
    let vs ← inTurn env (xs.zip ts) number some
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
    cleanup s.pos
    return { x := ← raised a s.pos, ty := .never }
  | "try", b :: cs =>
    let s0 ← get
    -- if something of a region around the try may have been made in the body, what the body took stays taken after an error too
    let stays := outside { ← read with heaps := s0.heaps } [] [] b
    -- a number that the body ends with has the type of what the handlers give
    let want ← if want != .unk || (ending b).word.toInt?.isNone then pure want else
      cs.foldlM (fun u c => match c with
        | .l [_, .l [.a n' _, u'] _, h] _ => do
          if u != .unk && u != .never then return u
          let u' ← if u'.word = "oom" then pure (.name "oom" []) else tyM u'
          tyOf ((n', { a := some (.lit 0), ty := u' }) :: env) h
        | _ => return u) .unk
    modify fun s => { s with loop := [], raises := true }
    let (x, t) ← scope (ex env b want)
    let e := Atom.var s0.n
    modify fun s => { s with n := s0.n + 3, loop := s0.loop, raises := s0.raises, hp := s0.hp.map fun h => if stays then .var (s0.n + 2) else h, cur := .var (s0.n + 1) }
    let rec hands : List S → Ty → M R
      | [], _ => do
        if (← get).raises then cleanup s.pos
        return { x := ← if (← get).raises then raised e s.pos else pure .never, ty := .never }
      | .l [_, .l [.a n' _, u] _, h] _ :: r, t => do
        let oom := u.word = "oom"
        let u ← if oom then pure (.name "oom" []) else tyM u
        let c ← push (.cmp .eq u64 (← push (.load u64 e)) (lit (← tag u s.pos)))
        -- the value of the error moves down to where the memory for values was free as the body began
        let one : M R := do
          if oom then
            modify fun s => { s with cur := s0.cur }
            return ← ex ((n', { a := some e, ty := .name "oom" [] }) :: env) h (if want == .unk && t != .never then t else want)
          -- a number is the second word of the error itself, read as wide as its type, and nothing is given back
          if !isName u && (word u).isSome then
            let v ← push (.load ((word u).getD u64) (← plus e 8))
            return ← ex ((n', { a := some v, ty := u }) :: env) h (if want == .unk && t != .never then t else want)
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
    if v.ty != .never && !outside { ← read with heaps := (← get).heaps } [r.word] [] b then modify fun s => { s with hp := s0.hp }
    return { x := .ret v.a.toList, ty := v.ty }
  | "new", [_, e] =>
    let v ← value env e .unk
    let n := room (← size v.ty s.pos)
    let h ← heapFor (.lit 1) n s.pos
    let c ← plus h n
    modify fun s => { s with hp := some c }
    if let some x := v.a then put h x v.ty s.pos
    return { x := .ret [h], ty := .ref v.ty }
  | "box", [.l [.a "new-arr" _, n, e] _] =>
    let n ← number env n (.int u64)
    let v ← value env e (match want with | .own (.arr u) => u | _ => .unk)
    let z ← el v.ty s.pos
    let a ← push (← floatOp "arr-new" [n, lit z] s.pos)
    run (.store u64 a n)
    let q ← plus a 8
    if let some x := v.a then put q x v.ty s.pos
    let _ ← push (← floatOp "arr-fill" [a, lit 0, lit z] s.pos)
    return { x := .ret [a], ty := .own (.arr v.ty) }
  | "box", [e] =>
    let v ← value env e (match want with | .own t => t | _ => .unk)
    let (c, l) := cell (← size v.ty s.pos)
    let a ← push (← floatOp "box-take" [lit c, lit l] s.pos)
    if let some x := v.a then put a x v.ty s.pos
    return { x := .ret [a], ty := .own v.ty }
  | "unbox", [e] | "free%", [e] =>
    let v ← value env e .unk
    let a ← atomOf v s.pos
    match v.ty with
    | .own (.arr u) =>
      let _ ← push (← floatOp "arr-free" [a, lit (← el u s.pos)] s.pos)
      return { x := .ret [], ty := .unit }
    | .own t =>
      let x ← if t == .unit then pure none else some <$> held a t s.pos
      let _ ← push (← floatOp "box-give" [a, lit (cell (← size t s.pos)).2] s.pos)
      return { x := .ret x.toList, ty := t }
    | _ => throw s!"unbox of what at {s.pos}"
  | "swap!", [p, e] =>
    let (a, t) ← own env p
    if let .name n _ := t then if (← read).fixed.toList.any (·.1 == n) then throw s!"a struct is replaced with an array whose address is kept, at {s.pos}"
    let x ← number env e t
    let old ← held a t s.pos
    put a x t s.pos
    return { x := .ret [old], ty := t }
  | "arr-of", u :: xs =>
    let u ← tyM u
    let z ← size u s.pos
    let bs ← xs.mapM fun x => do
      let k ← match u with
        | .bool => if x.word = "true" then pure 1 else if x.word = "false" then pure 0 else throw s!"an element at {x.pos}"
        | .int t => match x.word.toInt? with
          | some k => if t.has k then pure (BitVec.ofInt 64 k).toNat else throw s!"an element at {x.pos}"
          | none => throw s!"an element at {x.pos}"
        | _ => match (if floatName u = some "f64" then floatBits x.word else none) with | some b => pure b | none => throw s!"an element at {x.pos}"
      return (List.range z).map fun i => UInt8.ofNat (k / 256 ^ i % 256)
    return { x := .ret [← written xs.length bs.flatten s.pos], ty := .ref (.arr u) }
  | "new-arr", [_, n, e] =>
    let n ← number env n (.int u64)
    let v ← value env e .unk
    return { x := .ret [← newArr n v s.pos (writtenOut e)], ty := .ref (.arr v.ty) }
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
  | "take%", [a, i] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    run (.within (← check 'g' s.pos) a i)
    return { x := .ret [← held (← place a i (← size u s.pos)) u s.pos], ty := u }
  | "get", [a, i] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    run (.within (← check 'g' s.pos) a i)
    fetch (← place a i (← size u s.pos)) u s.pos
  -- the element where it lies
  | "at", [a, i] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    run (.within (← check 'g' s.pos) a i)
    return { x := .ret [← place a i (← size u s.pos)], ty := .ref u }
  | "slice", [a, o, n, .a r _, b] | "slice-as", [_, a, o, n, .a r _, b] =>
    -- the 8 bytes before the part hold its length meanwhile; what was there is put back
    let as? := w = "slice-as"
    let o ← number env o (.int u64)
    let n ← number env n (.int u64)
    let (a, u) ← elem env a
    let u ← if as? then tyM (xs.headD default) else pure u
    let z ← size u s.pos
    let l ← push (.load u64 a)
    if as? then
      must (← push (.cmp .ge u64 l o))
      let l ← push (.arith .wsub u64 .kept l o)
      let l ← if z = 1 then pure l else push (.arith .shr u64 .kept l (lit (Nat.log2 z)))
      must (← push (.cmp .ge u64 l n))
    else
      must (← push (.cmp .ge u64 l n))
      must (← push (.cmp .ge u64 (← push (.arith .wsub u64 .kept l n)) o))
    let p ← before a o (if as? then 1 else z)
    let old ← push (.load u64 p)
    run (.store u64 p n)
    let v ← value ((r, { a := some p, ty := .ref (.arr u) }) :: env) b want
    if v.ty != .never then run (.store u64 p old)
    return { x := .ret v.a.toList, ty := v.ty }
  | "slice2", [a, i, n, .a x _, j, m, .a y _, b] =>
    -- two parts of a, 8 bytes or more between them: before each its length lies meanwhile, that of y first
    let i ← number env i (.int u64)
    let n ← number env n (.int u64)
    let j ← number env j (.int u64)
    let m ← number env m (.int u64)
    let (a, u) ← elem env a
    let z ← size u s.pos
    let within (o n : Atom) : M Unit := do
      let l ← push (.load u64 a)
      must (← push (.cmp .ge u64 l n))
      must (← push (.cmp .ge u64 (← push (.arith .wsub u64 .kept l n)) o))
    within i n
    within j m
    must (← push (.cmp .ge u64 j i))
    let d ← push (.arith .wsub u64 .kept j i)
    must (← push (.cmp .ge u64 d n))
    must (← push (.cmp .ge u64 (← push (.arith .wsub u64 .kept d n)) (lit (if z = 0 then 1 else (z + 7) / z))))
    let q ← before a j z
    let oldq ← push (.load u64 q)
    run (.store u64 q m)
    let p ← before a i z
    let oldp ← push (.load u64 p)
    run (.store u64 p n)
    let v ← value ((y, { a := some q, ty := .ref (.arr u) }) :: (x, { a := some p, ty := .ref (.arr u) }) :: env) b want
    if v.ty != .never then
      run (.store u64 p oldp)
      run (.store u64 q oldq)
    return { x := .ret v.a.toList, ty := v.ty }
  | "oom", [] => return { x := .ret [lit 0], ty := .name "oom" [] }
  | "split", [a, k, .a l _, .a r _, b] =>
    let k ← number env k (.int u64)
    let (a, u) ← elem env a
    let z ← size u s.pos
    let q ← halve a k z s.pos
    let v ← value ((r, { a := some q, ty := .ref (.arr u) }) :: (l, { a := some a, ty := .ref (.arr u) }) :: env) b want
    if v.ty != .never then whole a k q z
    return { x := .ret v.a.toList, ty := v.ty }
  | "guard", [n, m, e] =>
    -- as it runs where e is not stopped
    let _ ← number env n (.int u64)
    let m ← number env m (.int u64)
    let _ ← push (← floatOp "guard-enter" [m] s.pos)
    -- an oom of e ends at the error of the guard: nothing is said of it
    let s0 ← get
    modify fun s => { s with loop := [], raises := true }
    let (x, t) ← scope (do
      let _ ← push (← floatOp "guard-cells" [] s.pos)
      ex env e want)
    modify fun s => { s with n := s0.n, loop := s0.loop, raises := s0.raises, hp := s0.hp, cur := s0.cur }
    return { x := .try x .never, ty := t, ar := true }
  | "par", [a, b] =>
    -- as it runs where no thread is to be had: a, then b
    let me ← get
    let frame := (← read).frames.getD (me.name, me.copy) 0
    let _ ← push (← floatOp "par-start" [lit frame] s.pos)
    let s0 ← get
    let (x, _) ← closed do
      let _ ← push (← floatOp "par-cells" [] s.pos)
      let v ← value env a .unit
      if v.ty != .unit then throw s!"a branch of par at {s.pos}"
      return (.ret [], ())
    run x
    modify fun s => { s with hp := s0.hp, cur := s0.cur }
    let _ ← push (← floatOp "par-done" [] s.pos)
    let v ← value env b .unit
    if v.ty != .unit then throw s!"a branch of par at {s.pos}"
    let _ ← push (← floatOp "par-wait" [] s.pos)
    return { x := .ret [], ty := .unit }
  | "dot", [a, b] =>
    let (a, u) ← elem env a
    let (b, _) ← elem env b
    dot8 u "dotw%" [a, b] s.pos do
      let n ← push (.load u64 a)
      must (← push (.cmp .eq u64 n (← push (.load u64 b))))
      dot u a (lit 0) b (lit 0) n s.pos
  | "dot", [a, i, b, j, n] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    let (b, _) ← elem env b
    let j ← number env j (.int u64)
    let n ← number env n (.int u64)
    dot8 u "dot8%" [a, i, b, j, n] s.pos do
      inside i n (← push (.load u64 a))
      inside j n (← push (.load u64 b))
      dot u a i b j n s.pos
  | "dot", [a, o, t, b, j, sb, sj, n] =>
    let (a, _) ← elem env a
    let o ← number env o (.int u64)
    let t ← number env t (.int u64)
    let (b, _) ← elem env b
    let j ← number env j (.int u64)
    let (sb, _) ← elem env sb
    let sj ← number env sj (.int u64)
    let n ← number env n (.int u64)
    let old : M Exp := do
      run (.ite (← push (.arith .band u64 .kept n (lit 31))) .halt (.ret []))
      -- the bytes of a block, by its type
      let is (k size : Nat) (no : M Exp) : M Exp := do
        let (x, _) ← closed do
          let c ← push (.cmp .eq u64 t (lit k))
          return (.ite c (.ret [lit size]) (← no), ())
        return x
      let z ← push (← is 2 18 (is 3 20 (is 8 34 (pure .halt))))
      let k ← push (.arith .shr u64 .kept n (lit 5))
      inside j n (← push (.load u64 b))
      inside sj k (← push (.load u64 sb))
      inside o (← push (.arith .wmul u64 .kept k z)) (← push (.load u64 a))
      floatOp "dot-gguf" [← from1 a o, ← from1 b j, ← from1 sb (← op .wmul sj (lit 4)), k, z, t] s.pos
    if (← read).arm then return { x := ← old, ty := f32 }
    -- the K-quants, the weights of one bit and Q2_0: blocks of 2^lg numbers in `size` bytes, a scale of b for each 32
    let c42 ← push (.cmp .eq u64 t (lit 42))
    let c41 ← push (.cmp .eq u64 t (lit 41))
    let c14 ← push (.cmp .eq u64 t (lit 14))
    let c13 ← push (.cmp .eq u64 t (lit 13))
    let c12 ← push (.cmp .eq u64 t (lit 12))
    let c10 ← push (.cmp .eq u64 t (lit 10))
    let ks (name : String) (size : Nat) (more : List Atom) (lg : Nat := 8) : M Exp := do
      let (x, _) ← closed do
        run (.ite (← push (.arith .band u64 .kept n (lit (2 ^ lg - 1)))) .halt (.ret []))
        inside j n (← push (.load u64 b))
        inside sj (← push (.arith .shr u64 .kept n (lit 5))) (← push (.load u64 sb))
        let k ← push (.arith .shr u64 .kept n (lit lg))
        inside o (← push (.arith .wmul u64 .kept k (lit size))) (← push (.load u64 a))
        return (← floatOp name ([← from1 a o, ← from1 b j, ← from1 sb (← op .wmul sj (lit 4)), k] ++ more) s.pos, ())
      return x
    let (y, _) ← closed do return (← old, ())
    return { x := .ite c42 (← ks "dot-q20" 18 [] 6) (.ite c41 (← ks "dot-q1k" 18 [] 7) (.ite c14 (← ks "dot-q6k" 210 []) (.ite c12 (← ks "dot-q45k" 144 [lit 0]) (.ite c13 (← ks "dot-q45k" 176 [lit 32]) (.ite c10 (← ks "dot-q2k" 84 []) y))))), ty := f32 }
  | "dot", [a, i, sa, si, b, j, sb, sj, n] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    let (sa, _) ← elem env sa
    let si ← number env si (.int u64)
    let (b, _) ← elem env b
    let j ← number env j (.int u64)
    let (sb, _) ← elem env sb
    let sj ← number env sj (.int u64)
    let n ← number env n (.int u64)
    let zero (x : Atom) (k : Nat) : M Unit := do run (.ite (← push (.arith .band u64 .kept x (lit k))) .halt (.ret []))
    zero n 31
    let half := u == .int ⟨7, false⟩
    if half then zero i 1
    let k ← push (.arith .shr u64 .kept n (lit 5))
    let i ← if half then push (.arith .shr u64 .kept i (lit 1)) else pure i
    let l ← push (.load u64 a)
    if half then
      -- two weights in a byte
      must (← push (.cmp .le u64 i l))
      let l ← push (.arith .wsub u64 .kept l i)
      if (← read).arm then must (← push (.cmp .ge u64 l (← push (.arith .shr u64 .kept n (lit 1)))))
      else must (← push (.cmp .le u64 n (← push (.arith .wadd u64 .kept l l))))
    else inside i n l
    inside j n (← push (.load u64 b))
    inside si k (← push (.load u64 sa))
    inside sj k (← push (.load u64 sb))
    -- on AArch64 the 8 bytes of the length are added first
    let at' (a o : Atom) : M Atom := do if (← read).arm then op .wadd (← plus a 8) o else from1 a o
    let four (i : Atom) : M Atom := do if (← read).arm then push (.arith .shl u64 .kept i (lit 2)) else op .wmul i (lit 4)
    let as := [← at' a i, ← at' b j, ← at' sa (← four si), ← at' sb (← four sj), k]
    return { x := ← floatOp (if half then "dot-q4" else "dot-q8") as s.pos, ty := f32 }
  | "set-at", [a, i, x] =>
    let (a, u) ← elem env a
    let i ← number env i (.int u64)
    let x ← number env x u
    run (.within (← check 's' s.pos) a i)
    put (← place a i (← size u s.pos)) x u s.pos
    return { x := .ret [], ty := .unit }
  | ".", [p, f] =>
    if (← read).keep'.contains (s.pos, (← get).copy) then
      let (q, _) ← ref env p
      let some v := (← get).kept.lookup (q, f.word) | throw s!"an array whose address is kept at {s.pos}"
      let (a, u) ← fieldAt env p f s.pos
      match u with
      | .arr _ => return { x := .again a v, ty := .ref u }
      | _ => throw s!"a field whose value is kept at {s.pos}"
    let (a, u) ← fieldAt env p f s.pos
    -- a field that is a reference is read; so is the address of an array
    match u with
    | .ref _ => return { x := .load u64 a, ty := u }
    | .arr _ => return { x := .load u64 a, ty := .ref u }
    | .own t => return { x := .load u64 a, ty := .ref t }
    | _ => return { x := .ret [a], ty := .ref u }
  | "deref", [p] =>
    -- a borrow in a field: what is there is that borrow
    if let .l [.a "." _, c, f] _ := p then
      let st ← get
      let (a, u) ← fieldAt env c f s.pos
      if let .ref _ := u then return { x := .load u64 a, ty := u }
      set st
    let (a, t) ← ref env p
    fetch a t s.pos
  | "set!", [.l [.a "." _, c, f] _, x] =>
    -- of a field that holds an array the address is written, and is not read before
    let (a, u) ← fieldAt env c f s.pos
    match u with
    | .arr _ => still env c f s.pos; put a (← number env x (.ref u)) (.ref u) s.pos
    | .ref u | .own u => put (← push (.load u64 a)) (← number env x u) u s.pos
    | _ => put a (← number env x u) u s.pos
    return { x := .ret [], ty := .unit }
  | "grow!", [.l [.a "." _, c, f] _, n, x] =>
    let (q, u) ← fieldAt env c f s.pos
    if let .own (.arr e) := u then
      grown env q e n x s.pos
      return { x := .ret [], ty := .unit }
    let .arr e := u | throw s!"grow! of what at {s.pos}"
    still env c f s.pos
    let n ← number env n (.int u64)
    let v ← value env x e
    if v.ty != e then throw s!"the elements at {s.pos}"
    let z ← size e s.pos
    let b ← newArr n v s.pos true
    let hp := (← get).hp.getD b
    let a ← push (.load u64 q)
    let l ← push (.load u64 a)
    let c ← push (.cmp .gt u64 n l)
    let bytes (n : Atom) := op .wmul n (lit z)
    let past (a k : Atom) := do push (.arith .band u64 .kept (← plus (← op .wadd a k) 15) (lit (-16)))
    let (x, _) ← closed do
      -- the old elements to the start of the new array
      let k ← bytes l
      let a8 ← plus a 8
      let b8 ← plus b 8
      run (.move b8 a8 k)
      let c ← push (.cmp .eq u64 (← past a8 k) b)
      let (last, _) ← closed do
        -- nothing lies between the two: the new one moves down onto the old one
        let k ← bytes n
        run (.move a8 b8 k)
        run (.store u64 a n)
        return (.ret [← past a8 k], ())
      let (between, _) ← closed do
        run (.store u64 q b)
        return (.ret [hp], ())
      return (.ite c last between, ())
    -- where it is long enough the new one is given back
    let h ← push (.ite c x (.ret [b]))
    modify fun s => { s with hp := some h }
    return { x := .ret [], ty := .unit }
  | "grow!", [a, n, x] =>
    let v ← value env a .unk
    let .own (.arr e) := v.ty | throw s!"grow! of what at {s.pos}"
    let q ← alloc 8
    run (.store u64 q (← atomOf v s.pos))
    grown (("%", v) :: env) q e n x s.pos
    return { x := .load u64 q, ty := v.ty }
  | "map-file", [_, f, o, n] =>
    let f ← number env f (.int u64)
    let o ← number env o (.int u64)
    let n ← number env n (.int u64)
    let some h := (← get).hp | throw s!"the memory of a region at {s.pos}"
    let above ← plus h 16
    let none' : Exp := .bind (.store u64 h (lit 0)) (.ret [h, above])
    let when (c : Atom) (yes : M Exp) : M Exp := do
      let (x, _) ← closed do return (← yes, ())
      return .ite c x none'
    let w ← push (.sys 5 f h (lit 0) (lit 0))
    let (x, _) ← closed do
      let l ← push (.load u64 (← plus h 48))
      return (← when (← push (.cmp .le u64 o l)) do
        let l ← op .wsub l o
        when (← push (.cmp .le u64 n l)) (when n do
          -- the bytes lie at the same place in a page as in the file, their number before them
          let page ← push (.arith .band u64 .kept (← plus h 4103) (lit (-4096)))
          let d ← push (.arith .band u64 .kept o (lit 4095))
          let q ← op .wadd page d
          let e ← op .wadd q n
          let top ← push .heapEnd
          when (← push (.cmp .le u64 e top)) do
            let w ← push (.sys 521 page (← op .wadd n d) f (← op .wsub o d))
            when (← push (.cmp .eq u64 w page)) do
              let a ← op .wsub q (lit 8)
              run (.store u64 a n)
              return .ret [a, ← push (.arith .band u64 .kept (← plus e 15) (lit (-16)))]), ())
    let m := (← get).n
    run (.ite w none' x)
    modify fun s => { s with n := m + 2, hp := some (.var (m + 1)) }
    return { x := .ret [.var m], ty := .ref (.arr (.int ⟨7, false⟩)) }
  | "set!", [p, x] =>
    let (a, t) ← ref env p
    put a (← number env x t) t s.pos
    return { x := .ret [], ty := .unit }
  | "borrow", [p, .a b _, e] | "borrow!", [p, .a b _, e] =>
    let some v := env.lookup p.word | throw s!"borrow at {s.pos}"
    match v.ty with
    | .name _ _ => ex ((b, { v with ty := .ref v.ty }) :: env) e want
    | .ref _ => ex ((b, v) :: env) e want
    | .own t => ex ((b, { v with ty := .ref t }) :: env) e want
    | _ => throw s!"borrow at {s.pos}"
  | "cast", [u, x] | "cast%", [u, x] =>
    let v ← value env x .unk
    let u ← tyM u
    match floatName u, floatName v.ty with
    | some a, some b =>
      if a = b then return { x := .ret v.a.toList, ty := u }
      return { x := ← floatOp (if a = "f32" then "f64-to-f32" else "f32-to-f64") v.a.toList s.pos, ty := u }
    | some a, none =>
      let .int t := v.ty | throw s!"cast at {s.pos}"
      return { x := ← floatOp s!"{if t.signed then "i64" else "u64"}-to-{a}" v.a.toList s.pos, ty := u }
    | none, some b =>
      let .int t := u | throw s!"cast at {s.pos}"
      return { x := ← floatOp s!"{b}-to-{if t.signed then "i" else "u"}{t.bits}" v.a.toList s.pos, ty := u }
    | none, none => match u, v.ty with
    | .int u, .int t => if w = "cast" then return { x := .cast t u (← check 'c' s.pos) (← atomOf v s.pos), ty := .int u } else return { x := .wrap t u (← atomOf v s.pos), ty := .int u }
    | .int u, .bool => if w = "cast" then return { x := .cast bool u .kept (← atomOf v s.pos), ty := .int u } else throw s!"cast at {s.pos}"
    | _, _ => throw s!"cast at {s.pos}"
  | "slot!", [f, e] =>
    let some d := (← read).fns.get? f.word | throw s!"the slot at {s.pos}"
    let own ← fnVal d .unk s.pos
    let v ← if e matches .a .. && e.word = f.word then pure own else value env e own.ty
    if v.ty != own.ty then throw s!"what takes the place of {f.word} at {s.pos}"
    let v ← atomOf v s.pos
    let a ← atomOf own s.pos
    -- the 4 bytes before its entry say where the word lies that a call of it looks at
    let c ← push (.load ⟨31, false⟩ (← op .wsub a (lit 4)))
    let same ← push (.cmp .eq u64 v a)
    run (.ite same (.store u64 c (lit 0)) (.store u64 c v))
    return { x := .ret [], ty := .unit }
  | "fn-addr", [f] =>
    -- the word that the function is as a value, as a number
    let v ← value env f .unk
    let .fn .. := v.ty | throw s!"the address of what at {s.pos}"
    return { x := .ret [← atomOf v s.pos], ty := .int u64 }
  | "load-fn", [u, e] =>
    let h := tyHash (← read).text u.pos
    let u ← tyM u
    let v ← value env e .unk
    let r ← push (← floatOp "load-fn" [← atomOf v s.pos, lit (← read).id, lit h] s.pos)
    let bad ← push (.cmp .lt u64 r (lit 3))
    let (x, _) ← closed do
      cleanup s.pos
      let a ← alloc 16
      run (.store u64 (← plus a 8) r)
      run (.store u64 a (lit (← tag (.int u64) s.pos)))
      return (← raised a s.pos, ())
    run (.ite bad x (.ret []))
    return { x := .ret [r], ty := u }
  | "print-str", [x] =>
    let _ ← push (← floatOp w [(← elem env x).1] s.pos)
    return { x := .ret [], ty := .unit }
  | "print-u64", [x] | "print-i64", [x] =>
    let _ ← push (← floatOp w [← number env x (.int (if w = "print-u64" then u64 else ⟨63, true⟩))] s.pos)
    return { x := .ret [], ty := .unit }
  -- the registers of a device are told as memory
  | "device", [_, .l [.a u _, t, a] _, b] =>
    let t ← tyM t
    let a ← number env a (.int u64)
    ex ((u, { a := some a, ty := .ref t }) :: env) b want
  | "mmio-load", [p] =>
    let (a, t) ← ref env p
    fetch a t s.pos
  | "mmio-store", [p, x] =>
    let (a, t) ← ref env p
    put a (← number env x t) t s.pos
    return { x := .ret [], ty := .unit }
  | "hw-time", [] => return { x := ← floatOp w [] s.pos, ty := .int u64 }
  | "hw-hart", [x] => return { x := ← floatOp w [← number env x (.int u64)] s.pos, ty := .int u64 }
  | "hw-user", [x] => return { x := ← floatOp w [(← elem env x).1] s.pos, ty := .int u64 }
  | "hw-wait", _ | "hw-alarm", _ =>
    let _ ← push (← floatOp w (← xs.mapM fun x => number env x (.int u64)) s.pos)
    return { x := .ret [], ty := .unit }
  | "hw-call", [n, x, y] =>
    let n ← number env n (.int u64)
    let x ← number env x (.int u64)
    return { x := ← floatOp w [n, x, ← number env y (.int u64)] s.pos, ty := .int u64 }
  | "hw-start", [h, x, i] =>
    let h ← number env h (.int u64)
    let (x, _) ← elem env x
    return { x := ← floatOp w [h, x, ← number env i (.int u64)] s.pos, ty := .int u64 }
  | "os-call", xs => return { x := ← floatOp w (← xs.mapM fun x => number env x (.int u64)) s.pos, ty := .int u64 }
  | "os-cpu", [] =>
    let c ← read
    return { x := .ret [lit (if c.rv then 1 else if c.arm then 0 else 2)], ty := .int u64 }
  | "os-start", [] => return { x := .ret [← argsAt], ty := .int u64 }
  | "os-place", [p, i] =>
    let (a, _) ← elem env p
    let i ← number env i (.int u64)
    return { x := .ret [← push (.arith .wadd u64 .kept (← plus a 8) i)], ty := .int u64 }
  -- the 8 bytes from i on, if they lie in the array
  | "get-u64", [p, i] =>
    let (a, _) ← elem env p
    let i ← number env i (.int u64)
    let l ← push (.load u64 a)
    must (← push (.cmp .ge u64 l i))
    must (← push (.arith .shr u64 .kept (← push (.arith .wsub u64 .kept l i)) (lit 3)))
    return { x := .load u64 (← push (.arith .wadd u64 .kept i (← plus a 8))), ty := .int u64 }
  | "f32-axpby", [y, i, a, x, j, b, n] =>
    let (y, _) ← elem env y
    let i ← number env i (.int u64)
    let a ← number env a f32
    let (x, _) ← elem env x
    let j ← number env j (.int u64)
    let b ← number env b f32
    let n ← number env n (.int u64)
    inside i n (← push (.load u64 y))
    inside j n (← push (.load u64 x))
    let at' (a o : Atom) : M Atom := do if (← read).arm then from' a o 2 else from1 a (← op .wmul o (lit 4))
    let _ ← push (← floatOp "axpby" [← at' y i, ← at' x j, n, a, b] s.pos)
    return { x := .ret [], ty := .unit }
  | "f32-vaxpby", [y, i, a, o, x, j, b, n] =>
    let (y, _) ← elem env y
    let i ← number env i (.int u64)
    let (a, _) ← elem env a
    let o ← number env o (.int u64)
    let (x, _) ← elem env x
    let j ← number env j (.int u64)
    let b ← number env b f32
    let n ← number env n (.int u64)
    inside j n (← push (.load u64 x))
    inside o n (← push (.load u64 a))
    inside i n (← push (.load u64 y))
    let at' (a o : Atom) : M Atom := do if (← read).arm then from' a o 2 else from1 a (← op .wmul o (lit 4))
    let _ ← push (← floatOp "vaxpby" [← at' y i, ← at' x j, n, ← at' a o, b] s.pos)
    return { x := .ret [], ty := .unit }
  | "f32-copy", [y, i, x, j, n] =>
    let (y, _) ← elem env y
    let i ← number env i (.int u64)
    let (x, _) ← elem env x
    let j ← number env j (.int u64)
    let n ← number env n (.int u64)
    inside j n (← push (.load u64 x))
    inside i n (← push (.load u64 y))
    let at' (a o : Atom) : M Atom := do if (← read).arm then from' a o 2 else from1 a (← op .wmul o (lit 4))
    let _ ← push (← floatOp "copy" [← at' y i, ← at' x j, n] s.pos)
    return { x := .ret [], ty := .unit }
  | "u64-copy", [y, i, x, j, n] =>
    let (y, _) ← elem env y
    let i ← number env i (.int u64)
    let (x, _) ← elem env x
    let j ← number env j (.int u64)
    let n ← number env n (.int u64)
    inside j n (← push (.load u64 x))
    inside i n (← push (.load u64 y))
    let _ ← push (← floatOp "move" [← word' y i, ← word' x j, n] s.pos)
    return { x := .ret [], ty := .unit }
  | "u64-move", [y, i, j, n] =>
    let (y, _) ← elem env y
    let i ← number env i (.int u64)
    let j ← number env j (.int u64)
    let n ← number env n (.int u64)
    inside j n (← push (.load u64 y))
    inside i n (← push (.load u64 y))
    let _ ← push (← floatOp "move" [← word' y i, ← word' y j, n] s.pos)
    return { x := .ret [], ty := .unit }
  | "u64-fill", [y, i, v, n] =>
    let (y, _) ← elem env y
    let i ← number env i (.int u64)
    let v ← number env v (.int u64)
    let n ← number env n (.int u64)
    inside i n (← push (.load u64 y))
    let _ ← push (← floatOp "fill" [← word' y i, n, v] s.pos)
    return { x := .ret [], ty := .unit }
  -- the bits of a number with a point are what is held of it
  | "f64-bits", [x] => return { x := .ret [← number env x f64], ty := .int u64 }
  | "bits-f64", [x] => return { x := .ret [← number env x (.int u64)], ty := f64 }
  | "f32-bits", [x] => return { x := .ret [← number env x f32], ty := .int ⟨31, false⟩ }
  | "bits-f32", [x] => return { x := .ret [← number env x (.int ⟨31, false⟩)], ty := f32 }
  | "f64-sqrt", [x] => return { x := ← floatOp "sqrt-f64" [← number env x f64] s.pos, ty := f64 }
  | "f32-sqrt", [x] => return { x := ← floatOp "sqrt-f32" [← number env x f32] s.pos, ty := f32 }
  | "aes-mid", [_, _] | "aes-end", [_, _] | "clmul", [_, _] | "clmul-hi", [_, _] | "mul-hi", [_, _] | "bit-len", [_] | "div-wide", [_, _, _] =>
    return { x := ← floatOp w (← xs.mapM fun x => number env x (.int u64)) s.pos, ty := .int u64 }
  | "cpu-aes", [] => return { x := ← if (← read).rv then pure (.ret [lit 0]) else floatOp "cpu-aes" [] s.pos, ty := .bool }
  | "f64-fma", [_, _, _] => return { x := ← floatOp "fma-f64" (← xs.mapM fun x => number env x f64) s.pos, ty := f64 }
  | "f32-fma", [_, _, _] => return { x := ← floatOp "fma-f32" (← xs.mapM fun x => number env x f32) s.pos, ty := f32 }
  | _, _ =>
    if let some (op, k) := opOf w then
      let [x, y] := xs | throw s!"an operation at {s.pos}"
      let ty ← common env x y want
      if let some f := floatName ty then
        let some o := (match w with | "+" => some "add" | "-" => some "sub" | "*" => some "mul" | "/" => some "div" | _ => none) | throw s!"an operation at {s.pos}"
        let c := y.word.toList.head?.getD ' '
        let (as, l) ← reals env x y ty ((floatName want).isNone || !(c.isDigit || c = '-'))
        return { x := ← floatOp s!"{o}-{f}{l}" as s.pos, ty := ty }
      let .int t := ty | throw s!"the type of an operation at {s.pos}"
      let a ← number env x ty
      let b ← number env y ty
      return { x := .arith op t (← if k = ' ' then pure .kept else check k s.pos) a b, ty := ty }
    if compares.contains w then
      let [x, y] := xs | throw s!"a comparison at {s.pos}"
      let ty ← common env x y .unk
      if let some f := floatName ty then
        let (as, l) ← reals env x y ty true
        return { x := ← floatOp s!"{match w with | "<" => "lt" | "<=" => "le" | ">" => "gt" | ">=" => "ge" | "=" => "eq" | _ => "ne"}-{f}{l}" as s.pos, ty := .bool }
      let t ← match ty with | .int t => pure t | .bool => pure bool | _ => throw s!"the type of a comparison at {s.pos}"
      let a ← number env x ty
      let b ← number env y ty
      return { x := .cmp (match w with | "<" => .lt | "<=" => .le | ">" => .gt | ">=" => .ge | "=" => .eq | _ => .ne) t a b, ty := .bool }
    let f? ← if let some d := (← read).gens.get? w then do
        let (ps, o) := polyTy (← read).types d
        pure (some (← inst w (← told env (xs.zip ps) o want) s.pos))
      else pure ((← read).fns.get? w)
    if let some f := f? then
      if f.params.length != xs.length then throw s!"a call at {s.pos}"
      let as ← inTurn env (xs.zip (f.params.map (·.2))) number some
      let said := (← read).claims.get? ('p', s.pos, (← get).copy)
      let c := if f.pre && said != some true then 1 else 0
      let some i := (← read).at'.get? (f.name, c) | throw s!"a call of {w}, which is not read, at {s.pos}"
      let grow ← if isName f.out then do pure (room (← size f.out s.pos)) else pure 0
      return ← mayFail s.pos do answer (.call i ((← hidden f.heap s.pos) ++ as)) f.out grow f.heap s.pos
    if let some (t, _) := maker (← read).types w then return ← make env w t xs want s.pos
    if w = "drop" || w = "drop%" then if let [e] := xs then
      dropOf (← value env e .unk) s.pos
      return { x := .ret [], ty := .unit }
    throw s!"the form {w} at {s.pos}"
end

/-- What the reader has words for, seen from outside of a function: parameters and a result of one word. `ts`: the types that its type
parameters stand for in the copy `inst`. -/
def define (types : Std.HashMap String S) (x : S) (ts : List Ty := []) (inst : Nat := 0) : Except String Def := do
  let d := if x.head = "publish" then x.kids.getD 1 default else x
  let name := (d.kids.getD 1 default).word
  if d.head != "defn" then throw "not a function"
  let gs := genNames d
  if gs.length != ts.length || !ts.all known then throw "type parameters"
  let sub := gs.zip ts
  if d.expands then throw "it runs in the compiler"
  let eff := ((d.field ":eff").map (·.words)).getD []
  let params := ((d.field ":in").map S.kids).getD [] |>.map fun p => ((p.kids.getD 0 default).word, resolve types sub (typ' (p.kids.getD 1 default)))
  let out := resolve types sub (typ' (((d.field ":out").map (·.kids.getD 1 default)).getD default))
  for (p, t) in params do if (word t).isNone then throw s!"the type of the parameter {p}"
  if (word out).isNone && out != .unit then throw "the type of the result"
  return { name := if gs.isEmpty then name else instName name ts, sub, inst, d, params, out, pre := (d.field ":pre").isSome, raises := eff.contains "err" && !eff.contains "never", heap := !name.startsWith "drop%" && name != "dropa%" }

def Tab.fn (t : Tab) (f : Def) (c : Nat) : Except String Fun := do
  let env : Vars := f.params.zipIdx.map fun ((n, u), i) => (n, { a := some (.var (i + if f.heap then 2 else 1)), ty := u })
  let grow ← if isName f.out then match lay t.types f.out with | some (n, _) => pure (room n) | none => throw "the layout of the result" else pure 0
  let whole : M (Exp × Unit) := closed do
    for (x, (n, u)) in (((f.d.field ":in").map S.kids).getD []).zip f.params do
      for j in t.held.getD ((x.kids.getD 0 default).pos, f.copy c) [] do
        let .ref (.name s as) := u | throw s!"what the parameter {n} refers to"
        let some (false, [(_, fs, _)]) := shape t.types s as | throw s!"the layout of {s}"
        let some (g, .arr _, o) := fs[j]? | throw s!"field {j} of {s}"
        let a ← atomOf ((env.lookup n).getD default) 0
        let v ← push (.load u64 (← plus a o))
        modify fun s => { s with kept := ((a, g), v) :: s.kept }
    let r ← ex env.reverse ((f.d.field ":body").getD default) f.out
    if r.ty == .never then return (r.x, ())
    if r.ty != f.out then throw "the type of the result"
    let v ← take r
    let hs := (← get).hp.toList
    if !isName f.out then return (.ret (v.a.toList ++ hs), ())
    -- the result moves down to where the memory for values was free at the call
    copy (← atomOf v 0) (.var 0) (← size f.out 0) 0
    return (.ret (.var 0 :: hs), ())
  let ((x, _), _) ← (whole.run { n := f.params.length + (if f.heap then 2 else 1), hp := if f.heap then some (.var 1) else none, copy := f.copy c, name := f.name, sub := f.sub, raises := f.raises }).run t
  let more := if f.heap then [u64] else []
  let slot ← if (f.d.field ":slot").isNone then pure none else match t.vals.get? f.name with
    | some a => pure (some (BitVec.ofNat 64 (le t.file (a - 4 - t.base) 4)))
    | none => throw "where the word of its slot lies"
  return { slot, params := u64 :: more ++ f.params.filterMap (word ·.2), outs := (word f.out).toList ++ more, body := x, grow, raises := f.raises, heap := f.heap }

end Ki.Code.Read
