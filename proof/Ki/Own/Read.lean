import Ki.Read
import Ki.Own.Once
/-!
From the text of a program of Ki to the core with regions. Like `Ki.Read` it is taken on trust: what is said here of the meaning of a form.
Each function is taken once for each list of types it is used with. A name becomes the place of its variable (a level, counted from the
first one; in the core the number is counted from the last one). A variable that is written, or lent, lives in a cell of its own.

The regions of the text tell where memory is made and when it ends. Those in types are found again: each place in a type has a region
of its own, not known at first; each step says which must outlive which; what a function needs of the regions it is given is its signature.
A mistake in that finding is no danger, for the checker looks at what was found.
-/
namespace Ki.Own.Read
open Ki.Read (S)

/-- What a function of the core comes from: a definition with its type arguments, or a function g seen as one of type k. -/
inductive Src where | defn (n : String) (as : List T) | wrap (g : Src) (k : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- What a function takes and gives; every place for a region in it has its own number, from 1 to `n`. -/
structure Sch where
  sig : Sig
  /-- the names of its regions, each with the number of the place memory is made in -/
  makes : List (String × Nat)
  /-- the places of regions it says it makes memory in (false), or works the registers of (true) -/
  may : List (Bool × Nat) := []
  deriving Inhabited, Repr, DecidableEq

/-! Regions while a function is read: 0 is static, then the places of its signature, then those it opens, then those not known yet. -/
def opens : Nat := 1000000
def metas : Nat := 1000000000

/-- The regions named in `(alloc r)` (false) and `(mmio r)` (true). -/
def tolds (e : S) : List (Bool × String) :=
  e.kids.filterMap fun x => match x with | .l [.a "alloc" _, r] _ => some (false, r.word) | .l [.a "mmio" _, r] _ => some (true, r.word) | _ => none

/-- What is known of the regions of the function being read. -/
structure Reg where
  /-- how deep the opened ones are -/
  depth : Array Nat := #[]
  metas : Nat := 0
  /-- (a, b): a does not end before b -/
  overs : Array (Nat × Nat) := #[]
  /-- calls: the function, and what stands for its regions -/
  calls : Array (Nat × Array Nat) := #[]
  /-- the same where memory is made: the region the program names, and that taken for it, which must not end later. No checker can see that. -/
  makes : Array (Nat × Nat) := #[]
  /-- the regions memory is made in (false), and those of registers (true) -/
  told : Array (Bool × Nat) := #[]
  deriving Inhabited

structure St where
  datas : Array (Array (List T)) := #[]
  dataOf : Array (String × List T) := #[]
  dataAt : Std.HashMap (String × List T) Nat := {}
  sigs : Array Sig := #[]
  sigAt : Std.HashMap Sig Nat := {}
  fns : Array (Src × Sch) := #[]
  fnAt : Std.HashMap Src Nat := {}
  exts : List (String × Sig) := []
  reg : Reg := {}
  /-- while a signature is read: how many places it has, and the names at them -/
  slots : Option (Array String) := none
  /-- types that hold arrays as parts: these are of the region of the whole -/
  selfs : Std.HashMap String Bool := {}
  /-- the types of the expressions at a place of the text, without regions -/
  seen : Std.HashMap Nat (Option T) := {}

structure Tab where
  types : Std.HashMap String S := {}
  fns : Std.HashMap String S := {}

abbrev M := ReaderT Tab (StateT St (Except String))

inductive Kind where
  /-- the value itself -/
  | plain
  /-- it lives in a cell: the variable is what owns that -/
  | cell
  deriving DecidableEq

structure Var where
  /-- its level -/
  l : Nat
  t : T
  kind : Kind := .plain

structure C where
  /-- how many variables there are -/
  n : Nat := 0
  vars : List (String × Var) := []
  /-- the types of the variables of the loop around, where `recur` may stand -/
  loop : Option (List T) := none
  tys : List (String × T) := []
  /-- the regions with names -/
  rgns : List (String × Nat) := []
  /-- how many regions are open -/
  d : Nat := 0
  /-- structs taken apart while a part of them is lent (`slice`, `split`): the variable each was, what its parts are called, their types, and where they begin (the first is the last variable) -/
  opened : List (Nat × List String × List T × Nat) := []

/-- An expression and its type; none: it never gives a value. -/
abbrev X := E × Option T

def u8 : T := .num 8 false
def u64 : T := .num 64 false

def base (w : String) : Option T := match w with
  | "u8" => some u8 | "u16" => some (.num 16 false) | "u32" => some (.num 32 false) | "u64" => some u64
  | "i8" => some (.num 8 true) | "i16" => some (.num 16 true) | "i32" => some (.num 32 true) | "i64" => some (.num 64 true)
  | "f16" => some (.float 16) | "f32" => some (.float 32) | "f64" => some (.float 64)
  | "bool" => some .bool | "unit" | "never" => some .unit | "str" => some (.arr u8) | _ => none

def _root_.Ki.Own.T.show (st : St) : T → String
  | .num w s => (if s then "i" else "u") ++ toString w
  | .bool => "bool" | .unit => "unit" | .float w => s!"f{w}"
  | .ref u r t => s!"({if u then "&!" else "&"} {r} {t.show st})" | .arr t => s!"(arr {t.show st})" | .own t => s!"(own {t.show st})"
  | .data k rs => s!"({((st.dataOf[k]?).map (·.1)).getD "?"} {rs})" | .fn k => s!"fn{k}"

def fail {α} (s : S) (m : String) : M α := throw s!"{m} at {s.pos}"
def wrong {α} (s : S) (t want : T) : M α := do let st ← get; fail s s!"{t.show st} where {want.show st} is wanted"

def S.nth (s : S) (i : Nat) : S := s.kids.getD i default
def _root_.Ki.Read.S.rgns (d : S) : List String := ((d.field ":rgn").map fun g => g.kids.map S.word).getD []
/-- The type in `(name type)`, or in a type by itself. -/
def S.typed (t : Tab) (s : S) : S := match s with
  | .l [.a w _, u] _ => if ["arr", "own", "&", "&!"].contains w || ((t.types.get? w).map fun d => !d.gens.isEmpty || !d.rgns.isEmpty).getD false then s else u
  | _ => s

def order (es : List T) : List T := (es.eraseDups.map fun e => (reprStr e, e)).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2)

/-! ### Regions -/

def onReg (f : Reg → Reg) : M Unit := modify fun st => { st with reg := f st.reg }
/-- A region not known yet, or a new place of a signature, which has the name w. -/
def freshR (w : String := "") : M Nat := do
  let st ← get
  match st.slots with
  | some ws => set { st with slots := some (ws.push w) }; return ws.size + 1
  | none => set { st with reg := { st.reg with metas := st.reg.metas + 1 } }; return metas + st.reg.metas
def over (a b : Nat) : M Unit := unless a = b do onReg fun g => { g with overs := g.overs.push (a, b) }
def same (a b : Nat) : M Unit := do over a b; over b a
def tell (io : Bool) (a : Nat) : M Unit := onReg fun g => { g with told := g.told.push (io, a) }
def makes (a b : Nat) : M Unit := do over a b; onReg fun g => { g with makes := g.makes.push (a, b) }
def openR (d : Nat) : M Nat := do
  let k := (← get).reg.depth.size
  onReg fun g => { g with depth := g.depth.push d }
  return opens + k

/-- The regions in a type, one for each place. -/
def _root_.Ki.Own.T.regions : T → List Nat
  | .ref _ r t => r :: t.regions | .arr t | .own t => t.regions | .data _ rs => rs | _ => []
/-- The type with other regions, given one for each place. -/
def T.with : T → List Nat → T × List Nat
  | .ref u _ t, r :: rs => let (t, rs) := T.with t rs; (.ref u r t, rs)
  | .arr t, rs => let (t, rs) := T.with t rs; (.arr t, rs) | .own t, rs => let (t, rs) := T.with t rs; (.own t, rs)
  | .data k qs, rs => (.data k (rs.take qs.length), rs.drop qs.length)
  | t, rs => (t, rs)
/-- With regions 1, 2, ... in the places; and those that were there. -/
def canon (as : List T) : List T × List Nat :=
  let (_, bs) := as.foldl (fun (n, bs) a => let k := a.regions.length; (n + k, bs ++ [(T.with a ((List.range k).map (n + 1 + ·))).1])) (0, [])
  (bs, as.flatMap T.regions)
def renew (t : T) : M T := return (T.with t (← t.regions.mapM fun _ => freshR)).1
def T.map (f : Nat → Nat) (t : T) : T := (T.with t (t.regions.map f)).1

/-- Two types that are the same but for regions: the regions must be the same too. -/
def sameT (s : S) (a b : T) : M Unit := do
  if a.bare != b.bare then wrong s a b
  for (x, y) in a.regions.zip b.regions do same x y

/-! ### Types -/

/-- Does a value of the type n hold arrays as parts, itself or something it names? -/
partial def holdsArr (tb : Tab) (seen : List String) (n : String) : Bool :=
  if seen.contains n then false else match tb.types.get? n with
  | none => false
  | some d => match d.field ":body" with
    | some b =>
      let parts := if b.head = "struct" then (b.kids.drop 1).map (S.nth · 1) else if b.head = "enum" then (b.kids.drop 1).flatMap fun v => v.kids.drop 1 else [b]
      parts.any fun p => p.head = "arr" || p.word = "str" || p.words.any (holdsArr tb (n :: seen))
    | none => false
def holdsArrM (n : String) : M Bool := do
  match (← get).selfs.get? n with
  | some b => return b
  | none => let b := holdsArr (← read) [] n; modify fun st => { st with selfs := st.selfs.insert n b }; return b

/-- What names stand for in a type: type parameters; regions (none: every place has one of its own) and that of the whole. -/
structure Names where
  ts : List (String × T) := []
  rs : Option (List (String × Nat)) := none
  self : Nat := 0
  /-- do the regions in type parameters have places of their own too? -/
  anew : Bool := false
  /-- the name of the region of the reference around: that of the arrays in what it leads to -/
  host : String := ""

def Names.rgn (m : Names) (w : String) : M Nat := do
  if w = "static" then return 0
  match m.rs with | some l => return (l.lookup w).getD 0 | none => freshR w

mutual
/-- The type s. -/
partial def ty (m : Names) (s : S) : M T := do
  match s with
  | .a w _ => match m.ts.lookup w with
    | some t => if m.anew || m.rs.isNone && !t.regions.isEmpty && (← get).slots.isNone then renew t else return t
    | none => match base w with | some t => return t | none => named m s w []
  | .l xs _ => match xs with
    | .a "&" _ :: r => let w := if r.length > 1 then (r.headD default).word else ""; return .ref false (← m.rgn w) (← ty { m with host := w } (r.getLastD default))
    | .a "&!" _ :: r => let w := if r.length > 1 then (r.headD default).word else ""; return .ref true (← m.rgn w) (← ty { m with host := w } (r.getLastD default))
    | .a "arr" _ :: r => return .arr (← ty m (r.headD default))
    | [.a "own" _, t] => return .own (← ty m t)
    | .a "refine" _ :: b :: _ => ty m (S.nth b 1)
    | [.a "fn" _, ps, o] => fnTy m ps o (.l [] 0)
    | .a "->" _ :: r => match r.takeWhile (fun x => !x.word.startsWith ":") with
      | [ps, o] => fnTy m ps o (.l [] 0)
      | [ps, o, e] | [_, ps, o, e] => fnTy m ps o e
      | _ => fail s "a type"
    | .a w _ :: r => named m s w r
    | _ => fail s "a type"
partial def fnTy (m : Names) (ps o e : S) : M T := do
  let t ← read
  let old := (← get).slots
  modify fun st => { st with slots := some #[] }
  let m := { m with rs := none, anew := true }
  let ps ← ps.kids.mapM fun p => ty m (S.typed t p)
  let k := (((← get).slots).getD #[]).size
  let o ← ty m (S.typed t o)
  let ws := ((← get).slots).getD #[]
  modify fun st => { st with slots := old }
  -- what is given back may be of what is given, where the names are the same
  let outl := (List.range k).flatMap fun i => (List.range (ws.size - k)).filterMap fun j => if ws[i]! != "" && ws[i]! = ws[k + j]! then some (i + 1, k + j + 1) else none
  return .fn (← sig { rn := ws.size, ps, out := o, errs := order (← errs m e), effs := effsOf e, outl, told := placesOf ws e })
/-- The errors in a list of effects. -/
partial def errs (m : Names) (e : S) : M (List T) :=
  e.kids.filterMapM fun x => match x with | .l [.a "err" _, t] _ => (fun t => some t.bare) <$> ty { m with rs := some [] } t | _ => return none
/-- The other effects; those of a region go with that. -/
partial def effsOf (e : S) : List String :=
  ((e.kids.filterMap fun x => match x with | .a w _ => some w | .l (.a "err" _ :: _) _ | .l (.a "alloc" _ :: _) _ | .l (.a "mmio" _ :: _) _ => none | x => some x.head).eraseDups).mergeSort (· ≤ ·)
/-- The places of the regions named in `(alloc r)` (false) and `(mmio r)` (true); ws: the names of the places. -/
partial def placesOf (ws : Array String) (e : S) : List (Bool × Nat) :=
  (tolds e).flatMap fun (io, r) => (List.range ws.size).filterMap fun i => if ws[i]! = r || ws[i]! = "^" ++ r then some (io, i + 1) else none
partial def sig (g : Sig) : M Nat := do
  let st ← get
  match st.sigAt.get? g with
  | some k => return k
  | none => modifyGet fun st => (st.sigs.size, { st with sigs := st.sigs.push g, sigAt := st.sigAt.insert g st.sigs.size })
/-- The declared type n with regions and types r. Its regions in the core: those it names, that of the arrays it holds, those in its type arguments. -/
partial def named (m : Names) (s : S) (n : String) (r : List S) : M T := do
  let d ← match (← read).types.get? n with
    | some d => pure d
    | none => if n = "oom" then pure (.l [.a "deftype" 0, .a "oom" 0, .a ":body" 0, .l [.a "struct" 0] 0] 0) else fail s s!"the type {n}"
  let gs := d.gens
  if r.length < gs.length then fail s s!"the type {n}"
  let as ← (r.drop (r.length - gs.length)).mapM (ty m)
  let given := r.take (r.length - gs.length)
  let rs ← d.rgns.zipIdx.mapM fun (_, i) => match given[i]? with | some w => m.rgn w.word | none => if m.rs.isSome then pure m.self else freshR
  dataT m s n d rs as
partial def dataT (m : Names) (s : S) (n : String) (d : S) (rs : List Nat) (as : List T) : M T := do
  let gs := d.gens
  let body := (d.field ":body").getD default
  if body.head != "struct" && body.head != "enum" then return ← ty { ts := gs.zip as, rs := if m.rs.isSome || !rs.isEmpty then some (d.rgns.zip rs) else none, self := m.self } body
  let self ← do if ← holdsArrM n then (if m.rs.isSome then pure [m.self] else do pure [← freshR (if m.host = "" then "" else "^" ++ m.host)]) else pure []
  let (cas, slots) := canon as
  let all := rs ++ self ++ slots
  if let some k := (← get).dataAt.get? (n, cas) then return .data k all
  let k := (← get).datas.size
  modify fun st => { st with datas := st.datas.push #[], dataOf := st.dataOf.push (n, cas), dataAt := st.dataAt.insert (n, cas) k }
  let q := d.rgns.length
  let m : Names := { ts := gs.zip (cas.map (T.map (· + q + self.length))), rs := some (d.rgns.zipIdx.map fun (w, i) => (w, i + 1)), self := if self.isEmpty then 0 else q + 1 }
  let vs ← if body.head = "struct" then (fun x => [x]) <$> (body.kids.drop 1).mapM fun f => part m (S.nth f 1)
    else (body.kids.drop 1).mapM fun v => match v with | .a .. => pure [] | _ => (v.kids.drop 1).mapM (part m)
  modify fun st => { st with datas := st.datas.set! k vs.toArray }
  return .data k all
/-- A part of a value: an array in it is a reference to that. -/
partial def part (m : Names) (s : S) : M T := do
  match ← ty m s with | .arr t => return .ref true m.self (.arr t) | t => return t
end

/-- May values of the type be copied? -/
partial def copies (st : St) (seen : List Nat) : T → Bool
  | .ref u _ _ => !u | .own _ => false | .arr t => copies st seen t
  | .data k _ => seen.contains k || ((st.datas[k]?).getD #[]).all fun ts => ts.all (copies st (k :: seen))
  | _ => true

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
  | .a w _, t => if gs.contains w && (m.lookup w).isNone then return (w, ← renew t) :: m else return m
  | .l (.a w _ :: r) _, t =>
    if w = "&" || w = "&!" then match t with | .ref _ _ (.own t) | .ref _ _ t | .own t => return ← unify gs (r.getLastD default) t m | _ => return m
    if w = "arr" then match t with | .arr t | .ref _ _ (.arr t) => return ← unify gs (r.headD default) t m | _ => return m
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
    | .data k rs =>
      let some (n, as) := (← get).dataOf[k]? | return m
      if n != w || r.length < as.length then return m
      -- (the regions of the type arguments are the last ones)
      let regs := rs.drop (rs.length - (as.flatMap T.regions).length)
      let mut m := m
      for (p, t) in (r.drop (r.length - as.length)).zip as do m ← unify gs p (t.sub regs) m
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
  | .sw r k i as d _ => .sw r k i (arms as) (endAs t d) t
  | .region b => .region (endAs t b) | .split i j b => .split i j (endAs t b) | .borrow u i b => .borrow u i (endAs t b)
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

/-- The variable at level l, of type t, as one of the type wanted. A reference is given as one of a region still to be found. -/
def fit (s : S) (c : C) (l : Nat) (t : T) (want : Option T) : M X := do
  let v : E := .leaf (.var (c.ix l))
  let weak := fun (c : C) (l : Nat) (r : Nat) (a : T) (u : Bool) (q : Nat) => do over r q; return (E.leaf (.weak u q (c.ix l)), some (T.ref u q a))
  match t, want with
  | .ref u r a, none => weak c l r a u (← freshR)
  | t, none => return (v, some t)
  | .ref u r a, some w => match w with
    | .ref v q b =>
      if (u || !v) && a.bare = b.bare then
        sameT s a b; over r q
        return (.leaf (.weak v q (c.ix l)), some w)
      else match a with
      | .own a' | .ref true _ a' =>
        if (u || !v) && a'.bare = b.bare then
          sameT s a' b; over r q
          leafE c (.through (c.ix l)) fun c l => return (.leaf (.weak v q (c.ix l)), some w)
        else wrong s t w
      | _ => wrong s t w
    | _ => wrong s t w
  | t, some w => sameT s t w; return (v, some w)
/-- The same for a step. -/
def fitE (s : S) (c : C) (e : Leaf) (t : T) (want : Option T) : M X := do
  match t, want with
  | .ref .., _ => leafE c e fun c l => fit s c l t want
  | _, none => return (.leaf e, some t)
  | _, some w => sameT s t w; return (.leaf e, some w)

/-- Follow references until `ok` says that what is referred to is what is sought. -/
partial def peel (s : S) (c : C) (l : Nat) (t : T) (ok : T → Bool) (k : C → Nat → T → M X) : M X := do
  match t with
  | .ref u r a =>
    if ok a then return ← k c l t
    match a with
    | .ref true _ b | .own b => leafE c (.through (c.ix l)) fun c l => peel s c l (.ref u r b) ok k
    | .ref false _ _ => leafE c (.load (c.ix l)) fun c l => peel s c l a ok k
    | _ => fail s s!"{t.show (← get)} is no reference to what is wanted"
  | _ => fail s s!"{t.show (← get)} is no reference"
/-- The type `peel` comes to. -/
partial def peelT (t : T) (ok : T → Bool) : Option T := match t with
  | .ref u r a => if ok a then some t else match a with
    | .ref true _ b | .own b => peelT (.ref u r b) ok | .ref false _ _ => peelT a ok | _ => none
  | _ => none
def _root_.Ki.Own.T.isArr : T → Bool | .arr _ => true | _ => false
def _root_.Ki.Own.T.isData : T → Bool | .data .. => true | _ => false
def _root_.Ki.Own.T.isRef : T → Bool | .ref .. => true | _ => false
def _root_.Ki.Own.T.inner : T → T | .ref _ _ t | .own t | .arr t => t | t => t
/-- What is behind all references. -/
def T.core : T → T | .ref _ _ t | .own t => T.core t | t => t

/-- Is the variable written, or lent, in s? -/
partial def lent (w : String) (s : S) : Bool := match s with
  | .l (.a h _ :: .a m _ :: r) _ => (h = "borrow!" || h = "borrow" || h = "set!" || h = "swap!" || h = "." || h = "grow!") && m = w || r.any (lent w)
  | .l xs _ => xs.any (lent w)
  | _ => false

/-- A new variable w with the value at level l, seen in `body`. -/
def newVar (c : C) (w : String) (l : Nat) (t : T) (body : S) (k : C → M X) : M X :=
  match t with
  | .ref .. | .own _ => k (c.add w { l, t })
  | _ => if lent w body then leafE c (.new true none t (c.ix l)) fun c l => k (c.add w { l, t, kind := .cell }) else k (c.add w { l, t })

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
def fnNo (src : Src) (g : Sch) : M Nat := do
  match (← get).fnAt.get? src with
  | some i => return i
  | none => modifyGet fun st => (st.fns.size, { st with fns := st.fns.push (src, g), fnAt := st.fnAt.insert src st.fns.size })

/-- What a definition takes and gives, for the type arguments as, whose regions are 1, 2, ... -/
def schOf (d : S) (as : List T) : M Sch := do
  let old := (← get).slots
  modify fun st => { st with slots := some ((as.flatMap T.regions).toArray.map fun _ => "") }
  let m : Names := { ts := d.gens.zip as }
  let ps ← (((d.field ":in").map S.kids).getD []).mapM fun p => ty m (S.nth p 1)
  let out ← ty m (match d.field ":out" with | some (.l [.a _ _, t] _) => t | _ => default)
  let e := (d.field ":eff").getD (.l [] 0)
  let es ← errs m e
  let makes ← d.rgns.mapM fun w => return (w, ← freshR w)
  let ws := ((← get).slots).getD #[]
  modify fun st => { st with slots := old }
  return { sig := { rn := ws.size, ps, out, errs := order es, effs := effsOf e, outl := [] }, makes, may := placesOf ws e }

/-- The definition n as a function of the core, for the type arguments as; what stands for its regions. -/
def target (d : S) (n : String) (as : List T) : M (Nat × Sch × Array Nat) := do
  let (cas, regs) := canon as
  let src := Src.defn n cas
  let (f, g) ← match (← get).fnAt.get? src with
    | some i => pure (i, ((← get).fns[i]!).2)
    | none => let g ← schOf d cas; pure (← fnNo src g, g)
  let rest ← (List.range (g.sig.rn - regs.length)).mapM fun _ => freshR
  let inst := (regs ++ rest).toArray
  onReg fun r => { r with calls := r.calls.push (f, inst) }
  return (f, g, inst)

/-- The regions at the places in t that p gives the name r; that of the whole for arrays. -/
partial def regsOf (tb : Tab) (r : String) (p : S) (t : T) : List Nat := match p, t with
  | .l (.a w _ :: ps) _, t =>
    if w = "&" || w = "&!" then match t with
      | .ref _ q a =>
        let inner := regsOf tb r (ps.getLastD default) a
        if (ps.headD default).word = r && ps.length > 1 then match (ps.getLastD default), a with
          | .a n _, .data _ rs => if holdsArr tb [] n then rs.getLastD q :: inner else q :: inner
          | .l (.a n _ :: _) _, .data _ rs => if holdsArr tb [] n then (rs[(((tb.types.get? n).map S.rgns).getD []).length]?).getD q :: inner else q :: inner
          | _, _ => q :: inner
        else inner
      | _ => []
    else if w = "arr" || w = "own" then regsOf tb r (ps.headD default) t.inner
    else match t with
      | .data _ rs => (ps.zip rs).filterMap fun (p, q) => if p.word = r then some q else none
      | _ => []
  | _, _ => []

/-- A step from what a reference leads to. -/
inductive Stp where | field (f : String) | at (l : Nat)
  deriving BEq

/-- A place: the variable it starts from (a reference, or what owns a cell) and the way. -/
structure Pl where
  l : Nat
  t : T
  way : List Stp := []
  /-- the machine reads also what the value there leads to, before the operands that come after -/
  whole : Bool := false

/-- The type of part f of what t refers to. -/
def fieldT (s : S) (t : T) (f : String) : M (Nat × T) := do
  let .ref u r (.data d rs) := t | fail s "a field"
  let some (n, _) := (← get).dataOf[d]? | fail s "a field"
  let some i := (((← read).types.get? n).map fieldsOf).bind (·.idxOf? f) | fail s s!"the field {f}"
  let some ft := ((← get).datas[d]?).bind fun vs => (vs[0]?).bind (·[i]?) | fail s s!"the field {f}"
  return (i, .ref u r (ft.sub rs))

/-- Go the way from a reference. -/
partial def walk (s : S) (c : C) (l : Nat) (t : T) (way : List Stp) (k : C → Nat → T → M X) : M X := do
  match way with
  | [] => k c l t
  | .field f :: way => peel s c l t T.isData fun c l t => do
    let (i, u) ← fieldT s t f
    leafE c (.field (c.ix l) i) fun c l => walk s c l u way k
  | .at m :: way => peel s c l t T.isArr fun c l t => match t with
    | .ref u r (.arr a) => leafE c (.at (c.ix l) (c.ix m)) fun c l => walk s c l (.ref u r a) way k
    | _ => fail s "an array"
def walkT (s : S) (t : T) : List Stp → M T
  | [] => return t
  | .field f :: way => do
    let some t := peelT t T.isData | fail s "a field"
    walkT s (← fieldT s t f).2 way
  | .at _ :: way => do
    let some (.ref u r (.arr a)) := peelT t T.isArr | fail s "an array"
    walkT s (.ref u r a) way
/-- The place as a reference to it. -/
def Pl.ty (s : S) (p : Pl) : M T := walkT s (match p.t with | .own a => .ref true 0 a | t => t) p.way

/-- A reference to the place, for as long as k takes; what k gives is not of it. -/
def withRef (s : S) (c : C) (p : Pl) (u : Bool) (k : C → Nat → T → M X) : M X := do
  match p.t with
  | .ref false _ _ => walk s c p.l p.t p.way k
  | .ref true _ a | .own a =>
    let r ← openR (c.d + 1)
    let (e, t) ← walk s { c.up with d := c.d + 1 } c.n (.ref u r a) p.way k
    return (.borrow u (c.ix p.l) e, t)
  | _ => fail s "a place"
/-- Is a pointer read on the way to the place (whole: and to what the value there leads to)? The machine reads it before the operands that come after. -/
partial def early (s : S) (p : Pl) (whole : Bool) : M Bool := do
  let rec go (t : T) : List Stp → M Bool
    | [] => return whole && match t.inner with | .own _ | .ref .. => true | _ => false
    | .field f :: way => do
      let some u := peelT t T.isData | fail s "a field"
      if u != t then return true
      go (← fieldT s u f).2 way
    | .at _ :: way => do
      let some u := peelT t T.isArr | fail s "an array"
      if u != t then return true
      match u with | .ref v r (.arr a) => go (.ref v r a) way | _ => fail s "an array"
  match p.t with
  | .own a => go (.ref true 0 a) p.way
  | t => go t p.way
/-- What k gives, computed while each of the places is lent: nothing it does may change one of them. The way to each is gone first, as the machine does. hs: the last one first. -/
def held (c : C) (hs : List Pl) (k : C → M X) : M X := go c hs.reverse
where go (c : C) : List Pl → M X
  | [] => k c
  | p :: r => do
    let q ← openR (c.d + 1)
    let c' := { c.up with d := c.d + 1 }
    let (e, t) ← match p.t with
      | .ref _ _ a | .own a => match p.whole, p.way.getLast? with
        -- (which element it is, is looked at last)
        | false, some (.at _) => walk default c' c.n (.ref false q a) p.way.dropLast fun c l t => peel default c l t T.isArr fun c _ _ => go c r
        | whole, _ => walk default c' c.n (.ref false q a) p.way fun c l t => match t with
          | .ref _ _ (.own _) | .ref _ _ (.ref ..) => if whole then leafE c (.through (c.ix l)) fun c _ => go c r else go c r
          | _ => go c r
      | _ => go c' r
    return (.borrow false (c.ix p.l) e, t)
/-- The place as a value: what it starts from is given for it. -/
def takeRef (s : S) (c : C) (p : Pl) (k : C → Nat → T → M X) : M X := walk s c p.l p.t p.way k

/-- What is asked only for a type leaves nothing behind. -/
def dry {α} (x : M α) : M α := do
  let g := (← get).reg
  let a ← x
  modify fun st => { st with reg := { g with metas := st.reg.metas, depth := st.reg.depth } }
  return a

/-- Regions that t is of outlive r. -/
def allOver (t : T) (r : Nat) : M Unit := do for q in t.regions do over q r

/-- What is given for a parameter: a value, or a place that is lent for the call. -/
inductive Arg where | val (l : Nat) (t : T) | lend (p : Pl) (u : Bool)

/-- Does s name a place that something may be lent of? -/
partial def isPlace (c : C) (s : S) : Bool := match s with
  | .a w _ => match c.vars.lookup w with | some v => v.kind = .cell || v.t.isRef || (match v.t with | .own _ => true | _ => false) | none => false
  | .l (.a "." _ :: _) _ | .l (.a "at" _ :: _) _ => true
  | _ => false

/-- References to several parts of what l refers to, apart from each other. -/
partial def split (s : S) (c : C) (l : Nat) (t : T) (items : List (Nat × List Stp)) (got : List (Nat × Nat × T)) (k : C → List (Nat × Nat × T) → M X) : M X := do
  match items with
  | [] => k c got
  | [(i, way)] => walk s c l t way fun c l t => k c ((i, l, t) :: got)
  | (_, st :: _) :: _ =>
    if items.all fun (_, w) => w.head? == some st then
      return ← walk s c l t [st] fun c l t => split s c l t (items.map fun (i, w) => (i, w.drop 1)) got k
    peel s c l t T.isData fun c l t => do
      let .ref u r (.data d rs) := t | fail s "a field"
      let ts := ((((← get).datas[d]?).bind (·[0]?)).getD []).map fun t => T.ref u r (t.sub rs)
      let c' := c.up ts.length
      let mut groups : List (Nat × List (Nat × List Stp)) := []
      for (i, w) in items do
        let some (.field f) := w.head? | fail s "lent twice"
        let (j, _) ← fieldT s t f
        groups := match groups.lookup j with
          | some g => groups.map fun (a, b) => if a = j then (a, g ++ [(i, w.drop 1)]) else (a, b)
          | none => groups ++ [(j, [(i, w.drop 1)])]
      let rec go (c : C) (got : List (Nat × Nat × T)) : List (Nat × List (Nat × List Stp)) → M X
        | [] => k c got
        | (j, g) :: r => split s c (c'.n - 1 - j) (ts.getD j default) g got fun c got => go c got r
      let (e, te) ← go c' got groups
      let u' := te.getD .unit
      return (.sw true d (c.ix l) (.arm (endAs u' e) .nil) (.halt u') u', te)
  | _ => fail s "lent twice"

/-- The arguments as variables, what is lent for as long as k takes. -/
partial def lendAll (s : S) (c : C) (as : List Arg) (k : C → List (Nat × T) → M X) : M X := do
  let items := as.zipIdx.filterMap fun (a, i) => match a with | .lend p u => some (i, p, u) | _ => none
  let rec go (c : C) (got : List (Nat × Nat × T)) : List (Nat × Pl × Bool) → M X
    | [] => k c (as.zipIdx.map fun (a, i) => match a with | .val l t => (l, t) | _ => (got.lookup i).getD default)
    | (i, p, u) :: r => do
      let mine := (i, p, u) :: r.filter fun (_, q, _) => q.l = p.l
      if mine.length > 1 && mine.any (·.2.2) then
        withRef s c { p with way := [] } true fun c l t => split s c l t (mine.map fun (i, p, _) => (i, p.way)) got fun c got => go c got (r.filter fun (_, q, _) => q.l != p.l)
      else withRef s c p u fun c l t => go c ((i, l, t) :: got) r
  go c [] items

def canCopy (t : T) : M Bool := return copies (← get) [] t

/-! ### Expressions -/

mutual
/-- s, as a value of the type wanted; without one the type is its own. -/
partial def ex (c : C) (s : S) (want : Option T) : M X := do
  let tb ← read
  match s with
  | .a w _ =>
    if let some v := c.vars.lookup w then
      if v.kind = .plain then return ← fit s c v.l v.t want
      if ← canCopy v.t then return ← withRef s c ⟨v.l, .own v.t, [], false⟩ false fun c l _ => fitE s c (.load (c.ix l)) v.t want
      return ← fitE s c (.unbox (c.ix v.l)) v.t want
    if let some n := w.toInt? then
      match want with
      | some (.num b g) => return (.leaf (.lit b g n), want)
      | none => fail s s!"a number without a type"
      | some t => wrong s (.num 0 false) t
    -- a type of closures that no closure was made for has no values
    if w = "%never" then return (.halt (want.getD .unit), want)
    if w = "true" || w = "false" then return ← fitE s c (.bit (w = "true")) .bool want
    if w.startsWith "\"" then return ← fitE s c (.str (bytes w)) (.ref false 0 (.arr u8)) want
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
      let as := (canon (d.gens.map fun g => (m.lookup g).getD .unit)).1
      let k ← match want with
        | some (.fn k) => pure k
        | _ => do
          -- its own type
          let .fn k ← fnTy { ts := d.gens.zip as } ((d.field ":in").getD (.l [] 0)) (S.nth ((d.field ":out").getD default) 1) ((d.field ":eff").getD (.l [] 0)) | fail s "a function"
          pure k
      let some h := (← get).sigs[k]? | fail s "a function"
      return ← fitE s c (.fn (← fnNo (.wrap (.defn w as) k) { sig := h, makes := [], may := h.told }) k) (.fn k) want
    match w.splitOn "." with
    | [n, v] => if tb.types.contains n then return ← make c s n (some v) [] want
    | _ => pure ()
    fail s s!"the word {w}"
  | .l [] _ => fitE s c .unit .unit want
  | .l (.l (.a "rgn" _ :: f :: rs) _ :: xs) p => call c (.l (f :: xs) p) (some (rs.map S.word)) want
  | .l (h :: xs) _ =>
  let w := h.word
  if w = "" || w != "len" && (c.vars.lookup w).isSome then
    return ← place c h fun c p => do
      let go := fun (c : C) (l : Nat) (t : T) => do
        let .fn k := t | fail s "a call of what is no function"
        let some g := (← get).sigs[k]? | fail s "a function"
        if g.ps.length != xs.length then fail s "a call"
        let inst ← (List.range g.rn).mapM fun _ => freshR
        for (a, b) in g.outl do over (rg inst a) (rg inst b)
        for (io, a) in g.told do tell io (rg inst a)
        let given := g.out.regions
        argVals c (xs.zip g.ps |>.map fun (x, t) => (x, t.sub inst, match t with | .ref u r _ => if given.contains r then none else some u | _ => none)) fun c as => lendAll s c as fun c ls =>
          fits s c (ls.zip (g.ps.map (T.sub inst))) fun c ls => out s c (.callv (c.ix l) inst (ls.map c.ix)) (g.out.sub inst) want
      match p.t, p.way with
      | .own (.fn k), [] => withRefV s c p fun c l => go c l (.fn k)
      | _, _ => withRefV s c p fun c l => do go c l (← p.ty s).inner
  -- a program may have a function of its own with this name
  match if w = "at" && (← read).fns.contains w then "" else w, xs with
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
  | "the", [u, x] => let t ← ty { ts := c.tys } u; into s c x t want
  | "if", [x, a, b] => val c x (some .bool) fun c l _ => do
      let (a, b, t) ← two s c a b want
      return (.ite (c.ix l) a b, t)
  | "and", _ => both c xs true want s
  | "or", _ => both c xs false want s
  | "not", [x] => val c x (some .bool) fun c l _ => leafE c (.bit false) fun c m => fitE s c (.eqb .eq (c.ix l) (c.ix m)) .bool want
  | "loop", .l bs _ :: r =>
    let b := r.getLastD default
    vals c (bs.map fun x => (S.nth x 1, none)) fun c ls ts => do
      -- the variables of the loop are of regions that all rounds agree on
      let ts' ← ts.mapM renew
      fits s c (ls.zip ts |>.zip ts') fun c ls => do
        let n := ts.length
        let c' := { c.up n with loop := some ts' }
        let rec go6 (c : C) : List ((S × T) × Nat) → M X
          | [] => ex c b want
          | ((x, t), i) :: r => newVar c (S.head x) (c'.n - 1 - i) t b (go6 · r)
        let (e, t) ← go6 c' (bs.zip ts').zipIdx
        return (.loop (ls.map c.ix) e, t)
  | "recur", _ =>
    let some ts := c.loop | fail s "recur outside the end of a loop"
    if ts.length != xs.length then fail s "recur"
    vals c (xs.zip (ts.map some)) fun c ls us => fits s c (ls.zip us |>.zip ts) fun c ls => return (.recur (ls.map c.ix) (want.getD .unit), want)
  | "len", [a] => place c a fun c p => withRef s c p false fun c l t => peel a c l t T.isArr fun c l _ => fitE s c (.len (c.ix l)) u64 want
  | "get", [_, _] | "take%", [_, _] => place c (.l (.a "at" s.pos :: xs) s.pos) fun c p => withRef s c p false fun c l t => fitE s c (.load (c.ix l)) t.inner want
  | "at", [_, _] => place c s fun c p => takeRef s c p fun c l t => fit s c l t want
  | "set-at", [a, i, x] => place c (.l [.a "at" s.pos, a, i] s.pos) fun c p => put s c p x want
  | "set!", [p, x] => place c p fun c p => put s c p x want
  | "swap!", [p, x] => place c p fun c p => do
    let t := (← p.ty s).inner
    valT c x t (hs := if ← early s p false then [p] else []) fun c m => withRef s c p true fun c l _ => fitE s c (.swap (c.ix l) (c.ix m)) t want
  | "new-arr", [r, n, x] => do
    let el := match want with | some (.ref _ _ (.arr t)) => some t | _ => none
    val c n (some u64) fun c l _ => fill c x el fun c m t => memory s c fun c => do
        let v ← made s c r.word
        allOver t v
        fitE s c (.newArr false (some v) t (c.ix l) (m c)) (.ref true v (.arr t)) want
  | "arr-of", u :: xs => do
    let t ← ty { ts := c.tys } u
    vals c (xs.map (·, some t)) fun c ls ts => fits s c (ls.zip ts |>.map (·, t)) fun c ls => do
      allOver t 0
      fitE s c (.arrOf 0 t (ls.map c.ix)) (.ref true 0 (.arr t)) want
  | "region", _ =>
    let run := fun (c : C) (r b : S) => do
      let id ← openR (c.d + 1)
      let (e, t) ← ex { c with d := c.d + 1, rgns := (r.word, id) :: c.rgns } b want
      return (E.region e, t)
    match xs with
    | [r, b] => run c r b
    | _ => fail s "region"
  | "new", [r, x] => do
    val c x (← (match want with | some (.ref _ _ t) => some t | _ => none).mapM renew) fun c l t => memory s c fun c => do
      let v ← made s c r.word
      allOver t v
      fitE s c (.new false (some v) t (c.ix l)) (.ref true v t) want
  | ".", [_, _] => place c s fun c p => takeRef s c p fun c l t => match t with
    | .ref u r (.ref true _ (.arr a)) => fitE s c (.through (c.ix l)) (.ref u r (.arr a)) want
    | .ref u r (.own a) => match want with
      | some (.ref _ _ (.own _)) => fit s c l t want
      | _ => fitE s c (.through (c.ix l)) (.ref u r a) want
    | _ => fit s c l t want
  | "deref", [a] => place c a fun c p => do
    match (← p.ty s).inner with
    | .arr _ | .ref true _ _ => takeRef s c p fun c l t => fit s c l t want
    | _ => withRef s c p false fun c l t => fitE s c (.load (c.ix l)) t.inner want
  | "borrow", [p, .a b _, e] => lend c p b false e want
  | "borrow!", [p, .a b _, e] => lend c p b true e want
  | "slice", [a, o, n, .a r _, e] => place c a fun c p => do
    let u := (← p.ty s) matches .ref true ..
    val c o (some u64) fun c i _ => val c n (some u64) fun c j _ => openTo s c p fun c p => withRef s c p u fun c l t => peel a c l t T.isArr fun c l t =>
      leafE c (.slice (c.ix l) (c.ix i) (c.ix j)) fun c m => ex (c.add r { l := m, t }) e want
  | "slice-as", [u, a, o, n, .a w _, e] => place c a fun c p => do
    let u ← ty { ts := c.tys } u
    let q := (← p.ty s) matches .ref true ..
    val c o (some u64) fun c i _ => val c n (some u64) fun c j _ => openTo s c p fun c p => withRef s c p q fun c l t => peel a c l t T.isArr fun c l t => match t with
      | .ref q r _ => let t : T := .ref q r (.arr u); leafE c (.prim .viewAs [c.ix l, c.ix i, c.ix j] t) fun c m => ex (c.add w { l := m, t }) e want
      | _ => fail s "slice-as"
  -- the array in two at j, then a part of each; that it stops where the two do not lie 8 bytes apart is left open (a coin)
  | "slice2", [a, i, n, .a x _, j, m, .a y _, e] => place c a fun c p => do
    let u := (← p.ty s) matches .ref true ..
    val c i (some u64) fun c i _ => val c n (some u64) fun c n _ => val c j (some u64) fun c j _ => val c m (some u64) fun c m _ =>
      leafE c (.lit 64 false 0) fun c z => leafE c (.prim .coin [] .bool) fun c w =>
        openTo s c p fun c p => withRef s c p u fun c l t => peel a c l t T.isArr fun c l t => do
          let c' := c.up 2
          let (e, te) ← leafE c' (.slice (c'.ix (c'.n - 1)) (c'.ix i) (c'.ix n)) fun d x' => leafE d (.slice (d.ix (c'.n - 2)) (d.ix z) (d.ix m)) fun d y' =>
            ex ((d.add x { l := x', t }).add y { l := y', t }) e want
          return (.ite (c.ix w) (.halt (te.getD .unit)) (.split (c.ix l) (c.ix j) e), te)
  | "oom", [] => do
    let .data o _ ← named {} s "oom" [] | fail s "oom"
    fitE s c (.mk o [] 0 []) (.data o []) want
  | "split", [a, n, .a x _, .a y _, e] => place c a fun c p => do
    let u := (← p.ty s) matches .ref true ..
    val c n (some u64) fun c k _ => openTo s c p fun c p => withRef s c p u fun c l t => peel a c l t T.isArr fun c l t =>
      do
        let c' := c.up 2
        let (e, te) ← ex ((c'.add x { l := c'.n - 1, t }).add y { l := c'.n - 2, t }) e want
        return (.split (c.ix l) (c.ix k) e, te)
  | "box", [.l [.a "new-arr" _, n, x] _] => do
    let el := match want with | some (.own (.arr t)) => some t | _ => none
    val c n (some u64) fun c l _ => fill c x el fun c m t => fitE s c (.newArr false none t (c.ix l) (m c)) (.own (.arr t)) want
  | "box", [x] => do val c x (← (match want with | some (.own t) => some t | _ => none).mapM renew) fun c l t => fitE s c (.new false none t (c.ix l)) (.own t) want
  | "unbox", [x] | "free%", [x] => val c x none fun c l t => match t with
    | .own (.arr _) => fitE s c (.drop t (c.ix l)) .unit want
    | .own t => fitE s c (.unbox (c.ix l)) t want
    | _ => fail s "unbox"
  | "drop", [x] | "drop%", [x] => val c x none fun c l t => fitE s c (.drop t (c.ix l)) .unit want
  | "grow!", [a, n, x] =>
    let grow := fun (c : C) (i : Nat) (y : C → Fill) (p : Pl) (k : C → M X) => do
      let (e, _) ← withRef s c p true fun c l t => peel a c l t T.isArr fun c l _ => fitE s c (.grow (c.ix l) (c.ix i) (y c)) .unit (some .unit)
      bindE c e fun c _ => k c
    place c a fun c p => do
      let some (.ref _ _ (.arr t)) := peelT (← p.ty s) T.isArr | fail s "an array"
      let hs := if ← early s p false then [p] else []
      val c n (some u64) (hs := hs) fun c i _ => fill c x (some t) (hs := hs) fun c y _ => match p.t, p.way with
        | .own (.arr t), [] => fitE s c (.renew t (c.ix p.l) (c.ix i) (y c)) p.t want
        -- (memory of the heap that is not there stops the program; that of a region is an error)
        | _, _ => do
          let t ← p.ty s
          let own := fun (t : T) => t matches .own (.arr _)
          if let some (.ref _ _ (.own (.arr t))) := peelT t own then
            -- the array is taken out of the place, an empty one stands there meanwhile
            let put := fun (c : C) (x : Nat) => withRef s c p true fun c l u => peel s c l u own fun c l _ => fitE s c (.swap (c.ix l) (c.ix x)) (.own (.arr t)) none
            return ← leafE c (.lit 64 false 0) fun c o => leafE c (.newArr false none t (c.ix o) (y c)) fun c e => do
              let (old, _) ← put c e
              bindE c old fun c a => leafE c (.renew t (c.ix a) (c.ix i) (y c)) fun c b => do
                let (gap, _) ← put c b
                bindE c gap fun c e => fitE s c (.drop (T.own (.arr t)) (c.ix e)) .unit want
          if t matches .ref _ _ (.arr _) then fail s "a place that holds an array"
          else memory s c fun c => grow c i y p fun c => fitE s c .unit .unit want
  | "slot!", [.a f _, g] => do
    -- (a name is the function as one of the type of the slot; another value has a type of its own, without dyn)
    let named := (c.vars.lookup g.word).isNone && tb.fns.contains g.word
    val c (.a f s.pos) none fun c l t => val c g (if named then some t else none) fun c m _ => fitE s c (.prim .setSlot [c.ix l, c.ix m] .unit) .unit want
  | "fn-addr", [g] => do
    val c g none fun c l _ => fitE s c (.prim .fnAddr [c.ix l] (.num 64 false)) (.num 64 false) want
  | "load-fn", [u, b] => do
    let t ← ty { ts := c.tys } u
    argVals c [(b, .ref false 0 (.arr u8), some false)] fun c as => lendAll s c as fun c ls =>
      let (l, bt) := ls.headD default
      peel b c l bt T.isArr fun c l _ => fitE s c (.prim .loadFn [c.ix l] t) t want
  | "map-file", [r, a, b, d] => do
    vals c [(a, some u64), (b, some u64), (d, some u64)] fun c ls _ => do
      let v ← made s c r.word
      let t : T := .ref (match want with | some (.ref u ..) => u | _ => false) v (.arr u8)
      fitE s c (.prim .mapFile (ls.map c.ix) t) t want
  | "dot", _ => argVals c (xs.map fun x => (x, .unit, some false)) fun c as => lendAll s c as fun c ls => do
      let rec go7 (c : C) (got : List (Nat × T)) : List (Nat × T) → M X
        | [] => do
          let ls := got.reverse
          let t : T := if xs.length > 5 then .float 32 else match (ls.headD default).2.inner.inner with | .float b => .float b | _ => .num 32 true
          fitE s c (.prim .dot (ls.map fun x => c.ix x.1) t) t want
        | (l, t) :: r => match t with
          | .ref .. => peel s c l t T.isArr fun c l t => go7 c ((l, t) :: got) r
          | _ => go7 c ((l, t) :: got) r
      go7 c [] ls
  | "guard", [n, m, e] => vals c [(n, some u64), (m, some u64)] fun c _ _ => leafE c (.prim .coin [] .bool) fun c l => do
      let (e, t) ← ex c.lone e want
      return (.ite (c.ix l) (.bind (.leaf (.lit 64 false 1)) (.raise 0 u64 (t.getD .unit))) e, t)
  | "par", [a, b] => do
    -- (each branch is a region of its own, for which what both read is lent to it)
    let deep := { c with d := c.d + 1 }
    let _ ← openR (c.d + 1)
    let (ea, _) ← ex deep a (some .unit)
    let _ ← openR (c.d + 1)
    let (eb, _) ← ex deep b (some .unit)
    -- whose a variable is: that of the branch that names it
    let who := c.vars.map fun (w, v) => (c.ix v.l, a.words.contains w, b.words.contains w)
    -- (a part of a struct taken apart: that of the branch that names the field)
    let parts := c.opened.flatMap fun (_, fs, _, top) => fs.zipIdx.map fun (f, j) => (c.ix (top - j), a.words.contains f, b.words.contains f)
    let who := who ++ parts
    let any := fun i => who.any fun (j, x, _) => i = j && x
    let bny := fun i => who.any fun (j, _, y) => i = j && y
    let all := List.range c.n
    return (.par (all.filter fun i => !bny i) (all.filter fun i => bny i && !any i) (all.filter fun i => any i && bny i) ea eb, some .unit)
  | "device", [_, .l [.a u _, t, p] _, e] => do
    let t ← ty { ts := c.tys } t
    val c p (some u64) fun c l _ => do
      let r ← openR (c.d + 1)
      let c' := { c with d := c.d + 1 }
      let (e, te) ← leafE c' (.prim .device [c.ix l] (.ref true r t)) fun c m => ex (c.add u { l := m, t := .ref true r t }) e want
      return (.region e, te)
  | "mmio-load", [p] => place c p fun c p => do
    if let .ref _ r _ ← p.ty s then tell true r
    withRef s c p false fun c l t => fitE s c (.prim .mmioLoad [c.ix l] t.inner) t.inner want
  | "mmio-store", [p, x] => place c p fun c p => do
    if let .ref _ r _ ← p.ty s then tell true r
    val c x (some (← p.ty s).inner) fun c m _ => withRef s c p true fun c l _ => fitE s c (.prim .mmioStore [c.ix l, c.ix m] .unit) .unit want
  | "raise", [x] => val c x none fun c l t => do
    for r in t.regions do same r 0
    return (.raise (c.ix l) t.bare (want.getD .unit), want)
  | "hole", _ => return (.halt (want.getD .unit), want)
  | "try", e :: cs =>
    let rec go8 (e : M X) : List S → M X
      | [] => e
      | .l [.a "catch" _, .l [.a x _, u] _, h] _ :: r => do
        let t := (← ty { ts := c.tys } u).bare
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
    go8 (if untold tb c e && want.isNone then do let t ← handlers c cs; ex c.lone e t else ex c.lone e want) cs
  | "match", e :: arms =>
    let rs := arms.map fun a => ([S.nth a 0], ([] : List (String × Nat × T)), a.kids.getLastD default)
    let value := val c e none fun c l t => match t with
      | .ref .. => behind s c l t rs want
      | .own _ => withRef s c ⟨l, t, [], false⟩ true fun c l t => behind s c l t rs want
      | _ => rows s c [(l, t)] rs want
    if !isPlace c e then value
    else if let some { kind := .cell, .. } := c.vars.lookup e.word then value
    else place c e fun c p => do
      let u := (← p.ty s) matches .ref true ..
      let here := fun (borrow : Bool) => if borrow then withRef s c p u fun c l t => behind s c l t rs want
        else takeRef s c p fun c l t => behind s c l t rs want
      match p.t with
      | .ref false .. => here false
      | .own _ => here true
      | _ =>
        -- a unique one is lent for the match, unless what comes of it may be of it
        let t ← match want with
          | some t => pure (some t)
          | none => match (← get).seen.get? s.pos with
            | some t => pure t
            | none => do
              let (_, t) ← dry (here true)
              if s.pos != 0 then modify fun st => { st with seen := st.seen.insert s.pos (t.map T.bare) }
              pure t
        here (((t.map T.regions).getD []).isEmpty)
  | "assert", _ | "admit", _ | "unfold", _ | "use", _ | "intro", _ | "inst", _ | "witness", _ | "obtain", _ => fitE s c .unit .unit want
  | "cast", [u, x] | "cast%", [u, x] => do
    let t ← ty { ts := c.tys } u
    val c x (if untold tb c x then some t else none) fun c l a => match a, t with
      | .num b g, .num b' g' => fitE s c (.cast (w = "cast") b g b' g' (c.ix l)) t want
      | .bool, .num b g => fitE s c (.b2n b g (c.ix l)) t want
      | _, _ => fitE s c (.prim .conv [c.ix l] t) t want
  | _, _ =>
    if let some o := opOf w then if let [x, y] := xs then
      let hint ← if want.isSome then pure want else if untold tb c x && !untold tb c y then (·.2) <$> dry (ex c.lone y none) else pure none
      return ← val c x hint fun c l t => val c y (some t) fun c m _ => match t with
        | .num b g => fitE s c (.ar o b g (c.ix l) (c.ix m)) t want
        | .float _ => fitE s c (.prim .fop [c.ix l, c.ix m] t) t want
        | _ => fail s "an operation"
    if let some o := cmpOf w then if let [x, y] := xs then
      let hint ← if untold tb c x && !untold tb c y then (·.2) <$> dry (ex c.lone y none) else pure none
      return ← val c x hint fun c l t => val c y (some t) fun c m _ => match t with
        | .num b g => fitE s c (.cmp o b g (c.ix l) (c.ix m)) .bool want
        | .bool => fitE s c (.eqb o (c.ix l) (c.ix m)) .bool want
        | .float _ => fitE s c (.prim .fcmp [c.ix l, c.ix m] .bool) .bool want
        | .unit => fitE s c (.bit (o = .eq)) .bool want
        | _ => fail s "a comparison"
    call c s none want

/-- A call of a function with a name, or a value of a declared type; rs: its regions, if they are said. -/
partial def call (c : C) (s : S) (rs : Option (List String)) (want : Option T) : M X := do
  let tb ← read
  let xs := s.kids.drop 1
  let w := s.head
  if let some d := tb.fns.get? w then
    let ps := ((d.field ":in").map S.kids).getD []
    if ps.length = xs.length || !tb.types.contains w then
      if ps.length != xs.length then fail s "a call"
      let o := match d.field ":out" with | some o => S.nth o 1 | none => default
      return ← args c d.gens (xs.zip (ps.map (S.nth · 1))) o want fun c m as => lendAll s c as fun c ls => do
        let tys := d.gens.map fun g => (m.lookup g).getD .unit
        if d.head = "extern" then
          let g ← schOf d tys
          if ((← get).exts.lookup w).isNone then modify fun st => { st with exts := (w, g.sig) :: st.exts }
          return ← fits s c (ls.zip (← g.sig.ps.mapM renew)) fun c ls => do
            let e := E.leaf (.prim (.ext w g.sig.effs) (ls.map c.ix) g.sig.out)
            if o.word = "never" then return (.bind e (.halt (want.getD .unit)), want)
            out s c e g.sig.out want
        let (f, g, inst) ← target d w tys
        -- where it makes memory: what the call says, else what the arguments are of
        let does := tolds ((d.field ":eff").getD (.l [] 0))
        for ((r, slot), i) in g.makes.zipIdx do
          let v := inst.getD (slot - 1) 0
          let say := fun (q : Nat) => for (io, w) in does do if w = r then tell io q
          match rs.bind (·[i]?) with
          | some q => if let some (_, q) := c.rgns.find? (·.1 = q) then do makes q v; say q else do same 0 v; makes 0 v
          | none =>
            let from' := fun (u : Bool) => (ps.zip as).flatMap fun (p, a) =>
              let p := S.nth p 1
              if u && p.head != "&!" then [] else regsOf tb r p (match a with | .val _ t => t | .lend _ _ => .unit)
            let mut qs := from' true
            for (p, a) in ps.zip as do if let .lend pl true := a then qs := qs ++ regsOf tb r (S.nth p 1) (← arrT pl)
            if qs.isEmpty then
              qs := from' false
              for (p, a) in ps.zip as do if let .lend pl _ := a then qs := qs ++ regsOf tb r (S.nth p 1) (← arrT pl)
            for q in qs do makes q v; say q
        fits s c (ls.zip (g.sig.ps.map (T.sub inst.toList))) fun c ls => do
          let e := E.call f inst.toList (ls.map c.ix)
          if o.word = "never" then return (.bind e (.halt (want.getD .unit)), want)
          out s c e (g.sig.out.sub inst.toList) want
  if tb.types.contains w then return ← make c s w none xs want
  match w.splitOn "." with
  | [n, v] => if tb.types.contains n then return ← make c s n (some v) xs want
  | _ => pure ()
  fail s s!"the form {w}"
where arrT (p : Pl) : M T := do
  let t ← p.ty s
  -- an array that is a part is of the region of the whole
  match t with | .ref u _ (.ref true q (.arr a)) => return .ref u q (.arr a) | _ => return t

/-- The region memory is made in by the name r. -/
partial def made (s : S) (c : C) (r : String) : M Nat := do
  let v ← freshR
  match c.rgns.find? (·.1 = r) with
  | some (_, q) => makes q v; tell false q; return v
  | none => if r = "static" then same v 0; return v else fail s s!"the region {r}"

/-- What an array is filled with. -/
partial def fill (c : C) (x : S) (want : Option T) (k : C → (C → Fill) → T → M X) (hs : List Pl := []) : M X := do
  if let .l [.a "the" _, u, x] _ := x then return ← fill c x (some (← ty { ts := c.tys } u)) k hs
  let w := match x with | .a w _ => w | .l [.a w _] _ => w | _ => ""
  if let some (.data d rs) := want then
    if !(← canCopy (.data d rs)) then
      if let [n, v] := w.splitOn "." then
        if let some i := ((← read).types.get? n).bind fun d => (variants d).idxOf? v then
          return ← k c (fun _ => .tag d rs i) (.data d rs)
  val c x want (hs := hs) fun c l t => match want with
    | some t' => fits x c [((l, t), t')] fun c ls => k c (fun c => .var (c.ix (ls.headD 0))) t'
    | none => k c (fun c => .var (c.ix l)) t

/-- Write x to the place. -/
partial def put (s : S) (c : C) (p : Pl) (x : S) (want : Option T) : M X := do
  let t := (← p.ty s).inner
  valT c x t (hs := if ← early s p false then [p] else []) fun c m => withRef s c p true fun c l _ => fitE s c (.store (c.ix l) (c.ix m)) .unit want

/-- An expression that never gives a value, where one of the type wanted is. -/
partial def done (_ : C) (e : E) (want : Option T) : M X := return match want with | some t => (endAs t e, want) | none => (e, none)

/-- The value of a call as one of the type wanted. -/
partial def out (s : S) (c : C) (e : E) (t : T) (want : Option T) : M X := do
  match t, want with
  | .ref .., _ => bindE c e fun c l => fit s c l t want
  | _, none => return (e, some t)
  | _, some w => sameT s t w; return (e, some w)

/-- x as a value of type t, that as one of the type wanted. -/
partial def into (s : S) (c : C) (x : S) (t : T) (want : Option T) : M X := do
  match want with
  | none => ex c x (some t)
  | some w => if t.bare = w.bare then ex c x want else val c x (some t) fun c l t => fit s c l t want

/-- Two ways, whose types must be one. -/
partial def two (s : S) (c : C) (a b : S) (want : Option T) : M (E × E × Option T) := do
  if want.isSome then return ((← ex c a want).1, (← ex c b want).1, want)
  let tb ← read
  if untold tb c a && !untold tb c b then
    let (_, t) ← dry (ex c b none)
    if t.isSome then return ← two s c a b (← t.mapM renew)
  let first : Option X ← try (some <$> ex c a none) catch e => (do
    -- a does not tell its type: b does
    let (_, t) ← try dry (ex c b none) catch _ => throw e
    if t.isNone then throw e
    pure none)
  let some (x, tx) := first | return ← two s c a b (← (← dry (ex c b none)).2.mapM renew)
  match tx with
  | none => let (y, ty) ← ex c b none; return (match ty with | some t => endAs t x | none => x, y, ty)
  | some t =>
    if untold tb c b then return (x, (← ex c b tx).1, tx)
    -- (what b is by itself is asked only if it does not fit)
    match ← (try some <$> ex c b tx catch _ => pure none) with
    | some (y, _) => return (x, y, tx)
    | none =>
      let (_, ty) ← dry (ex c b none)
      match t, ty with
      | .ref _ _ a', some (.ref _ _ b') => if a'.bare = b'.bare then two s c a b (some (.ref false (← freshR) (← renew a'))) else wrong s (ty.getD .unit) t
      | _, some u => wrong s u t
      | _, none => return (x, endAs t (← ex c b none).1, tx)

/-- `and` (all), `or`: the last is looked at only if it may still change the answer that those before it give. -/
partial def both (c : C) (xs : List S) (all : Bool) (want : Option T) (s : S) : M X := do
  match xs with
  | [] => fitE s c (.bit all) .bool want
  | [x] => ex c x (some .bool)
  | _ => do
    let k := fun (c : C) (l : Nat) => do
      let (e, _) ← ex c (xs.getLastD default) want
      let no : E := .leaf (.bit !all)
      return (if all then E.ite (c.ix l) e no else .ite (c.ix l) no e, some T.bool)
    match xs.dropLast with
    | [x] => val c x (some .bool) fun c l _ => k c l
    | ys => let (e, _) ← both c.lone ys all (some .bool) s; bindE c e k

/-- The value of s in a variable. -/
partial def val (c : C) (s : S) (want : Option T) (k : C → Nat → T → M X) (hs : List Pl := []) : M X := do
  if let .a w _ := s then if let some v := c.vars.lookup w then if v.kind = .plain && (want.getD v.t).bare = v.t.bare then return ← k c v.l v.t
  let (e, t) ← held c.lone hs fun c => ex c s want
  match t with
  | none => return (e, none)
  | some t => bindE c e fun c l => k c l t
/-- The value of s in a variable of just the type t. -/
partial def valT (c : C) (s : S) (t : T) (k : C → Nat → M X) (hs : List Pl := []) : M X := val c s (some t) (hs := hs) fun c l u => fits s c [((l, u), t)] fun c ls => k c (ls.headD 0)

/-- Variables as ones of the types wanted. -/
partial def fits (s : S) (c : C) (xs : List ((Nat × T) × T)) (k : C → List Nat → M X) : M X := do
  match xs with
  | [] => k c []
  | ((l, t), w) :: r => match t with
    | .ref .. => do
      if t = w then return ← fits s c r fun c ls => k c (l :: ls)
      let (e, _) ← fit s c l t (some w)
      bindE c e fun c l => fits s c r fun c ls => k c (l :: ls)
    | _ => sameT s t w; fits s c r fun c ls => k c (l :: ls)

partial def vals (c : C) (xs : List (S × Option T)) (k : C → List Nat → List T → M X) : M X := do
  match xs with
  | [] => k c [] []
  | (x, want) :: r => val c x want fun c l t => vals c r fun c ls ts => k c (l :: ls) (t :: ts)

/-- Arguments: what each is wanted as, and whether it is lent (some: to be changed or not) if it is a place. -/
partial def argVals (c : C) (xs : List (S × T × Option Bool)) (k : C → List Arg → M X) (hs : List Pl := []) : M X := do
  match xs with
  | [] => k c []
  | (x, t, how) :: r =>
    let tb ← read
    let wanted := if t = .unit then (if untold tb c x then some u64 else none) else some t
    let value := val c x wanted (hs := hs) fun c l t => argVals c r (hs := hs) fun c as => k c (.val l t :: as)
    match how with
    | some u =>
      if isPlace c x then place c x fun c p => do
        let t ← p.ty x
        let .ref true .. := t | value
        argVals c r (hs := if ← early x p true then { p with whole := true } :: hs else hs) fun c as => k c (.lend p u :: as)
      else value
    | none => value

/-- The place s names. -/
partial def place (c : C) (s : S) (k : C → Pl → M X) : M X := do
  let other := val c s none fun c l t => match t with
    | .ref .. | .own _ => k c ⟨l, t, [], false⟩
    | _ => leafE c (.new true none t (c.ix l)) fun c l => k c ⟨l, .own t, [], false⟩
  match s with
  | .a w _ => match c.vars.lookup w with
    | some v => if v.kind = .cell then k c ⟨v.l, .own v.t, [], false⟩ else other
    | none => other
  | .l [.a "." _, a, .a f _] _ => place c a fun c p =>
    let whole := k c { p with way := p.way ++ [.field f] }
    -- a part of a struct that is taken apart is a variable of its own
    if p.way.isEmpty then match c.opened.find? (·.1 = p.l) with
      | some (_, fs, ts, top) => match fs.idxOf? f with
        | some j => k c ⟨top - j, ts.getD j default, [], false⟩
        | none => whole
      | none => whole
    else whole
  | .l [.a "at" _, a, i] _ => place c a fun c p => do val c i (some u64) (hs := if ← early a { p with way := p.way ++ [.at 0] } false then [{ p with whole := true }] else []) fun c m _ => k c { p with way := p.way ++ [.at m] }
  | .l [.a "deref" _, a] _ => place c a k
  | _ => other
/-- The value at a place. -/
partial def withRefV (s : S) (c : C) (p : Pl) (k : C → Nat → M X) : M X := do
  match p.t, p.way with
  | .own (.fn _), [] | .ref .., _ | .own _, _ => do
    let t := (← p.ty s).inner
    let (e, _) ← withRef s c p false fun c l _ => fitE s c (.load (c.ix l)) t none
    bindE c e k
  | _, _ => fail s "a value"

/-- The place p, which is lent for what k does; if it is a field, the structs it is a part of are taken apart, and their other parts may be used there. -/
partial def openTo (s : S) (c : C) (p : Pl) (k : C → Pl → M X) : M X := do
  let fields := p.way.all fun | .field _ => true | _ => false
  let own := match p.t with | .own _ | .ref true .. => true | _ => false
  if p.way.isEmpty || !fields || !own then return ← k c p
  let rec go (c : C) (key l : Nat) (t : T) : List Stp → M X
    | .field f :: way => peel s c l t T.isData fun c l t => do
      let .ref u r (.data d rs) := t | fail s "a field"
      let some (n, _) := (← get).dataOf[d]? | fail s "a field"
      let fs := (((← read).types.get? n).map fieldsOf).getD []
      let some j := fs.idxOf? f | fail s s!"the field {f}"
      let ts := ((((← get).datas[d]?).bind (·[0]?)).getD []).map fun t => T.ref u r (t.sub rs)
      let c' := c.up ts.length
      let top := c'.n - 1
      let (e, te) ← go { c' with opened := (key, fs, ts, top) :: c'.opened } (top - j) (top - j) (ts.getD j default) way
      let u' := te.getD .unit
      return (.sw true d (c.ix l) (.arm (endAs u' e) .nil) (.halt u') u', te)
    | _ => k c ⟨l, t, [], false⟩
  withRef s c { p with way := [] } true fun c l t => go c p.l l t p.way

/-- Memory of a region may run out. -/
partial def memory (s : S) (c : C) (k : C → M X) : M X := leafE c (.prim .coin [] .bool) fun c l => do
  let .data o _ ← named {} s "oom" [] | fail s "oom"
  let (e, t) ← k c
  return (.ite (c.ix l) (.bind (.leaf (.mk o [] 0 [])) (.raise 0 (.data o []) (t.getD .unit))) e, t)

/-- What p refers to as b in e. -/
partial def lend (c : C) (p : S) (b : String) (u : Bool) (e : S) (want : Option T) : M X :=
  place c p fun c q => do
    withRef p c q u fun c l t => match t with
      | .ref _ _ (.own _) | .ref _ _ (.ref true _ (.arr _)) => leafE c (.through (c.ix l)) fun c l => match t with
        | .ref v r (.own a) | .ref v r (.ref _ _ a) => ex (c.add b { l, t := .ref v r a }) e want
        | _ => fail p "a borrow"
      | _ => ex (c.add b { l, t }) e want

/-- Arguments for parameters whose types name the type parameters gs; all: what comes of them holds them. -/
partial def args (c : C) (gs : List String) (xs : List (S × S)) (o : S) (want : Option T) (k : C → List (String × T) → List Arg → M X) (all : Bool := false) : M X := do
  let tb ← read
  -- the names of the type parameters mean what stands beside them here, all others what they mean around
  let rec go9 (c : C) (m : List (String × T)) (xs : List (S × S)) (as : List Arg) (hs : List Pl) : M X := do
    match xs with
    | [] =>
      let m ← if gs.all fun g => (m.lookup g).isSome then pure m else match want with | some t => unify gs o t m | none => pure m
      k c m as.reverse
    | (x, p) :: r =>
      let known := fun (m : List (String × T)) => !mentions (gs.filter fun g => (m.lookup g).isNone) p
      -- a place is lent for the call, if what comes of it cannot be of it
      if (p.head = "&" || p.head = "&!") && isPlace c x then
        let q := (S.nth p 1).word
        let kept := all || p.kids.length > 2 && q != "static" && mentions [q] o
        place c x fun c pl => do
          if (match pl.t with | .ref false .. => false | .ref true .. => !kept | _ => true) then
            go9 c (← unify gs p (← pl.ty x) m) r (.lend pl (p.head = "&!") :: as) (if ← early x pl true then { pl with whole := true } :: hs else hs)
          else takeRef x c pl fun c l t => do
            let m ← unify gs p t m
            -- (the machine reads now what it leads to)
            match t with
            | .ref _ _ (.own _) | .ref _ _ (.ref ..) => leafE c (.through (c.ix l)) fun c _ => go9 c m r (.val l t :: as) hs
            | _ => go9 c m r (.val l t :: as) hs
      else
      let mut m := m
      if !known m && (untold tb c x || (tb.fns.contains x.word && (c.vars.lookup x.word).isNone)) then
        for (y, q) in r do
          if !known m && !untold tb c y && mentions gs q then if let (_, some t) ← dry (ex c.lone y none) then m ← unify gs q t m
        if !known m then if let some t := want then m ← unify gs o t m
      if known m then
        let t ← part' m p
        val c x (some t) (hs := hs) fun c l t => go9 c m r (.val l t :: as) hs
      else
        val c x none (hs := hs) fun c l t => do
          let m ← unify gs p t m
          if !known m then fail x "the type parameters"
          go9 c m r (.val l t :: as) hs
  go9 c [] xs [] []
where
  part' (m : List (String × T)) (p : S) : M T := do
    match ← ty { ts := m } p with | .arr t => return .ref true (← freshR) (.arr t) | t => return t

/-- A struct, or variant v of an enum. -/
partial def make (c : C) (s : S) (n : String) (v : Option String) (xs : List S) (want : Option T) : M X := do
  let some d := (← read).types.get? n | fail s "a type"
  let raw := rawParts d v
  if raw.length != xs.length then fail s s!"the parts of {n}"
  let gs := d.gens
  let all : S := if gs.isEmpty then .a n s.pos else .l (.a n s.pos :: gs.map (.a · s.pos)) s.pos
  let raw := raw.map fun p => if p.head = "&" || p.head = "&!" then S.l [.a p.head p.pos, p.kids.getLastD default] p.pos else p
  argsV c gs (xs.zip raw) all want fun c m ls => do
    let as ← gs.mapM fun g => match m.lookup g with | some t => pure t | none => fail s s!"the type parameters of {n}"
    let rs ← d.rgns.mapM fun _ => freshR
    let t ← dataT {} s n d rs as
    let .data k rs := t | fail s s!"the type {n}"
    let g ← match v with | none => pure 0 | some v => match (variants d).idxOf? v with | some i => pure i | none => fail s s!"the variant {v}"
    let ts := ((((← get).datas[k]?).bind (·[g]?)).getD []).map (T.sub rs)
    fits s c (ls.zip ts) fun c ls => fitE s c (.mk k rs g (ls.map c.ix)) t want
/-- `args` with values alone. -/
partial def argsV (c : C) (gs : List String) (xs : List (S × S)) (o : S) (want : Option T) (k : C → List (String × T) → List (Nat × T) → M X) : M X :=
  args c gs xs o want (all := true) fun c m as => k c m (as.map fun a => match a with | .val l t => (l, t) | .lend p _ => (p.l, p.t))

/-- The type the first handler that tells one gives. -/
partial def handlers (c : C) (cs : List S) : M (Option T) := do
  for h in cs do
    if let .l [_, .l [.a x _, u] _, h] _ := h then
      let t := (← ty { ts := c.tys } u).bare
      let r ← dry (newVar c.up x c.n t h fun c => ex c h none)
      if let some t := r.2 then return some (← renew t)
  return none

/-- `try` with several handlers that raise errors themselves. -/
partial def aside (s : S) (c : C) (e : S) (cs : List S) (want : Option T) : M X := do
  let ts ← cs.mapM fun h => return (← ty { ts := c.tys } (S.nth (S.nth h 1) 1)).bare
  let some t ← (do if want.isSome then return want else (← dry (ex c.lone e none)).2.mapM renew) | fail s "try"
  -- an enum of the program's own for it: the value, or one of the errors
  let (cas, regs) := canon (t :: ts)
  let k ← modifyGet fun st => (st.datas.size, { st with datas := st.datas.push (cas.map ([·])).toArray, dataOf := st.dataOf.push ("", []) })
  let (a, _) ← valT c e t fun c l => return (.leaf (.mk k regs 0 [c.ix l]), some (.data k regs))
  let a := endAs (.data k regs) a
  let a := (ts.zipIdx.foldl (fun a (t, i) => E.try t a (.leaf (.mk k regs (i + 1) [0]))) a)
  bindE c a fun c l => do
    let (ok, _) ← fit s c.up c.n t (some t)
    let hs ← cs.zip ts |>.mapM fun (h, t') => do
      let x := (S.nth (S.nth h 1) 0).word
      let b := S.nth h 2
      let (e, _) ← newVar c.up x c.n t' b fun c => ex c b (some t)
      return e
    return (.sw false k (c.ix l) (.arm ok (hs.foldr .arm .nil)) (.halt t) t, some t)

/-- `match` on what l refers to. -/
partial def behind (s : S) (c : C) (l : Nat) (t : T) (rs : List (List S × List (String × Nat × T) × S)) (want : Option T) : M X :=
  peel s c l t (fun a => match a with | .ref .. | .own _ | .arr _ => false | _ => true) fun c l t =>
    if t.inner.isData then rows s c [(l, t)] rs want
    else leafE c (.load (c.ix l)) fun c l => rows s c [(l, t.inner)] rs want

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
          | .ref u q (.ref true _ (.arr a)) => leafE c (.through (c.ix l)) fun c l => go11 (c.add x { l, t := .ref u q (.arr a) }) r
          | _ => newVar c x l t b (go11 · r)
      go11 c names
    | some j =>
      let (l, t) := vs.getD j default
      -- the row without its j-th value
      let named := fun (p : S) (bs : List (String × Nat × T)) => if p.word = "_" then bs else (p.word, l, t) :: bs
      let (byRef, dt) := match t with | .ref _ _ (.data k rs) => (true, some (k, rs)) | .data k rs => (false, some (k, rs)) | _ => (false, none)
      match dt with
      | some (k, regs) =>
        let some (n, _) := (← get).dataOf[k]? | fail s "match"
        let some d := tb.types.get? n | fail s "match"
        let tags := match variants d with | [] => [n] | vs => vs.map fun v => s!"{n}.{v}"
        let parts := (((← get).datas[k]?).getD #[]).map (·.map (T.sub regs))
        let said := rs.filterMap fun (ps, _, _) => let p := ps.getD j default; if isName p t then none else some (match p with | .a w _ => w | p => p.head)
        for w in said do if !tags.contains w then fail s s!"match: {w} is no {n}"
        let others := rs.filterMap fun (ps, bs, b) => let p := ps.getD j default; if isName p t then some (ps.eraseIdx j, named p bs, b) else none
        let all := tags.all said.contains
        let arm := fun (tag : String) (g : Nat) (want : Option T) => do
          let ts := (parts[g]?).getD []
          let c' := c.up ts.length
          let new := ts.zipIdx.map fun (t', i) => (c'.n - 1 - i, match t with | .ref u r _ => T.ref u r t' | _ => t')
          let rs' := rs.filterMap fun (ps, bs, b) =>
            let p := ps.getD j default
            if isName p t then some (List.replicate ts.length (.a "_" 0) ++ ps.eraseIdx j, named p bs, b)
            else if (match p with | .a w _ => w | p => p.head) = tag then some ((p.kids.drop 1) ++ ps.eraseIdx j, bs, b) else none
          rows s c' (new ++ vs.eraseIdx j) rs' want
        -- one arm after the other, with the type the first of them gives
        let run := fun (want : Option T) => do
          let mut arms : List (Option E) := []
          let mut got : Option T := want
          for (tag, g) in tags.zipIdx do
            if !said.contains tag then arms := none :: arms; continue
            let (e, te) ← arm tag g got
            if got.isNone then got := te
            arms := some e :: arms
          let (d, td) ← if all then pure (E.halt (got.getD .unit), got) else rows s c (vs.eraseIdx j) others got
          return (arms.reverse, d, got.or td)
        let mut (arms, d, got) ← try run want catch e => match want with
          | some _ => throw e
          | none => do
            -- the first arm does not tell the type, or says too much: one after it does
            let mut found : List T := []
            for (tag, g) in tags.zipIdx do
              if said.contains tag then
                if let some t ← (try (·.2) <$> dry (arm tag g none) catch _ => pure none) then found := found ++ [t]
            let some t := found.head? | throw e
            let t := match t with | .ref _ r a => if found.any fun t => t matches .ref false .. then T.ref false r a else t | t => t
            run (some (← renew t))
        -- arms that never give a value take the type of the others
        let u := got.getD .unit
        let arms' := arms.foldr (fun a r => match a with | some e => Arms.arm (endAs u e) r | none => .skip r) Arms.nil
        return (.sw byRef k (c.ix l) arms' (endAs u d) u, got)
      | none =>
        let p := ps.getD j default
        let same := fun (q : S) => q.word = p.word
        let yes := rs.filterMap fun (ps, bs, b) => let q := ps.getD j default
          if isName q t then some (ps.eraseIdx j, named q bs, b) else if same q then some (ps.eraseIdx j, bs, b) else none
        let no := rs.filter fun (ps, _, _) => !same (ps.getD j default)
        let _ := rest
        -- (a number behind a reference)
        if let .ref _ _ a := t then if !(a matches .arr _) then return ← leafE c (.load (c.ix l)) fun c l => rows s c (vs.set j (l, a)) rs want
        val c p (some t) fun c m _ => leafE c (if t = .bool then .eqb .eq (c.ix l) (c.ix m) else match t with
            | .num b g => .cmp .eq b g (c.ix l) (c.ix m) | _ => .bit false) fun c q => do
          let vs' := vs.eraseIdx j
          -- (true and false are all there is)
          let other := if t = .bool && !(no.any fun (ps, _, _) => isName (ps.getD j default) t) && !no.isEmpty then
              no.map fun (ps, bs, b) => (ps.set j (.a "_" 0), bs, b) else no
          let (a, ta) ← try rows s c vs' yes want catch e => (do
            if want.isSome then throw e
            let (_, t) ← dry (rows s c vs other none)
            if t.isNone then throw e
            rows s c vs' yes (← t.mapM renew))
          let (b, tb) ← rows s c vs other (want.or ta)
          match ta, tb with
          | none, some t => return (.ite (c.ix q) (endAs t a) b, tb)
          | some t, none => return (.ite (c.ix q) a (endAs t b), ta)
          | _, _ => return (.ite (c.ix q) a b, ta)
end

/-! ### Finding the regions -/

deriving instance Inhabited for E

/-- A function as it was read. -/
structure Raw where
  src : Src
  sch : Sch
  body : E
  reg : Reg
  /-- for each place of the signature the one that stands for it (0: static); (a, b): a may not end before b -/
  cls : Array Nat
  outl : Array (Nat × Nat) := #[]
  /-- of each region in `reg.told`: the places of the signature it comes from -/
  roots : Array (Bool × List Nat) := #[]
  /-- what the regions not known were found to be: a place of the signature, or an opened one -/
  found : Array Nat := #[]
  /-- its signature was given: nothing may be asked beyond it -/
  fixed : Bool := false
  deriving Inhabited

/-- The strong components of a graph with n points, numbered so that arrows go from smaller numbers to greater ones. -/
def comps (n : Nat) (out : Array (Array Nat)) (back : Array (Array Nat)) : Array Nat × Nat := Id.run do
  -- first the order in which points are left
  let mut seen := Array.replicate n false
  let mut left : Array Nat := #[]
  for r in [0:n] do
    if seen[r]! then continue
    seen := seen.set! r true
    let mut stack : Array (Nat × Nat) := #[(r, 0)]
    while !stack.isEmpty do
      let (v, i) := stack.back!
      stack := stack.pop
      if h : i < out[v]!.size then
        stack := stack.push (v, i + 1)
        let w := out[v]![i]
        if !seen[w]! then seen := seen.set! w true; stack := stack.push (w, 0)
      else left := left.push v
  let mut comp := Array.replicate n n
  let mut k := 0
  for r in left.reverse do
    if comp[r]! != n then continue
    comp := comp.set! r k
    let mut stack := #[r]
    while !stack.isEmpty do
      let v := stack.back!
      stack := stack.pop
      for w in back[v]! do if comp[w]! = n then comp := comp.set! w k; stack := stack.push w
    k := k + 1
  return (comp, k)

def merge (a b : List Nat) : List Nat := b.foldl (fun a x => if a.contains x then a else x :: a) a

/-- Find the regions of f, given what the functions it calls ask for. -/
def solve (fns : Array Raw) (f : Raw) : Raw := Id.run do
  let k := f.sch.sig.rn
  let p := f.reg.depth.size
  let n := k + 1 + p + f.reg.metas
  let ix := fun (r : Nat) => if r ≥ metas then k + 1 + p + (r - metas) else if r ≥ opens then k + 1 + (r - opens) else r
  let mut es : Array (Nat × Nat) := f.reg.overs.map fun (a, b) => (ix a, ix b)
  for (g, inst) in f.reg.calls do
    let g := fns[g]!
    let at' := fun (r : Nat) => if r = 0 then 0 else ix (inst.getD (r - 1) 0)
    for s in [1:g.cls.size] do
      let r := g.cls[s]!
      if r != s then es := (es.push (at' s, at' r)).push (at' r, at' s)
    for (a, b) in g.outl do es := es.push (at' a, at' b)
  let mut out := Array.replicate n #[]
  let mut back := Array.replicate n #[]
  for (a, b) in es do if a != b then out := out.modify a (·.push b); back := back.modify b (·.push a)
  -- what outlives static is static
  let mut stack := #[0]
  let mut zero := (Array.replicate n false).set! 0 true
  while !stack.isEmpty do
    let v := stack.back!
    stack := stack.pop
    for w in back[v]! do if !zero[w]! then zero := zero.set! w true; stack := stack.push w
  let (comp, m) := comps n out back
  -- the fixed region of each component
  let mut rigid : Array (Option Nat) := Array.replicate m none
  for v in [0:n] do
    if zero[v]! then rigid := rigid.set! comp[v]! (some 0)
  for v in [1:k + 1 + p] do
    if (rigid[comp[v]!]!).isNone then rigid := rigid.set! comp[v]! (some v)
  let mut inn := Array.replicate m (#[] : Array Nat)
  let mut ous := Array.replicate m (#[] : Array Nat)
  for (a, b) in es do
    let (a, b) := (comp[a]!, comp[b]!)
    if a != b then inn := inn.modify b (·.push a); ous := ous.modify a (·.push b)
  let deep := fun (v : Nat) => f.reg.depth.getD (v - k - 1) 0
  -- from where a component gets what is in it: places of the signature, the deepest of the opened ones
  let mut src : Array (List Nat × Option Nat) := Array.replicate m ([], none)
  for c in [0:m] do
    let x := match rigid[c]! with
      | some 0 => ([], none)
      | some v => if v ≤ k then ([v], none) else ([], some v)
      | none => inn[c]!.foldl (fun (l, o) a =>
          let (l', o') := src[a]!
          (merge l l', match o, o' with | some x, some y => some (if deep x < deep y then y else x) | none, o | o, none => o)) ([], none)
    src := src.set! c x
  let mut snk : Array (List Nat) := Array.replicate m []
  for i in [0:m] do
    let c := m - 1 - i
    snk := snk.set! c (match rigid[c]! with
      | some v => if v != 0 && v ≤ k then [v] else []
      | none => ous[c]!.foldl (fun l a => merge l snk[a]!) [])
  let mut val := Array.replicate m 0
  for c in [0:m] do
    val := val.set! c (match rigid[c]! with
      | some v => v
      | none => match src[c]! with
        | ([], none) => 0
        | (_, some v) => v
        | ([v], none) => v
        | (_, none) => match snk[c]! with | v :: _ => v | [] => k + 1)
  let of := fun (v : Nat) => val[comp[v]!]!
  let mut outl : Std.HashSet (Nat × Nat) := {}
  for (a, b) in es do
    let (a, b) := (of a, of b)
    if a != b && a != 0 && b != 0 && a ≤ k && b ≤ k then outl := outl.insert (a, b)
  let found := (Array.range f.reg.metas).map fun j => let v := of (k + 1 + p + j); if v ≤ k then v else opens + (v - k - 1)
  let roots := f.reg.told.map fun (io, r) => (io, (src[comp[ix r]!]!).1)
  if f.fixed then return { f with found, roots }
  return { f with found, roots, cls := (Array.range (k + 1)).map of, outl := outl.toArray.qsort fun (a, b) (c, d) => a < c || a = c && b < d }

/-- The regions of all functions: again as long as a function called asks for more. -/
def solveAll (fns : Array Raw) : Array Raw := Id.run do
  let mut fns := fns
  let mut callers := Array.replicate fns.size (#[] : Array Nat)
  for h : i in [0:fns.size] do
    for (g, _) in fns[i].reg.calls do callers := callers.modify g (·.push i)
  let mut todo := (Array.range fns.size)
  let mut waits := Array.replicate fns.size true
  let mut left := 100 * fns.size + 1000
  while !todo.isEmpty && left > 0 do
    left := left - 1
    let i := todo.back!
    todo := todo.pop
    waits := waits.set! i false
    let g := solve fns fns[i]!
    if g.cls != fns[i]!.cls || g.outl != fns[i]!.outl then
      for c in callers[i]! do if !waits[c]! then waits := waits.set! c true; todo := todo.push c
    fns := fns.set! i g
  return fns

/-- Is memory made where the program says, or taken to end sooner than it does? -/
def Raw.honest (f : Raw) : Bool :=
  let of := fun r => if r ≥ metas then f.found.getD (r - metas) 0 else if r ≥ opens then r else f.cls.getD r 0
  let deep := fun r => f.reg.depth.getD (r - opens) 0
  f.reg.makes.all fun (a, b) =>
    let (a, b) := (of a, of b)
    a = b || a = 0 || if b ≥ opens then a < opens || deep a < deep b else b != 0 && f.outl.contains (a, b)

/-- Does it say of every region it is given and makes memory in, or works the registers of, that it does? -/
def Raw.tells (f : Raw) : Bool :=
  f.roots.all fun (io, vs) => vs.all fun v => f.sch.may.any fun (io', a) => io = io' && (a = v || f.cls.getD a 0 = f.cls.getD v 0)

/-- The places of the signature that are left, in order. -/
def Raw.reps (f : Raw) : List Nat := (List.range f.cls.size).filter fun s => s != 0 && f.cls[s]! = s
/-- The number of a region in the core. -/
def Raw.num (f : Raw) : Nat → Nat :=
  let reps := f.reps
  let rank : Array Nat := (Array.range f.cls.size).map fun s => ((reps.idxOf? (f.cls[s]!)).map (· + 1)).getD 0
  let base := fun r => if r ≥ opens then reps.length + f.reg.depth.getD (r - opens) 0 else rank.getD r 0
  fun r => if r ≥ metas then base (f.found.getD (r - metas) 0) else base r

partial def E.map (fns : Array Raw) (h : Nat → Nat) : E → E
  | .leaf l => .leaf (match l with
    | .prim k js t => .prim k js (T.map h t) | .mk k rs g js => .mk k (rs.map h) g js | .weak u r i => .weak u (h r) i
    | .new q r t i => .new q (r.map h) (T.map h t) i | .newArr q r t i x => .newArr q (r.map h) (T.map h t) i (fl x) | .renew t i j x => .renew (T.map h t) i j (fl x) | .arrOf r t js => .arrOf (h r) (T.map h t) js
    | .grow i j x => .grow i j (fl x) | .drop t i => .drop (T.map h t) i | l => l)
  | .bind a b => .bind (go a) (go b) | .ite i a b => .ite i (go a) (go b) | .loop js b => .loop js (go b) | .recur js t => .recur js (T.map h t)
  | .call f rs js => .call f ((fns[f]!.reps).map fun s => h (rs.getD (s - 1) 0)) js
  | .callv i rs js => .callv i (rs.map h) js
  | .sw r k i as d t => .sw r k i (arms as) (go d) (T.map h t) | .raise i u t => .raise i u (T.map h t) | .try t a b => .try t (go a) (go b) | .halt t => .halt (T.map h t)
  | .region b => .region (go b) | .borrow u i b => .borrow u i (go b) | .split i j b => .split i j (go b) | .par js ks zs a b => .par js ks zs (go a) (go b)
where
  go (e : E) : E := E.map fns h e
  fl : Fill → Fill | .tag k rs g => .tag k (rs.map h) g | x => x
  arms : Arms → Arms | .nil => .nil | .arm b r => .arm (go b) (arms r) | .skip r => .skip (arms r)

/-! ### Programs -/

/-- The body of a function of the core. -/
def bodyOf (src : Src) (g : Sch) : M E := do
  let n := g.sig.ps.length
  -- a region for what is lent for a while and to nobody that is known
  let _ ← openR 1
  let c : C := { n, d := 1 }
  match src with
  | .defn f as =>
    let some d := (← read).fns.get? f | throw s!"the function {f}"
    let some b := d.field ":body" | fail d "no body"
    -- (what `kic` wrote to free an array and what its elements own)
    if f = "dropa%" then return .region (.leaf (.drop (g.sig.ps.headD .unit) 0))
    let ps := ((d.field ":in").map S.kids).getD []
    let c := { c with tys := d.gens.zip as, rgns := g.makes }
    let rec go (c : C) : List ((S × T) × Nat) → M X
      | [] => ex c b (some g.sig.out)
      | ((p, t), i) :: r => newVar c (S.nth p 0).word (n - 1 - i) t b (go · r)
    return .region (← go c (ps.zip g.sig.ps).zipIdx).1
  | .wrap (.defn f _) _ =>
    let vars := g.sig.ps.zipIdx.map fun (t, i) => (s!"%p{i}", ({ l := n - 1 - i, t } : Var))
    return .region (← call { c with vars } (.l (.a f 0 :: vars.map fun (w, _) => .a w 0) 0) none (some g.sig.out)).1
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

def Src.show (st : St) : Src → String
  | .defn n as => if as.isEmpty then n else s!"{n} {(as.map (T.show st))}" | .wrap s _ => s.show st ++ " as a value"

/-- Which types may be copied: all but those that hold what may not. -/
def copyTable (datas : Array (Array (List T))) (res : Array Bool) : Array Bool := Id.run do
  let mut ok := res.map (!·)
  let mut again := true
  while again do
    again := false
    for h : k in [0:datas.size] do
      if ok[k]! && !(datas[k].all fun ts => ts.all (T.copy ⟨datas, ok, #[]⟩)) then ok := ok.set! k false; again := true
  return ok

/-- The types declared `:univ lin`: resources that must be used. -/
def resTable (tb : Tab) (st : St) : Array Bool :=
  st.dataOf.map fun (n, _) => ((tb.types.get? n).bind (·.field ":univ")).any (·.word = "lin")
/-- Which types hold something that must be used. -/
def holdTable (datas : Array (Array (List T))) (res : Array Bool) : Array Bool := Id.run do
  let mut on := res
  let mut again := true
  while again do
    again := false
    for h : k in [0:datas.size] do
      if !on[k]! && datas[k].any fun ts => ts.any (T.lin on) then on := on.set! k true; again := true
  return on

/-- The program, and the functions that could not be read, with the reason; those are left as ones that stop. -/
def program (forms : List S) : Prog × Array Raw × List (String × String) × St × Array Bool := Id.run do
  let (tb, order) := table forms
  let mut st : St := {}
  let mut bad : List (String × String) := []
  for n in order do
    let some d := tb.fns.get? n | continue
    if !d.gens.isEmpty || d.head = "extern" then continue
    match (schOf d [] >>= fnNo (.defn n [])).run tb |>.run st with
    | .ok (_, s) => st := s
    | .error e => bad := (n, e) :: bad
  let mut raws : Array Raw := #[]
  while raws.size < st.fns.size do
    let (src, g) := st.fns[raws.size]!
    let cls := Array.range (g.sig.rn + 1)
    let fixed := src matches .wrap ..
    let raw : Raw := { src, sch := g, body := .halt g.sig.out, reg := {}, cls, fixed, outl := if fixed then g.sig.outl.toArray else #[] }
    match ((bodyOf src g).run tb).run { st with reg := {}, seen := {} } with
    | .ok (b, s) => st := s; raws := raws.push { raw with body := b, reg := s.reg }
    | .error e => bad := (src.show st, e) :: bad; raws := raws.push raw
  raws := solveAll raws
  for f in raws do if !f.honest then bad := (f.src.show st, "the region memory is made in") :: bad
  for f in raws do if !f.tells then bad := (f.src.show st, "an (alloc r) or (mmio r) that :eff does not name") :: bad
  let fns := raws.map fun f =>
    let h := f.num
    let g := f.sch.sig
    { sig := { g with rn := f.reps.length, ps := g.ps.map (T.map h), out := T.map h g.out, outl := if f.fixed then g.outl else (f.outl.toList.map fun (a, b) => (h a, h b)) }, body := E.map raws h f.body : Fn }
  return ({ D := { datas := st.datas, copies := copyTable st.datas (resTable tb st), fns := st.sigs }, fns, exts := st.exts }, raws, bad.reverse, st, holdTable st.datas (resTable tb st))

/-- Where the checker says no: for work on this file. -/
partial def why (P : Prog) (st : St) (x : At) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) (e : E) : String :=
  let ts := fun (js : List Nat) => " ".intercalate (js.map fun j => match Γ[j]? with | some (t, m) => s!"{t.show st}:{reprStr m}" | none => "?")
  let env := s!" [n {x.n} np {x.np} outl {x.outl}]"
  match e with
  | .bind a b => match infer P x keep Γ none R F a with
    | some (t, Γ) => why P st x keep ((t, .free) :: Γ) L R F b | none => why P st x keep Γ none R F a
  | .ite i a b => match infer P x keep Γ L R F a, infer P x keep Γ L R F b with
    | none, _ => why P st x keep Γ L R F a | _, none => why P st x keep Γ L R F b
    | some (t, _), some (u, _) => s!"if {ts [i]}: {t.show st} / {u.show st}{env}"
  | .loop js b => match uses P.D keep Γ js with
    | some (us, Γ) => why P st x Γ.length (fresh us ++ Γ) (some us) R F b | none => s!"loop {ts js}"
  | .recur js _ => s!"recur {ts js} for {(L.getD []).map (T.show st)}"
  | .call f rs js => match P.fns[f]? with
    | some g => s!"call {f} {rs} of {g.sig.ps.map fun t => (t.sub rs).show st} outl {g.sig.outl.map fun (a, b) => (rg rs a, rg rs b)} errs {g.sig.errs.map (T.show st)} in {R.map (T.show st)} effs {g.sig.effs} in {F} with {ts js}{env}" | none => "call"
  | .callv i rs js => s!"callv {rs} {ts (i :: js)}"
  | .sw r _ i arms d t => match use P.D keep Γ i with
    | some (.data k rs, Γ) => go Γ (T.sub rs) t d ((P.D.datas.getD k #[]).toList) arms
    | some (.ref u a (.data k rs), Γ) => go Γ (fun t => .ref u a (t.sub rs)) t d ((P.D.datas.getD k #[]).toList) arms
    | _ => s!"match {r} {ts [i]} keep {keep} of {Γ.length} at {i}"
  | .raise i u _ => s!"raise {ts [i]} as {u.show st}"
  | .try u a b => match infer P x Γ.length Γ none (u :: R) F a with
    | some (t, _) => match infer P x keep ((u, .free) :: Γ) L R F b with
      | some (t', _) => s!"try {t.show st} / {t'.show st}" | none => why P st x keep ((u, .free) :: Γ) L R F b
    | none => why P st x Γ.length Γ none (u :: R) F a
  | .region b => if !stay x.n Γ L then s!"region: stay{env}" else match infer P { x with n := x.n + 1 } keep Γ L R F b with
    | some (t, _) => s!"region gives {t.show st}{env}" | none => why P st { x with n := x.n + 1 } keep Γ L R F b
  | .borrow u i b => match Γ[i]? with
    | some (t, m) => match Ki.Own.lend (x.n + 1) u t m with
      | some (t', m') =>
        let Γ' := (T.ref u (x.n + 1) t', Mark.free) :: Γ.set i (t, m')
        match infer P { x with n := x.n + 1 } keep Γ' L R F b with
        | some (t, _) => s!"borrow gives {t.show st}{env}" | none => why P st { x with n := x.n + 1 } keep Γ' L R F b
      | none => s!"borrow {u} {ts [i]}"
    | none => "borrow"
  | .split i j b => match uses P.D keep Γ [i, j] with
    | some ([t, _], Γ) => why P st x keep (fresh [t, t] ++ Γ) L R F b | _ => s!"split {ts [i, j]}"
  | .par js ks zs a b =>
    let y := { x with n := x.n + 1 }
    if !stay x.n Γ none then s!"par: stay{env}"
    else if !Ki.Own.apart P.D Γ js ks zs then "par: a variable of neither"
    else match infer P y keep (seen P.D x.n ks zs Γ) none [] F a with
      | none => "par, first: " ++ why P st y keep (seen P.D x.n ks zs Γ) none [] F a
      | some (t, Δ) =>
        let Γ' := seen P.D x.n js zs (after P.D ks zs Γ Δ)
        match infer P y keep Γ' none [] F b with
        | none => "par, second: " ++ why P st y keep Γ' none [] F b
        | some (u, _) => s!"par: {t.show st} / {u.show st}"
  | .leaf l => s!"{(reprStr l).take 300} with {ts ((List.range 4))}{env} keep {keep} of {Γ.length}"
  | .halt _ => "halt"
where
  go (Γ : Env) (w : T → T) (t : T) (d : E) : List (List T) → Arms → String
    | ts :: vs, .arm b r => match infer P x keep (fresh (ts.map w) ++ Γ) L R F b with
      | some (u, _) => if u = t then go Γ w t d vs r else s!"arm {u.show st} for {t.show st}"
      | none => why P st x keep (fresh (ts.map w) ++ Γ) L R F b
    | _ :: vs, .skip r => match infer P x keep Γ L R F d with
      | some (u, _) => if u = t then go Γ w t d vs r else s!"arm {u.show st} for {t.show st}"
      | none => why P st x keep Γ L R F d
    | [], .nil => "match: nothing wrong"
    | _, _ => "match: arms"

/-- Checks the text; what is wrong, line by line, and the sums. -/
def check (text : ByteArray) (more : Bool := false) : List String × Bool := Id.run do
  let forms := Ki.Read.parse text
  let (P, raws, bad, st, holds) := program forms
  let K : Kept := ⟨P, holds⟩
  let mut said : List String := bad.map fun (n, e) => s!"types not read: {n}: {e}"
  let mut n := 0
  for (f, i) in P.fns.toList.zipIdx do
    let g := f.sig
    let x : At := ⟨g.rn, g.rn, g.outl⟩
    match infer P x 0 (fresh g.ps) none g.errs g.effs f.body with
    | some (t, _) =>
      if t = g.out && t.upto g.rn && g.ps.all (T.upto g.rn) then
        if K.fn f then n := n + 1 else said := said ++ [s!"an owner forgotten: {(raws.getD i default).src.show st}"]
      else said := said ++ [s!"types not right: {(raws.getD i default).src.show st}: gives {t.show st} not {g.out.show st}"]
    | none => said := said ++ [s!"types not right: {(raws.getD i default).src.show st}" ++ if more then ": " ++ why P st x 0 (fresh g.ps) none g.errs g.effs f.body else ""]
  if !K.fine then said := said ++ ["types not read: which of them hold what must be used"]
  let ok := said.isEmpty && P.check
  return (said ++ [s!"types right in {n - bad.length} of {P.fns.size} functions"], ok)
end Ki.Own.Read
