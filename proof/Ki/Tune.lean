import Ki.Read
/-!
Drops the guesses that do not hold and keeps the checks that cannot be shown needless, until the checker says yes. Nothing rests
on this: what comes out is given to `checkProg`.
-/
namespace Ki.Tune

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

/-- `says`, and what F says of the number m in memory, said of the value at place n. -/
def told (F : List Cond) (n : Nat) (m : Term) (says : Cond) : Cond :=
  let own := conj says
  let new := (F.flatMap conj).filterMap fun c => let d := swapIn m (.val n) c; if d == c || own.contains d then none else some d
  (own ++ new.eraseDups.take 12).foldr .and .tt

/-- Conditions wanted of a value or of a loop, each with its number. -/
structure Goal where
  id : Nat
  base : Nat
  count : Nat := 0
  /-- how many ways are tried: fewer for guesses -/
  work : Nat := 4
  conds : List (Nat × Cond)

structure St where
  next : Nat := 0
  bad : Std.HashSet (Nat × Nat) := {}
  /-- 0: a quick look, 3: a thorough one -/
  deep : Nat := 0

abbrev M := StateM St

def goal (base count : Nat) (c : Cond) : M Goal := modifyGet fun s =>
  ({ id := s.next, base, count, work := 4 + s.deep, conds := (conj c).zipIdx.map fun (c, i) => (i, c) }, { s with next := s.next + 1 })

def Goal.left (g : Goal) : M Goal := do
  let s ← get
  return { g with conds := g.conds.filter fun (i, _) => !s.bad.contains (g.id, i) }

def Goal.cond (g : Goal) : Cond := (g.conds.map (·.2)).foldr .and .tt

/-- Those that do not follow from F are marked. -/
def want (F : List Cond) (g : Goal) (args : List Atom) : M Unit := do
  let fs := F.flatMap conj
  for (i, q) in g.conds do
    if !(← get).bad.contains (g.id, i) then
      if !(conj (q.inst g.base args)).all (entails1 g.work fs) then modify fun s => { s with bad := s.bad.insert (g.id, i) }

def look (F : List Cond) (k : Chk) (c : Cond) : Chk := if k.isKept || entails F c then k else .kept

partial def tune (P : Prog) (n : Nat) (F : List Cond) (post : Option Goal) (loop : Option Goal) (e : Exp) : M Exp := do
  let leaf (e : Exp) : M Exp := do
    if let some g := post then want (fact P n e :: keep n (writes P e) F) g [.var n]
    return e
  match e with
  | .arith op t k a b => leaf (.arith op t (if k.isKept || needless F op t a b then k else .kept) a b)
  | .cast t k a => leaf (.cast t (look F k (within t a.num)) a)
  | .get t m k a i => leaf (.get t m (look F k (inside a i)) a i)
  | .set t m k a i v => leaf (.set t m (look F k (inside a i)) a i v)
  | .halt => return e
  | .ite c a b => return .ite c (← tune P n (c :: F) post loop a) (← tune P n (.not c :: F) post loop b)
  | .bind x says body =>
    let g ← goal n 0 says
    let hard := match x with | .ite .. | .loop .. | .bind .. => true | _ => false
    -- a number read from memory: what is known of the place holds of it, also when the place is written later
    let says := match x with
      | .load t k a => told F n (.mem t k a (.lit 0)) says
      | .get (some t) k _ a i => told F n (.mem t k a i.num) says
      -- a length taken is what is known of the length: one step less for the search
      | .len a => told F n a.len says
      | _ => says
    let g ← if says == .tt then pure g else goal n 0 says
    let x ← tune P n F (some (if hard then g else { g with work := 3 })) none x
    let says := (← g.left).cond
    return .bind x says (← tune P (n + 1) (says :: fact P n x :: (besides n F x ++ keep n (writes P x) F)) post loop body)
  | .loop inits inv body =>
    let g ← goal n inits.length inv
    want F g inits
    let rec go (g : Goal) : M Exp := do
      let g ← g.left
      let body' ← tune P (n + inits.length) (g.cond :: keep n (writes P body) F) post (some g) body
      let h ← g.left
      if h.conds.length = g.conds.length then return .loop inits g.cond body' else go h
    go g
  | .recur args =>
    if let some g := loop then want F g args
    return e
  | .call k f args => match P[f]? with
    | none => return e
    | some d => leaf (.call (look F k (d.pre.inst 0 args)) f args)
  | e => leaf e

/-- The checks left out in e: their places, as often as they are there. -/
def claims : Exp → List (Char × Nat)
  | .arith op _ (.left p) _ _ => [((match op with | .add => '+' | .sub => '-' | .mul => '*' | .div => '/' | _ => '%'), p)]
  | .cast _ (.left p) _ => [('c', p)]
  | .get _ _ (.left p) _ _ => [('g', p)]
  | .set _ _ (.left p) _ _ _ => [('s', p)]
  | .call (.left p) _ _ => [if p < 2 ^ 40 then ('p', p) else ('v', p - 2 ^ 40)]
  | .ite _ a b => claims a ++ claims b
  | .bind x _ b => claims x ++ claims b
  | .loop _ _ b => claims b
  | _ => []

/-- P: the program, of which f is number i. Its `:post` goes on being tried on itself while parts of it are dropped. -/
partial def tuneAt (deep : Nat) (P : Prog) (i : Nat) (f : Fun) : Fun :=
  let (e, q) := (do
    let g ← goal f.arity 0 f.post
    let e ← tune (P.set i f) f.arity [f.pre] (some { g with work := 7 }) none f.body
    return (e, ← g.left) : M (Exp × Goal)).run' { deep }
  if q.conds.length = (conj f.post).length then { f with body := e, post := q.cond } else tuneAt deep P i { f with post := q.cond }

/-- A quick look; if something was not shown, a thorough one. -/
def tuneFun (P : Prog) (i : Nat) (f : Fun) : Fun :=
  let g := tuneAt 0 P i f
  -- (the second copy of a function does not know its `:pre`, so its `:post` is often not shown)
  if (claims g.body).length = (claims f.body).length && (i % 2 = 1 || (conj g.post).length = (conj f.post).length) then g else tuneAt 3 P i f

def callees : Exp → List Nat
  | .call _ f _ => [f]
  | .ite _ a b => callees a ++ callees b
  | .bind x _ b => callees x ++ callees b
  | .loop _ _ b => callees b
  | _ => []

/-- What each function may write, with all it calls. -/
partial def touches (fs : Array Fun) : Array Fun := Id.run do
  let blank : List Fun := List.replicate fs.size default
  let direct := fs.map fun f => (writes blank f.body).flat
  let calls := fs.map fun f => (callees f.body).eraseDups
  let rec go (w : Array Touch) : Array Touch :=
    let v := w.zipIdx.map fun (x, i) => (calls[i]!).foldl (fun x c => x.join (w.getD c .every)) x
    if v == w then w else go v
  return (fs.zip (go direct)).map fun (f, w) => { f with touch := w }

end Ki.Tune
