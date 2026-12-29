import Ki.Read
import Ki.Ends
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
  | .loop inits inv dec body =>
    let g ← goal n inits.length inv
    want F g inits
    let rec go (g : Goal) : M Exp := do
      let g ← g.left
      let body' ← tune P (n + inits.length) (g.cond :: keep n (writes P body) F) post (some g) body
      let h ← g.left
      if h.conds.length = g.conds.length then return .loop inits g.cond dec body' else go h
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
  | .loop _ _ _ b => claims b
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
  | .loop _ _ _ b => callees b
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

/-- Is there a loop with no measure in it? -/
def open' : Exp → Bool
  | .ite _ a b | .bind a _ b => open' a || open' b
  | .loop _ _ d b => d.isNone || open' b
  | _ => false

/-- For each function a number above those of the functions it calls, but for those that call each other: they have the same (Tarjan). -/
partial def ranks (calls : Array (List Nat)) : Array Nat := Id.run do
  let n := calls.size
  let mut rank := Array.replicate n 0
  let mut seen := Array.replicate n 0
  let mut low := Array.replicate n 0
  let mut on := Array.replicate n false
  let mut stack : List Nat := []
  let mut next := 1
  let mut group := 1
  for r in List.range n do
    if seen[r]! != 0 then continue
    let mut work : List (Nat × List Nat) := [(r, calls[r]!)]
    seen := seen.set! r next; low := low.set! r next; next := next + 1; stack := r :: stack; on := on.set! r true
    while !work.isEmpty do
      match work with
      | [] => pure ()
      | (v, c :: cs) :: up =>
        work := (v, cs) :: up
        if c ≥ n then pure ()
        else if seen[c]! = 0 then
          seen := seen.set! c next; low := low.set! c next; next := next + 1; stack := c :: stack; on := on.set! c true
          work := (c, calls[c]!) :: work
        else if on[c]! then low := low.set! v (min low[v]! seen[c]!)
      | (v, []) :: up =>
        work := up
        if let (u, _) :: _ := up then low := low.set! u (min low[u]! low[v]!)
        if low[v]! = seen[v]! then
          let mut going := true
          while going do
            match stack with
            | [] => going := false
            | x :: r => stack := r; on := on.set! x false; rank := rank.set! x group; going := x != v
          group := group + 1
  return rank

/-- The measures: the number of the group first. Taken away where `endsFun` says no, until it says yes to the rest. -/
partial def measures (fs : Array Fun) : Array Fun := Id.run do
  let calls := fs.map fun f => (callees f.body).eraseDups
  let rank := ranks calls
  let mut fs := fs.zipIdx.map fun (f, i) => { f with dec := if open' f.body then none else f.dec.map fun ms => .lit rank[i]! :: ms }
  let mut todo := fs.map fun f => f.dec.isSome
  while todo.contains true do
    -- first what needs no look at the bodies
    let mut more := true
    while more do
      let now := fs
      more := false
      for (f, i) in now.zipIdx do
        if f.dec.isSome && (calls[i]!).any fun c => ((now[c]?).bind (·.dec)).isNone then fs := fs.set! i { f with dec := none }; more := true
    let P := fs.toList
    let was := todo
    let no := (fs.zipIdx.map fun (f, i) => if was[i]! && f.dec.isSome then some (Task.spawn fun _ => endsFun P f) else none).map fun t => t.map (·.get) == some false
    todo := calls.map fun cs => cs.any fun c => no[c]?.getD false
    fs := fs.zipIdx.map fun (f, i) => if no[i]! then { f with dec := none } else f
    todo := todo.zipIdx.map fun (b, i) => b && fs[i]!.dec.isSome
  return fs

end Ki.Tune
