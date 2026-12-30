import Ki.Own.Core
/-!
# Nothing that must be freed is forgotten

`checked_safe` (`Sound.lean`) says that what is owned is used at most once. This looks for the rest: a variable that owns something of the heap, or is a
resource that must be closed, and is still there where its name ends. No theorem speaks of it: a mistake here loses memory, and never uses it wrongly.

What is alive when an error leaves a function is freed by the code that `kic` writes there (`ki-check code` compares that), so `raise` is no loss here.
-/
namespace Ki.Own

/-- What must be used. res: the types declared so; holds: those with a part that must be. -/
def T.lin (holds : Array Bool) : T → Bool
  | .own _ => true | .arr t => t.lin holds | .data k _ => holds.getD k false | _ => false

/-- A variable: its type, its mark, and whether it may be forgotten: it is the cell of a variable of the program. -/
structure Kept where
  P : Prog
  holds : Array Bool

abbrev Left := Option (Env × List Bool)

def Kept.lost (K : Kept) (Γ : Env) (q : List Bool) (n : Nat) : Bool :=
  ((Γ.zip q).take n).any fun ((t, m), f) => !f && m != .moved && t.lin K.holds

/-- After two ways: what is owned is gone after both, or after neither. A way that does not come back says nothing. -/
def Kept.both (K : Kept) : Left → Left → Except String Left
  | none, b => .ok b | a, none => .ok a
  | some (Γ, q), some (Δ, _) =>
    if (Γ.zip (Δ.zip q)).any fun ((t, a), (_, b), f) => !f && t.lin K.holds && (a == .moved) != (b == .moved) then .error "used on one way only"
    else .ok (some (join Γ Δ, q))

mutual
/-- The type of e and what is left after it, for a program that `infer` takes. -/
partial def Kept.go (K : Kept) (x : At) (keep : Nat) (Γ : Env) (q : List Bool) (e : E) : Except String (T × Left) :=
  let D := K.P.D
  -- names that begin here: they are gone where they end
  let inner := fun (keep : Nat) (ts : List T) (fs : List Bool) (Γ : Env) (q : List Bool) (b : E) => do
    let (t, l) ← K.go x keep (fresh ts ++ Γ) (fs ++ q) b
    match l with
    | none => return (t, none)
    | some (Δ, q') =>
      if K.lost Δ q' ts.length then throw "forgotten"
      return (t, some (Δ.drop ts.length, q))
  let odd {α} : Except String α := .error "not as the types say"
  match e with
  | .leaf l =>
    match inferLeaf K.P x keep Γ l with
    | none => odd
    | some (t, Δ) =>
      let over := match l with
        | .store i _ => (match Γ[i]? with | some (.ref _ _ u, _) => u.lin K.holds | _ => false)
        | .new _ (some _) u _ | .newArr _ (some _) u _ _ | .arrOf _ u _ => u.lin K.holds
        | _ => false
      if over then .error "put where nothing frees it, or written over" else
      return (t, some (Δ, q))
  | .bind a b => do
    let (t, l) ← K.go x keep Γ q a
    match l with
    | none =>
      -- (what follows is never done; its type is still wanted)
      match K.go x keep ((t, .free) :: Γ) (true :: q) b with | .ok (u, _) => return (u, none) | .error _ => return (t, none)
    | some (Γ, q) =>
      let quiet := match a with | .leaf (.new true none u _) | .leaf (.newArr true none u _ _) => !u.lin K.holds | _ => false
      inner keep [t] [quiet] Γ q b
  | .ite _ a b => do
    let (t, l) ← K.go x keep Γ q a
    let (_, m) ← K.go x keep Γ q b
    return (t, ← K.both l m)
  | .loop js b => match uses D keep Γ js with
    | some (ts, Γ) => inner Γ.length ts (ts.map fun _ => false) Γ q b
    | none => odd
  | .recur js t => match uses D keep Γ js with
    | some (_, Δ) => if K.lost Δ q (Δ.length - keep) then .error "forgotten at recur" else return (t, none)
    | none => odd
  | .call f rs js => match K.P.fns[f]?, uses D keep Γ js with
    | some g, some (_, Γ) => return (g.sig.out.sub rs, some (Γ, q)) | _, _ => odd
  | .callv i rs js => match Γ[i]?, uses D keep Γ js with
    | some (.fn k, _), some (_, Γ) => match D.fns[k]? with | some g => return (g.out.sub rs, some (Γ, q)) | none => odd
    | _, _ => odd
  | .sw _ _ i as d t => match use D keep Γ i with
    | some (.data k rs, Γ) => return (t, ← K.arms x keep Γ q (T.sub rs) d (D.datas.getD k #[]).toList as)
    | some (.ref u a (.data k rs), Γ) => return (t, ← K.arms x keep Γ q (fun t => .ref u a (t.sub rs)) d (D.datas.getD k #[]).toList as)
    | _ => odd
  | .raise _ _ t | .halt t => return (t, none)
  | .try u a b => do
    let (t, l) ← K.go x Γ.length Γ q a
    let (_, m) ← inner keep [u] [false] Γ q b
    return (t, ← K.both (l.map fun _ => (Γ, q)) m)
  | .region b => K.go { x with n := x.n + 1 } keep Γ q b
  | .borrow u i b => match Γ[i]? with
    | some (t, m) => match lend (x.n + 1) u t m with
      | some (t', m') => do
        let (t1, l) ← K.go { x with n := x.n + 1 } keep ((.ref u (x.n + 1) t', .free) :: Γ.set i (t, m')) (true :: q) b
        return (t1, l.map fun (Δ, _) => ((Δ.drop 1).set i (t, m), q))
      | none => odd
    | none => odd
  | .split i j b => match uses D keep Γ [i, j] with
    | some ([t, _], Γ) => inner keep [t, t] [false, false] Γ q b | _ => odd
  | .par js ks zs a b => do
    let y := { x with n := x.n + 1 }
    match ← K.go y keep (seen D x.n ks zs Γ) q a with
    | (_, none) => return (.unit, none)
    | (_, some (Δ, _)) =>
      let Γ := after D ks zs Γ Δ
      match ← K.go y keep (seen D x.n js zs Γ) q b with
      | (_, none) => return (.unit, none)
      | (_, some (Δ, _)) => return (.unit, some (after D js zs Γ Δ, q))
partial def Kept.arms (K : Kept) (x : At) (keep : Nat) (Γ : Env) (q : List Bool) (w : T → T) (d : E) : List (List T) → Arms → Except String Left
  | ts :: vs, .arm b r => do
    let ts := ts.map w
    let (_, l) ← K.go x keep (fresh ts ++ Γ) (ts.map (fun _ => false) ++ q) b
    let l ← match l with
      | none => pure none
      | some (Δ, _) => if K.lost Δ (ts.map (fun _ => false) ++ q) ts.length then throw "a part forgotten" else pure (some (Δ.drop ts.length, q))
    K.both l (← K.arms x keep Γ q w d vs r)
  | ts :: vs, .skip r => do
    let (_, l) ← K.go x keep Γ q d
    if l.isSome && (ts.map w).any (T.lin K.holds) then throw "a part forgotten"
    K.both l (← K.arms x keep Γ q w d vs r)
  | _, _ => return none
end

/-- What a function forgets; none: nothing. -/
def Kept.fn (K : Kept) (f : Fn) : Option String :=
  let g := f.sig
  match K.go ⟨g.rn, g.rn, g.outl⟩ 0 (fresh g.ps) (g.ps.map fun _ => false) f.body with
  | .error e => some e
  | .ok (_, none) => none
  | .ok (_, some (Δ, q)) => if K.lost Δ q Δ.length then some "an argument forgotten" else none
end Ki.Own
