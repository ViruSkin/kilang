import Ki.Own.Core
/-!
# Nothing that must be freed is forgotten

`checked_safe` (`Sound.lean`) says that what is owned is used at most once. This looks for the rest: a variable that owns something of the heap, or is a
resource that must be closed, and is still there where its name ends. That it finds every such cell of the heap is a theorem: `checked_kept` (`Keep.lean`).

What is alive when an error leaves a function is freed by the code that `kic` writes there (`ki-check code` compares that), so `raise` is no loss here.
-/
namespace Ki.Own

/-- What must be used. holds: the types declared so, and those with a part that must be. -/
def T.lin (holds : Array Bool) : T → Bool
  | .own _ => true | .arr t => t.lin holds | .data k _ => holds.getD k false | _ => false

structure Kept where
  P : Prog
  holds : Array Bool

/-- For each variable: what it still has to be used for, as a value of that type. -/
abbrev Owed := List (Option T)

/-- What is to be used of a new variable of type t. -/
def Kept.heed (K : Kept) (t : T) : Option T := if t.lin K.holds then some t else none

/-- What is left of o when the variables Γ became Δ: those that were moved are used. -/
def spend : Env → Env → Owed → Option Owed
  | (t, a) :: Γ, (_, b) :: Δ, w :: o =>
    if a = .free ∧ b = .moved then (if w = none ∨ w = some t then (spend Γ Δ o).map (none :: ·) else none) else (spend Γ Δ o).map (w :: ·)
  | _, _, o => some o

/-- The first n names end: nothing may be left of them. -/
def pop (n : Nat) : Option Owed → Option (Option Owed)
  | none => some none
  | some o => if (o.take n).all Option.isNone then some (some (o.drop n)) else none

/-- After two ways the same is left. A way that does not come back (`none`) says nothing. -/
def both : Option Owed → Option Owed → Option (Option Owed)
  | none, b => some b | a, none => some a
  | some a, some b => if a = b then some (some a) else none

/-- No part, no element, no owner. -/
def T.atom : T → Bool | .arr _ | .data .. | .own _ => false | _ => true
/-- An atom, or a value of a type whose parts are. -/
def T.simple (D : Decls) : T → Bool | .data k _ => (D.datas.getD k #[]).all (·.all T.atom) | t => t.atom

/-- Is something that must be used put where nothing frees it, given to something outside with an owner in it, or written over? -/
def Kept.over (K : Kept) (Γ : Env) : Leaf → Bool
  | .store i _ => match Γ[i]? with | some (.ref _ _ u, _) => u.lin K.holds | _ => false
  | .prim _ js _ => js.any fun j => match Γ[j]? with | some (t, _) => t.lin K.holds && !t.simple K.P.D | _ => false
  | .new _ (some _) u _ | .newArr _ (some _) u _ _ | .arrOf _ u _ => u.lin K.holds
  | _ => false

/-- The cell of a variable of the program, with nothing in it that must be used: `kic` frees it where the variable ends. -/
def Kept.quiet (K : Kept) : E → Bool
  | .leaf (.new true none u _) | .leaf (.newArr true none u _ _) => !u.lin K.holds | _ => false

/-- Does a variant that has no arm of its own hold something that must be used? -/
def Kept.skips (K : Kept) : List (List T) → Arms → Bool
  | ts :: vs, .skip r => ts.any (T.lin K.holds) || K.skips vs r
  | _ :: vs, .arm _ r => K.skips vs r
  | _, _ => false

mutual
/-- What is still to be used after e of what was before it (o); `some none`: e does not come back. The first ones are as for `infer`; back: what is to be used
of the variables around the loop when its next round begins. For a program that `infer` takes. -/
def Kept.owe (K : Kept) (x : At) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) (back o : Owed) : E → Option (Option Owed)
  | .leaf l => match inferLeaf K.P x keep Γ l with
    | some (_, Δ) => if K.over Γ l then none else (spend Γ Δ o).map some
    | none => none
  | .bind a b => match infer K.P x keep Γ none R F a, K.owe x keep Γ none R F [] o a with
    | some (t, Γ), some (some o) => (K.owe x keep ((t, .free) :: Γ) L R F back ((if K.quiet a then none else K.heed t) :: o) b).bind (pop 1)
    | some _, some none => some none
    | _, _ => none
  | .ite _ a b => match K.owe x keep Γ L R F back o a, K.owe x keep Γ L R F back o b with
    | some l, some m => both l m | _, _ => none
  | .loop js b => match uses K.P.D keep Γ js with
    | some (ts, Δ) => match spend Γ Δ o with
      | some o => (K.owe x Δ.length (fresh ts ++ Δ) (some ts) R F o (ts.map K.heed ++ o) b).bind (pop ts.length)
      | none => none
    | none => none
  | .recur js _ => match uses K.P.D keep Γ js with
    | some (_, Δ) => match spend Γ Δ o with
      | some o => if o = List.replicate (o.length - back.length) none ++ back then some none else none
      | none => none
    | none => none
  | .call _ _ js | .callv _ _ js => match uses K.P.D keep Γ js with
    | some (_, Δ) => (spend Γ Δ o).map some
    | none => none
  | .sw _ _ i as d _ => match use K.P.D keep Γ i with
    | some (.data k rs, Δ) => match spend Γ Δ o with
      | some o' =>
        let vs := (K.P.D.datas.getD k #[]).toList
        -- (what a variant without an arm holds is not used by d)
        K.oweArms x keep Δ L R F back o' (T.sub rs) (K.owe x keep Δ L R F back (if K.skips vs as then o else o') d) vs as
      | none => none
    | some (.ref u a (.data k rs), Δ) => match spend Γ Δ o with
      | some o' => K.oweArms x keep Δ L R F back o' (fun t => .ref u a (t.sub rs)) (K.owe x keep Δ L R F back o' d) (K.P.D.datas.getD k #[]).toList as
      | none => none
    | _ => none
  | .raise .. | .halt _ => some none
  | .try u a b => match K.owe x Γ.length Γ none (u :: R) F [] o a, K.owe x keep ((u, .free) :: Γ) L R F back (K.heed u :: o) b with
    | some l, some m => (pop 1 m).bind (both l) | _, _ => none
  | .region b => K.owe { x with n := x.n + 1 } keep Γ L R F back o b
  | .borrow u i b => match Γ[i]? with
    | some (t, m) => match lend (x.n + 1) u t m with
      | some (t', m') => (K.owe { x with n := x.n + 1 } keep ((.ref u (x.n + 1) t', .free) :: Γ.set i (t, m')) L R F back (none :: o) b).bind (pop 1)
      | none => none
    | none => none
  | .split i j b => match uses K.P.D keep Γ [i, j] with
    | some ([t, _], Δ) => match spend Γ Δ o with
      | some o => (K.owe x keep (fresh [t, t] ++ Δ) L R F back (none :: none :: o) b).bind (pop 2)
      | none => none
    | _ => none
  | .par js ks zs a b =>
    match infer K.P { x with n := x.n + 1 } keep (seen K.P.D x.n ks zs Γ) none [] F a, K.owe { x with n := x.n + 1 } keep (seen K.P.D x.n ks zs Γ) none [] F [] o a with
    | some (_, Δ), some (some o) => K.owe { x with n := x.n + 1 } keep (seen K.P.D x.n js zs (after K.P.D ks zs Γ Δ)) none [] F [] o b
    | some _, some none => some none
    | _, _ => none
/-- The same of the arms, one for each of the variants. w: what the parts are seen as; d: what is left after what the arms left out do. -/
def Kept.oweArms (K : Kept) (x : At) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) (back o : Owed) (w : T → T) (d : Option (Option Owed)) :
    List (List T) → Arms → Option (Option Owed)
  | ts :: vs, .arm b r => match K.owe x keep (fresh (ts.map w) ++ Γ) L R F back ((ts.map w).map K.heed ++ o) b, K.oweArms x keep Γ L R F back o w d vs r with
    | some l, some m => (pop ts.length l).bind (both · m) | _, _ => none
  | _ :: vs, .skip r => match d, K.oweArms x keep Γ L R F back o w d vs r with
    | some l, some m => both l m | _, _ => none
  | _, _ => some none
end

/-- Is every type said to hold nothing that must be used one whose parts do not either? -/
def Kept.fine (K : Kept) : Bool := (List.range K.P.D.datas.size).all fun k => K.holds.getD k false || (K.P.D.datas.getD k #[]).all fun ts => ts.all fun t => !t.lin K.holds

/-- Does the function forget nothing? -/
def Kept.fn (K : Kept) (f : Fn) : Bool :=
  let g := f.sig
  match K.owe ⟨g.rn, g.rn, g.outl⟩ 0 (fresh g.ps) none g.errs g.effs [] (g.ps.map K.heed) f.body with
  | some none => true
  | some (some o) => o.all Option.isNone
  | none => false
/-- Does no function forget anything? -/
def Kept.check (K : Kept) : Bool := K.fine && K.P.fns.all K.fn
end Ki.Own
