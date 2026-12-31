import Ki.Core
import Std.Data.HashMap
/-!
Does a condition follow from others? The search may be anything: what it finds is a list of multipliers, and `sums` checks that
the inequalities, multiplied and added, say that a positive number is at most 0.
-/
namespace Ki

/-- An unknown: the number or the length at a place of the environment, or a number in memory. -/
inductive Unk where
  | val (i : Nat)
  | len (i : Nat)
  | mem (t : IntTy) (k : Nat) (a : Atom) (i : Term)
  deriving Repr, DecidableEq, Inhabited, Hashable

def Unk.eval (env : Sta) : Unk → Int
  | .val i => (look env.1 i).toNum
  | .len i => (look env.1 i).toLen
  | .mem t k a i => (Term.mem t k a i).eval env

/-- For the order they are written in. -/
def Unk.key : Unk → Nat
  | .val i => 2 * i
  | .len i => 2 * i + 1
  | .mem _ k a i => 2 ^ 32 + (hash (k, a, i)).toNat

/-- `c + k1 x1 + k2 x2 + ...` -/
structure Lin where
  c : Int
  ts : List (Unk × Int)
  deriving Repr, Inhabited, DecidableEq

def evalTs (env : Sta) : List (Unk × Int) → Int
  | [] => 0
  | (u, k) :: r => k * Unk.eval env u + evalTs env r

def Lin.eval (env : Sta) (p : Lin) : Int := p.c + evalTs env p.ts

/-- The unknowns are kept in order, so that equal sums are written the same. -/
def addT (u : Unk) (k : Int) : List (Unk × Int) → List (Unk × Int)
  | [] => if k = 0 then [] else [(u, k)]
  | (v, m) :: r =>
    if u = v then (if k + m = 0 then r else (v, k + m) :: r)
    else if u.key < v.key && k != 0 then (u, k) :: (v, m) :: r
    else (v, m) :: addT u k r

theorem addT_eval (env : Sta) (u : Unk) (k : Int) (l : List (Unk × Int)) :
    evalTs env (addT u k l) = k * Unk.eval env u + evalTs env l := by
  induction l with
  | nil => simp only [addT]; split <;> simp_all [evalTs]
  | cons p r ih =>
    obtain ⟨v, m⟩ := p
    simp only [addT]
    split
    · rename_i h; subst h
      split
      · rename_i h0
        have : k * Unk.eval env u + m * Unk.eval env u = 0 := by rw [← Int.add_mul, h0, Int.zero_mul]
        simp only [evalTs]; omega
      · simp only [evalTs, Int.add_mul]; omega
    · split
      · simp only [evalTs]
      · simp only [evalTs, ih]; omega

/-- `acc + k l` -/
def addTs (k : Int) (l acc : List (Unk × Int)) : List (Unk × Int) := l.foldr (fun p a => addT p.1 (k * p.2) a) acc

theorem addTs_eval (env : Sta) (k : Int) (l acc : List (Unk × Int)) :
    evalTs env (addTs k l acc) = k * evalTs env l + evalTs env acc := by
  induction l with
  | nil => simp [addTs, evalTs]
  | cons p r ih =>
    have : addTs k (p :: r) acc = addT p.1 (k * p.2) (addTs k r acc) := rfl
    rw [this, addT_eval, ih]; simp only [evalTs, Int.mul_add, Int.mul_assoc]; omega

def Lin.addMul (p : Lin) (k : Int) (q : Lin) : Lin := ⟨p.c + k * q.c, addTs k q.ts p.ts⟩

theorem Lin.addMul_eval (env : Sta) (p q : Lin) (k : Int) : (p.addMul k q).eval env = p.eval env + k * q.eval env := by
  simp only [Lin.eval, Lin.addMul, addTs_eval, Int.mul_add]; omega

def Term.lin : Term → Lin
  | .lit n => ⟨n, []⟩
  | .val i => ⟨0, [(.val i, 1)]⟩
  | .len i => ⟨0, [(.len i, 1)]⟩
  | .mem t k a i => ⟨0, [(.mem t k a i, 1)]⟩
  | .add a b => a.lin.addMul 1 b.lin
  | .sub a b => a.lin.addMul (-1) b.lin
  | .mul k a => (⟨0, []⟩ : Lin).addMul k a.lin

theorem Term.lin_eval (env : Sta) (t : Term) : t.lin.eval env = t.eval env := by
  induction t with
  | lit n => simp [Term.lin, Lin.eval, evalTs, Term.eval]
  | val i => simp [Term.lin, Lin.eval, evalTs, Term.eval, Unk.eval]
  | len i => simp [Term.lin, Lin.eval, evalTs, Term.eval, Unk.eval]
  | mem t k a i => simp [Term.lin, Lin.eval, evalTs, Unk.eval]
  | add a b iha ihb => simp only [Term.lin, Lin.addMul_eval, iha, ihb, Term.eval]; omega
  | sub a b iha ihb => simp only [Term.lin, Lin.addMul_eval, iha, ihb, Term.eval]; omega
  | mul k a ih => simp only [Term.lin, Lin.addMul_eval, ih, Term.eval]; simp [Lin.eval, evalTs]

/-- Each p of the list says `p <= 0`. -/
def Holds (env : Sta) (l : List Lin) : Prop := ∀ p ∈ l, p.eval env ≤ 0

def combine : List Lin → List Nat → Lin
  | p :: ps, k :: ks => (combine ps ks).addMul k p
  | _, _ => ⟨0, []⟩

def sums (l : List Lin) (ks : List Nat) : Bool :=
  let s := combine l ks
  s.ts.isEmpty && decide (0 < s.c)

theorem combine_le (env : Sta) (l : List Lin) (ks : List Nat) (h : Holds env l) : (combine l ks).eval env ≤ 0 := by
  induction l generalizing ks with
  | nil => simp [combine, Lin.eval, evalTs]
  | cons p ps ih =>
    cases ks with
    | nil => simp [combine, Lin.eval, evalTs]
    | cons k ks =>
      have h1 := ih ks (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have h2 := h p List.mem_cons_self
      have h3 : (k : Int) * p.eval env ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) h2
      simp only [combine, Lin.addMul_eval]; omega

theorem sums_sound (env : Sta) (l : List Lin) (ks : List Nat) (h : sums l ks = true) : ¬ Holds env l := by
  intro hl
  have h1 := combine_le env l ks hl
  simp only [sums, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  simp only [Lin.eval, h.1, evalTs] at h1
  omega

/-! ### The search (nothing rests on it) -/

/-- An inequality and the multipliers it was made with. -/
structure Row where
  p : Lin
  ks : List Nat
  deriving Inhabited

def coef (u : Unk) (p : Lin) : Int := ((p.ts.find? (·.1 = u)).map (·.2)).getD 0

def addKs : List Nat → Nat → List Nat → Nat → List Nat
  | a :: as, k, b :: bs, m => (a * k + b * m) :: addKs as k bs m
  | [], _, bs, m => bs.map (· * m)
  | as, k, [], _ => as.map (· * k)

/-- Of rows with the same sum only the one that says most; none that says nothing. -/
def distinct (rows : List Row) : List Row :=
  let m : Std.HashMap (List (Unk × Int)) Row := rows.foldl (fun m r =>
    if r.p.ts.isEmpty && decide (r.p.c ≤ 0) then m else
    match m.get? r.p.ts with
    | some q => if q.p.c < r.p.c then m.insert r.p.ts r else m
    | none => m.insert r.p.ts r) {}
  m.toList.map (·.2)

partial def eliminate (rows : List Row) (steps : Nat) : Option (List Nat) :=
  match rows.find? (fun r => r.p.ts.isEmpty && decide (0 < r.p.c)) with
  | some r => some r.ks
  | none =>
    if steps = 0 then none else
    let us := (rows.flatMap (fun r => r.p.ts.map (·.1))).eraseDups
    let cost (u : Unk) : Nat := (rows.filter (fun r => coef u r.p > 0)).length * (rows.filter (fun r => coef u r.p < 0)).length
    match us with
    | [] => none
    | u0 :: _ =>
      let u := us.foldl (fun b u => if cost u < cost b then u else b) u0
      let ps := rows.filter (fun r => coef u r.p > 0)
      let ns := rows.filter (fun r => coef u r.p < 0)
      let zs := rows.filter (fun r => coef u r.p = 0)
      if ps.length * ns.length > 400 || rows.length > 600 then none else
      let new := ps.flatMap fun a => ns.map fun b =>
        let x := coef u a.p; let y := - coef u b.p; let g := Int.gcd x y
        let k := y / g; let m := x / g
        ({ p := ((⟨0, []⟩ : Lin).addMul k a.p).addMul m b.p, ks := addKs a.ks k.toNat b.ks m.toNat } : Row)
      eliminate (distinct (zs ++ new)) (steps - 1)

def unit (n i : Nat) : List Nat := (List.range n).map fun j => if j = i then 1 else 0

def search (l : List Lin) : List Nat :=
  (eliminate (distinct (l.zipIdx.map fun (p, i) => ⟨p, unit l.length i⟩)) 200).getD []

/-! ### Ranges -/

theorem IntTy.halves (t : IntTy) : (2 : Int) ^ t.bits = 2 * 2 ^ t.top ∧ 1 ≤ (2 : Int) ^ t.top := by
  have : (0 : Int) < 2 ^ t.top := Int.pow_pos (by omega)
  rw [IntTy.bits, Int.pow_succ]; omega

theorem wrap_has (t : IntTy) (n : Int) : t.lo ≤ t.wrap n ∧ t.wrap n ≤ t.hi := by
  have hh := t.halves
  have h1 := Int.emod_nonneg n (show (2 : Int) ^ t.bits ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos n (show (0 : Int) < 2 ^ t.bits by omega)
  unfold IntTy.wrap IntTy.lo IntTy.hi
  cases t.signed <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq]
  · omega
  · split <;> omega

/-- A length is from 0 to 2^48, a number in memory is of its type. -/
def Unk.range : Unk → Option (Int × Int)
  | .val _ => none
  | .len _ => some (0, 2 ^ 48)
  | .mem t _ _ _ => some (t.lo, t.hi)

def ranges (l : List Lin) : List Lin :=
  (l.flatMap (fun p => p.ts.map (·.1))).eraseDups.flatMap fun u => match u.range with
    | some (lo, hi) => [⟨lo, [(u, -1)]⟩, ⟨-hi, [(u, 1)]⟩]
    | none => []

theorem unk_range (env : Sta) (u : Unk) (lo hi : Int) (h : u.range = some (lo, hi)) : lo ≤ u.eval env ∧ u.eval env ≤ hi := by
  cases u with
  | val i => cases h
  | len i =>
    injection h with h; injection h with h1 h2; subst h1; subst h2
    simp only [Unk.eval]
    cases look env.1 i <;> simp [Val.toLen] <;> (rename_i n; have := n.isLt; simp [maxLen] at this; omega)
  | mem t k a i =>
    injection h with h; injection h with h1 h2; subst h1; subst h2
    exact wrap_has t _

theorem ranges_hold (env : Sta) (l : List Lin) : Holds env (ranges l) := by
  intro p hp
  simp only [ranges, List.mem_flatMap] at hp
  obtain ⟨u, _, hu⟩ := hp
  split at hu
  · rename_i lo hi h
    have := unk_range env u lo hi h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp only [Lin.eval, evalTs] <;> omega
  · cases hu

def refute (l : List Lin) : Bool :=
  let l := l ++ ranges l
  sums l (search l)

theorem refute_sound (env : Sta) (l : List Lin) (h : refute l = true) : ¬ Holds env l := by
  intro hl
  apply sums_sound env _ _ h
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hl p hp
  · exact ranges_hold env l p hp

/-! ### Conditions as cases of inequalities -/

/-- (pos, c): c if pos, else its contrary. -/
abbrev Lit := Bool × Cond

def Lit.holds (env : Sta) (p : Lit) : Prop := p.2.eval env = p.1

/-- Can the inequalities ls, what is in todo and one of each pair of later not hold together? The number bounds the depth. -/
def solve : Nat → List Lin → List Lit → List (Lit × Lit) → Bool
  | 0, _, _, _ => false
  | f + 1, ls, (true, .tt) :: r, later => solve f ls r later
  | f + 1, ls, (false, .ff) :: r, later => solve f ls r later
  | _ + 1, _, (true, .ff) :: _, _ => true
  | _ + 1, _, (false, .tt) :: _, _ => true
  | f + 1, ls, (true, .le a b) :: r, later => solve f (a.lin.addMul (-1) b.lin :: ls) r later
  | f + 1, ls, (false, .le a b) :: r, later => solve f ((⟨1, []⟩ : Lin).addMul 1 (b.lin.addMul (-1) a.lin) :: ls) r later
  | f + 1, ls, (pos, .not a) :: r, later => solve f ls ((!pos, a) :: r) later
  | f + 1, ls, (true, .and a b) :: r, later => solve f ls ((true, a) :: (true, b) :: r) later
  | f + 1, ls, (false, .or a b) :: r, later => solve f ls ((false, a) :: (false, b) :: r) later
  | f + 1, ls, (true, .or a b) :: r, later => solve f ls r (((true, a), (true, b)) :: later)
  | f + 1, ls, (false, .and a b) :: r, later => solve f ls r (((false, a), (false, b)) :: later)
  | _ + 1, ls, [], [] => refute ls
  | f + 1, ls, [], (p, q) :: r => refute ls || (solve f ls [p] r && solve f ls [q] r)

theorem solve_sound (env : Sta) (f : Nat) (ls : List Lin) (todo : List Lit) (later : List (Lit × Lit))
    (h : solve f ls todo later = true) (h1 : Holds env ls) (h2 : ∀ p ∈ todo, Lit.holds env p)
    (h3 : ∀ d ∈ later, Lit.holds env d.1 ∨ Lit.holds env d.2) : False := by
  have cons : ∀ {p : Lin} {l : List Lin}, p.eval env ≤ 0 → Holds env l → Holds env (p :: l) := by
    intro p l hp hl q hq; rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact hl q hq
  induction f, ls, todo, later using solve.induct with
  | case1 => simp [solve] at h
  | case2 f ls r later ih => exact ih (by simpa [solve] using h) h1 (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) h3
  | case3 f ls r later ih => exact ih (by simpa [solve] using h) h1 (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) h3
  | case4 => have := h2 _ List.mem_cons_self; simp [Lit.holds, Cond.eval] at this
  | case5 => have := h2 _ List.mem_cons_self; simp [Lit.holds, Cond.eval] at this
  | case6 f ls a b r later ih =>
    have := h2 _ List.mem_cons_self
    simp only [Lit.holds, Cond.eval, decide_eq_true_eq] at this
    refine ih (by simpa [solve] using h) (cons ?_ h1) (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) h3
    simp only [Lin.addMul_eval, Term.lin_eval]; omega
  | case7 f ls a b r later ih =>
    have := h2 _ List.mem_cons_self
    simp only [Lit.holds, Cond.eval, decide_eq_false_iff_not] at this
    refine ih (by simpa [solve] using h) (cons ?_ h1) (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) h3
    simp only [Lin.addMul_eval, Term.lin_eval]; simp only [Lin.eval, evalTs]; omega
  | case8 f ls pos a r later ih =>
    have := h2 _ List.mem_cons_self
    refine ih (by simpa [solve] using h) h1 (fun p hp => ?_) h3
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [Lit.holds, Cond.eval] at this ⊢; rw [← this, Bool.not_not]
    · exact h2 p (List.mem_cons_of_mem _ hp)
  | case9 f ls a b r later ih =>
    have := h2 _ List.mem_cons_self
    simp only [Lit.holds, Cond.eval, Bool.and_eq_true] at this
    refine ih (by simpa [solve] using h) h1 (fun p hp => ?_) h3
    rcases List.mem_cons.1 hp with rfl | hp
    · exact this.1
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact this.2
      · exact h2 p (List.mem_cons_of_mem _ hp)
  | case10 f ls a b r later ih =>
    have := h2 _ List.mem_cons_self
    simp only [Lit.holds, Cond.eval, Bool.or_eq_false_iff] at this
    refine ih (by simpa [solve] using h) h1 (fun p hp => ?_) h3
    rcases List.mem_cons.1 hp with rfl | hp
    · exact this.1
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact this.2
      · exact h2 p (List.mem_cons_of_mem _ hp)
  | case11 f ls a b r later ih =>
    have := h2 _ List.mem_cons_self
    simp only [Lit.holds, Cond.eval, Bool.or_eq_true] at this
    refine ih (by simpa [solve] using h) h1 (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) (fun d hd => ?_)
    rcases List.mem_cons.1 hd with rfl | hd
    · exact this
    · exact h3 d hd
  | case12 f ls a b r later ih =>
    have := h2 _ List.mem_cons_self
    simp only [Lit.holds, Cond.eval, Bool.and_eq_false_iff] at this
    refine ih (by simpa [solve] using h) h1 (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) (fun d hd => ?_)
    rcases List.mem_cons.1 hd with rfl | hd
    · exact this
    · exact h3 d hd
  | case13 f ls => exact refute_sound env ls (by simpa [solve] using h) h1
  | case14 f ls p q r ihp ihq =>
    simp only [solve, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact refute_sound env ls h h1
    · rcases h3 _ List.mem_cons_self with hp | hq
      · exact ihp h.1 h1 (by simpa using hp) (fun d hd => h3 d (List.mem_cons_of_mem _ hd))
      · exact ihq h.2 h1 (by simpa using hq) (fun d hd => h3 d (List.mem_cons_of_mem _ hd))

/-! ### Which facts to look at (any choice is right) -/

/-- The unknowns a condition speaks of, as the bits of a number: the first 256 for the memory, by hash. -/
def Term.mask : Term → Nat
  | .lit _ => 0
  | .val i | .len i => 1 <<< (i + 256)
  | .mem _ k a i => 1 <<< ((hash (k, a, i)).toNat % 256)
  | .add a b | .sub a b => a.mask ||| b.mask
  | .mul _ a => a.mask

def Cond.mask : Cond → Nat
  | .tt | .ff => 0
  | .le a b => a.mask ||| b.mask
  | .and a b | .or a b => a.mask ||| b.mask
  | .not a => a.mask

/-- Is it inequalities only, with no cases? -/
def Cond.plain : Bool → Cond → Bool
  | _, .tt | _, .ff | _, .le _ _ => true
  | true, .and a b => a.plain true && b.plain true
  | false, .or a b => a.plain false && b.plain false
  | pos, .not a => a.plain (!pos)
  | _, _ => false

/-- From the places m on, the places that facts tie to them, n times. -/
def reach (ms : List Nat) (m : Nat) : Nat → Nat
  | 0 => m
  | n + 1 => let k := ms.foldl (fun k x => if x &&& m != 0 then k ||| x else k) m
    if k = m then m else reach ms k n

/-- Those of the facts that are marked. -/
def pick : List Cond → List Bool → List Cond
  | f :: fs, true :: bs => f :: pick fs bs
  | _ :: fs, false :: bs => pick fs bs
  | _, _ => []

theorem pick_mem (fs : List Cond) (bs : List Bool) : ∀ f ∈ pick fs bs, f ∈ fs := by
  induction fs generalizing bs with
  | nil => simp [pick]
  | cons g r ih =>
    match bs with
    | [] => simp [pick]
    | true :: bs =>
      intro f hf; rcases List.mem_cons.1 hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih bs f hf)
    | false :: bs => exact fun f hf => List.mem_cons_of_mem _ (ih bs f hf)

/-- Of those that are true the first n. -/
def first : Nat → List Bool → List Bool
  | n, true :: r => if n = 0 then false :: first 0 r else true :: first (n - 1) r
  | n, false :: r => false :: first n r
  | _, [] => []

/-- Ways to choose, the cheap ones first: the inequalities of the same places; those that are tied to them; with some that are
of cases. -/
def plans (facts : List Cond) (c : Cond) : List (List Bool) :=
  let all := facts.map fun f => (f.plain true, f.mask)
  let flat := all.filterMap fun (p, m) => if p then some m else none
  let goal := c.mask
  let inside := fun (k : Nat) => all.map fun (p, m) => p && m &&& k == m
  -- with the first n that are of cases and speak of the places k
  let cases := fun (n k d : Nat) =>
    let cs := first n (all.map fun (p, m) => !p && m &&& k != 0)
    let far := reach flat (((all.zip cs).foldl (fun k ((_, m), b) => if b then k ||| m else k) k)) d
    (inside far).zipWith (· || ·) cs
  [inside goal, inside (reach flat goal 1), cases 3 goal 1, inside (reach flat goal 2), inside (reach flat goal 3),
   inside (reach flat goal 12), cases 5 (reach flat goal 1) 2] ++
  -- all cases of one place, however many (x is not 0, not 1, not 2, ...): each leaves a part of a line, so they do not multiply
  (let ones := all.filterMap fun (p, m) => if !p && m != 0 && m &&& goal == m && m &&& (m - 1) == 0 then some m else none
   ones.eraseDups.map
    fun k => all.map fun (p, m) => if p then m &&& goal == m else m == k)

/-- Does c follow from the facts? n: how many of the ways are tried. -/
def entails1 (n : Nat) (facts : List Cond) (c : Cond) : Bool :=
  facts.contains c || ((plans facts c).take n).eraseDups.any fun p => solve 4000 [] ((false, c) :: (pick facts p).map ((true, ·))) []

theorem entails1_sound (env : Sta) (n : Nat) (facts : List Cond) (c : Cond) (h : entails1 n facts c = true)
    (hf : ∀ f ∈ facts, f.eval env = true) : c.eval env = true := by
  simp only [entails1, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact hf c h
  obtain ⟨p, _, h⟩ := h
  cases hc : c.eval env with
  | true => rfl
  | false =>
    refine (solve_sound env _ _ _ _ h (by intro p hp; cases hp) ?_ (by intro d hd; cases hd)).elim
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hc
    · simp only [List.mem_map] at hq
      obtain ⟨f, hf', rfl⟩ := hq
      exact hf f (pick_mem _ _ f hf')

/-- The parts of a condition (or of its contrary) that must all hold. -/
def parts : Bool → Cond → List Cond
  | true, .and a b => parts true a ++ parts true b
  | false, .or a b => parts false a ++ parts false b
  | pos, .not a => parts (!pos) a
  | true, .tt => []
  | false, .ff => []
  | true, c => [c]
  | false, c => [.not c]

def conj (c : Cond) : List Cond := parts true c

theorem parts_eval (env : Sta) (c : Cond) (pos : Bool) : (∀ f ∈ parts pos c, f.eval env = true) ↔ c.eval env = pos := by
  have both : ∀ l m : List Cond, (∀ f ∈ l ++ m, f.eval env = true) ↔ (∀ f ∈ l, f.eval env = true) ∧ (∀ f ∈ m, f.eval env = true) := by
    intro l m; simp only [List.mem_append]
    exact ⟨fun h => ⟨fun f hf => h f (.inl hf), fun f hf => h f (.inr hf)⟩, fun h f hf => hf.elim (h.1 f) (h.2 f)⟩
  induction c generalizing pos with
  | tt => cases pos <;> simp [parts, Cond.eval]
  | ff => cases pos <;> simp [parts, Cond.eval]
  | le a b => cases pos <;> simp [parts, Cond.eval]
  | and a b iha ihb =>
    cases pos
    · simp only [parts, List.mem_singleton, forall_eq, Cond.eval]; cases a.eval env <;> cases b.eval env <;> simp
    · simp only [parts, both, iha, ihb, Cond.eval, Bool.and_eq_true]
  | or a b iha ihb =>
    cases pos
    · simp only [parts, both, iha, ihb, Cond.eval, Bool.or_eq_false_iff]
    · simp only [parts, List.mem_singleton, forall_eq]
  | not a ih => cases pos <;> simp [parts, ih, Cond.eval]

theorem conj_eval (env : Sta) (c : Cond) : (∀ f ∈ conj c, f.eval env = true) ↔ c.eval env = true := parts_eval env c true

def entails (facts : List Cond) (c : Cond) : Bool :=
  let fs := facts.flatMap conj
  (conj c).all (entails1 1000 fs)

theorem entails_sound (env : Sta) (facts : List Cond) (c : Cond) (h : entails facts c = true)
    (hf : ∀ f ∈ facts, f.eval env = true) : c.eval env = true := by
  simp only [entails, List.all_eq_true] at h
  refine (conj_eval env c).1 fun g hg => entails1_sound env _ _ g (h g hg) fun f hf' => ?_
  obtain ⟨d, hd, hfd⟩ := List.mem_flatMap.1 hf'
  exact (conj_eval env d).2 (hf d hd) f hfd

end Ki
