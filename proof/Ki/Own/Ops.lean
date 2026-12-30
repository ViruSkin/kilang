import Ki.Own.Inv
/-!
# Each step on the memory keeps the invariant

The operands of a step lie in slots of their own (`sl l`), beside all other variables (`R`); the step leaves its result in such slots.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {ι : Type} {R : ι → Option Sl} {S : ι → Option Sl} {m m' : Mem} {G G' : Gh} {d : Nat} {xs : List (T × V)}
variable [Fz]

/-- Values, each in a slot. -/
def sl (l : List (T × V)) (i : Nat) : Option Sl := (l[i]?).map fun x => ⟨x.2, x.1, none⟩
abbrev Fr (l : List (T × V)) (R : ι → Option Sl) : Nat ⊕ ι → Option Sl := Sum.elim (sl l) R

theorem Occ.same (a : Occ P S m G l p t k) (b : Occ P S m G l p' t' k') : p = p' ∧ t = t' ∧ k = k' := by
  cases a with
  | var a1 a2 a3 _ a5 =>
    cases b with
    | var b1 b2 b3 _ b5 => rw [a1] at b1; cases b1; rw [a2] at b2; rw [a3] at b3; simp_all
  | cell _ a2 a3 _ =>
    cases b with
    | cell _ b2 b3 _ => rw [a2] at b2; rw [a3] at b3; simp_all

theorem Occ.pt (o : Occ P S m G l p t k) : t.pt.isSome := by
  cases o with
  | var _ _ _ e _ => exact e
  | cell _ _ _ e => exact e

theorem sl_some (h : sl xs i = some s) : ∃ x, xs[i]? = some x ∧ s = ⟨x.2, x.1, none⟩ := by
  simp only [sl, Option.map_eq_some_iff] at h; obtain ⟨x, a, rfl⟩ := h; exact ⟨x, a, rfl⟩

theorem atom {t : T} (h : t.pt.isSome) (a : t.way D π = some u) : π = [] ∧ u = t := by
  cases π with
  | nil => simp [T.way] at a; exact ⟨rfl, a.symm⟩
  | cons s π => cases t <;> simp [T.pt] at h <;> simp [T.way] at a

theorem atom_at {q w : V} (h : q.at [] = some w) : w = q := by simp [V.at] at h; exact h.symm

/-- Where the arrows of the values L come from. -/
structure Src (P : Prog) (S : ι → Option Sl) (m : Mem) (G : Gh) (Z : Loc ι → Prop) (L : List (T × V)) (f : Nat → List Step → Loc ι) : Prop where
  occ : ∀ (i : Nat) (x : T × V) π u q, L[i]? = some x → x.1.way P.D π = some u → x.2.at π = some q → u.pt.isSome → Occ P S m G (f i π) q u none ∧ (Z (f i π) ∨ u.uq = false)
  inj : ∀ (i : Nat) (x : T × V) π u q (i' : Nat) (x' : T × V) π' u' q', L[i]? = some x → x.1.way P.D π = some u → x.2.at π = some q → u.pt.isSome →
    L[i']? = some x' → x'.1.way P.D π' = some u' → x'.2.at π' = some q' → u'.pt.isSome → u.uq = true → (i ≠ i' ∨ π ≠ π') → f i π ≠ f i' π'

/-- The operands. -/
def Mine : Loc (Nat ⊕ ι) → Prop | .var (.inl _) _ => True | _ => False

/-- The places in slots come from f, the others stay. -/
def via (f : Nat → List Step → Loc (Nat ⊕ ι)) : Loc (Nat ⊕ ι) → Loc (Nat ⊕ ι) | .var (.inl i) π => f i π | l => l
theorem via_ne {f : Nat → List Step → Loc (Nat ⊕ ι)} {l : Loc (Nat ⊕ ι)} (h : ∀ (i : Nat) π, l ≠ .var (.inl i) π) : via f l = l := by
  cases l with
  | var i π => cases i with
    | inl i => exact absurd rfl (h i π)
    | inr i => rfl
  | cell => rfl
theorem mine_ne {l : Loc (Nat ⊕ ι)} (h : ∀ (i : Nat) π, l ≠ .var (.inl i) π) : ¬ Mine l := by
  cases l with
  | var i π => cases i with
    | inl i => exact absurd rfl (h i π)
    | inr i => exact id
  | cell => exact id

/-- Values made of the operands. -/
theorem Inv.build {f : Nat → List Step → Loc (Nat ⊕ ι)} {L : List (T × V)} (I : Inv P d (Fr xs R) m G) (h : Src P (Fr xs R) m G Mine L f)
    (ty : ∀ (i : Nat) (x : T × V), L[i]? = some x → Has P G x.2 x.1 ∧ x.1.upto d = true) : Inv P d (Fr L R) m G := by
  have key : ∀ l p t k, Occ P (Fr L R) m G l p t k → (∃ (i : Nat) (x : T × V) (π : List Step), l = .var (.inl i) π ∧ k = none ∧ L[i]? = some x ∧ x.1.way P.D π = some t ∧ x.2.at π = some p ∧ t.pt.isSome) ∨
      ((∀ (i : Nat) π, l ≠ .var (.inl i) π) ∧ Occ P (Fr xs R) m G l p t k) := by
    intro l p t k o
    cases o with
    | @var i π t p k s a b c e z =>
      cases i with
      | inl i =>
        obtain ⟨x, hx, rfl⟩ := sl_some a
        exact .inl ⟨i, x, _, rfl, by simp [z], hx, b, c, e⟩
      | inr i => exact .inr ⟨by simp, .var (s := s) a b c e z⟩
    | cell a b c e => exact .inr ⟨by simp, .cell a b c e⟩
  refine I.move (via f) ?_ I.cel (Nat.le_refl _) ?_ ?_ (fun _ _ _ a b => ⟨a, b⟩) ?_ ?_ ?_
  · intro i s h
    cases i with
    | inl i => obtain ⟨x, hx, rfl⟩ := sl_some h; exact ty i x hx
    | inr i => exact I.ty (.inr i) s h
  · intro l p t k o
    refine ⟨p, t, ?_, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
    rcases key _ _ _ _ o with ⟨i, x, π, rfl, rfl, a, b, c, e⟩ | ⟨n, o⟩
    · exact (h.occ i x π t p a b c e).1
    · rw [via_ne n]; exact o
  · intro l p t k l' p' t' k' o o' n u _
    rcases key _ _ _ _ o with ⟨i, x, π, rfl, rfl, a, b, c, e⟩ | ⟨n1, o1⟩ <;> rcases key _ _ _ _ o' with ⟨i', x', π', rfl, rfl, a', b', c', e'⟩ | ⟨n2, o2⟩
    · refine h.inj i x π t p i' x' π' t' p' a b c e a' b' c' e' u ?_
      by_cases e1 : i = i'
      · exact .inr fun e2 => n (by rw [e1, e2])
      · exact .inl e1
    · rw [via_ne n2]
      intro E
      have hz := (h.occ i x π t p a b c e).2
      simp only [u, Bool.true_eq_false, or_false] at hz
      exact mine_ne n2 (E ▸ hz)
    · rw [via_ne n1]
      intro E
      have ho := h.occ i' x' π' t' p' a' b' c' e'
      have E2 : l = f i' π' := E
      have hz := ho.2
      have ho1 := ho.1
      rw [← E2] at ho1
      rw [← (o1.same ho1).2.1, u] at hz
      simp only [Bool.true_eq_false, or_false, ← E2] at hz
      exact mine_ne n1 hz
    · rw [via_ne n1, via_ne n2]; exact n
  · intro l p t k o
    rcases key _ _ _ _ o with ⟨i, x, π, rfl, rfl, a, b, c, e⟩ | ⟨_, o⟩
    · exact I.here _ _ _ _ (h.occ i x π t p a b c e).1
    · exact I.here _ _ _ _ o
  · exact fun _ _ _ h => ⟨h, rfl, rfl, rfl⟩
  · intro l p t k c1 π1 o u E z
    rcases key _ _ _ _ o with ⟨i, x, π, rfl, rfl, a, b, c, e⟩ | ⟨n, o⟩
    · have hz := (h.occ i x π t p a b c e).2
      have E : f i π = .cell c1 π1 := E
      simp [u, E, Mine] at hz
    · rw [via_ne n] at E; exact E

/-- Types of which no value holds an arrow. -/
def T.flat : T → Bool | .num .. | .bool | .unit | .float _ | .fn _ => true | _ => false
theorem flat_way {t : T} (h : t.flat = true) (a : t.way D π = some u) : u.pt.isSome = false := by
  cases π with
  | nil => simp [T.way] at a; subst a; cases t <;> simp_all [T.flat, T.pt]
  | cons s π => cases t <;> simp [T.flat] at h <;> simp [T.way] at a

/-- No arrows in v. -/
def Bare (P : Prog) (t : T) (v : V) : Prop := ∀ π u q, t.way P.D π = some u → v.at π = some q → u.pt.isSome → False
theorem bare_src {Z : Loc ι → Prop} (h : Bare P t v) : Src P S m G Z [(t, v)] (fun _ π => .cell 0 π) where
  occ := by intro i x π u q a b c e; cases i <;> simp at a; subst a; exact (h _ _ _ b c e).elim
  inj := by intro i x π u q _ _ _ _ _ a b c e; cases i <;> simp at a; subst a; exact (h _ _ _ b c e).elim
theorem flat_bare {t : T} (h : t.flat = true) : Bare P t v := fun π u q a _ c => by simp [flat_way h a] at c

theorem Inv.plain (I : Inv P d (Fr xs R) m G) (h : Bare P t v) (ty : Has P G v t) (u : t.upto d = true) : Inv P d (Fr [(t, v)] R) m G :=
  I.build (bare_src h) (by intro i x a; cases i <;> simp at a; subst a; exact ⟨ty, u⟩)
theorem Inv.drop (I : Inv P d (Fr xs R) m G) : Inv P d (Fr [] R) m G :=
  I.build (f := fun _ π => .cell 0 π) ⟨by simp, by simp⟩ (by simp)

/-! ### New cells -/

/-- One more cell. -/
def Gh.new (G : Gh) (c r : Nat) (t : T) : Gh where
  M x := if x = c then t else G.M x
  lv x := x = c ∨ G.lv x
  H x := if x = c then r else G.H x
  hm x π := if x = c then none else G.hm x π

theorem Inv.lt (I : Inv P d S m G) (h : G.lv c) : c < m.length := by
  obtain ⟨v, a, _⟩ := I.cel c h; exact (List.getElem?_eq_some_iff.1 a).1
theorem Inv.ext_new (I : Inv P d S m G) : Ext G (G.new m.length r t) := by
  intro c h; have := I.lt h; have : c ≠ m.length := by omega
  simp [Gh.new, h, this]
theorem look_old (h : c < m.length) : look (m ++ [k]) c p = look m c p := by simp [look, List.getElem?_append_left h]
theorem look_new : look (m ++ [⟨some v, r, t⟩]) m.length p = v.at p := by simp [look]
theorem Cov.to (h : Cov p c π) : p.to c := by
  cases p <;> simp only [Cov] at h
  · exact h.1
  · obtain ⟨a, i, b, c, _⟩ := h; exact ⟨a, by omega⟩
theorem V.to.cov {p : V} (h : p.to c) : ∃ π, Cov p c π := by
  cases p <;> simp only [V.to] at h
  · exact ⟨_, h, List.prefix_rfl⟩
  · exact ⟨_, h.1, _, Nat.le_refl _, by omega, List.prefix_rfl⟩
theorem Here.old (h : Here m p) (hl : ∀ c, p.to c → c < m.length) : Here (m ++ [k]) p := by
  cases p <;> simp only [Here] at h ⊢
  · rw [look_old (hl _ rfl)]; exact h
  · intro n; rw [look_old (hl _ ⟨rfl, n⟩)]; exact h n

/-- A value made of the operands is put into a new cell; no arrow leads there yet. -/
theorem Inv.cell {f : Nat → List Step → Loc (Nat ⊕ ι)} {w : V} (I : Inv P d (Fr xs R) m G) (h : Src P (Fr xs R) m G Mine [(t, w)] f)
    (ty : Has P G w t) (u : t.upto d = true) (cl : t.cell = true) (hr : r ≤ d) :
    Inv P d (Fr [] R) (m ++ [⟨some w, r, t⟩]) (G.new m.length r t) ∧
    ∀ l p t' k, Occ P (Fr [] R) (m ++ [⟨some w, r, t⟩]) (G.new m.length r t) l p t' k → ¬ p.to m.length := by
  have key : ∀ l p t' k, Occ P (Fr [] R) (m ++ [⟨some w, r, t⟩]) (G.new m.length r t) l p t' k →
      (∃ π, l = .cell m.length π ∧ k = none ∧ t.way P.D π = some t' ∧ w.at π = some p ∧ t'.pt.isSome) ∨
      ((∀ π, l ≠ .cell m.length π) ∧ (∀ (i : Nat) π, l ≠ .var (.inl i) π) ∧ Occ P (Fr xs R) m G l p t' k) := by
    intro l p t k o
    cases o with
    | @var i π t p k s a b c e z =>
      cases i with
      | inl i => simp [sl] at a
      | inr i => exact .inr ⟨by simp, by simp, .var (s := s) a b c e z⟩
    | @cell c _ _ _ a b c' e =>
      by_cases hc : c = m.length
      · subst hc; rw [look_new] at c'; simp only [Gh.new, ite_true] at b ⊢; exact .inl ⟨_, rfl, by simp, b, c', e⟩
      · simp only [Gh.new, hc, false_or, ite_false] at a b ⊢
        rw [look_old (I.lt a)] at c'
        exact .inr ⟨by simp [hc], by simp, .cell a b c' e⟩
  let F : Loc (Nat ⊕ ι) → Loc (Nat ⊕ ι) := fun | .cell c π => if c = m.length then f 0 π else .cell c π | l => l
  have hF : ∀ l, (∀ π, l ≠ .cell m.length π) → F l = l := by
    intro l h; cases l with
    | var => rfl
    | cell c π =>
      simp only [F]; split
      · next e => subst e; exact absurd rfl (h π)
      · rfl
  have old : ∀ l p t' k, Occ P (Fr [] R) (m ++ [⟨some w, r, t⟩]) (G.new m.length r t) l p t' k → Occ P (Fr xs R) m G (F l) p t' k := by
    intro l p t' k o
    rcases key _ _ _ _ o with ⟨π, rfl, rfl, a, b, c⟩ | ⟨n, _, o⟩
    · simp only [F, ite_true]; exact (h.occ 0 _ π t' p rfl a b c).1
    · rw [hF l n]; exact o
  have to : ∀ l p t' k, Occ P (Fr [] R) (m ++ [⟨some w, r, t⟩]) (G.new m.length r t) l p t' k → ∀ c, p.to c → c < m.length := by
    intro l p t' k o c hc
    have o := old _ _ _ _ o
    exact I.lt ((o.has I).tgt o.pt (o.upto I) hc).1
  refine ⟨I.move F ?_ ?_ (Nat.le_refl _) (fun l p t k o => ⟨p, t, old _ _ _ _ o, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩) ?_ ?_
      (fun l p t k o => (I.here _ _ _ _ (old _ _ _ _ o)).old (to _ _ _ _ o)) ?_ ?_, fun l p t' k o hc => Nat.lt_irrefl _ (to _ _ _ _ o _ hc)⟩
  · intro i s h
    cases i with
    | inl i => simp [sl] at h
    | inr i => obtain ⟨a, b⟩ := I.ty (.inr i) s h; exact ⟨a.ext I.ext_new, b⟩
  · intro c hc
    by_cases e : c = m.length
    · subst e; simp only [Gh.new, ite_true]; exact ⟨w, by simp, ty.ext I.ext_new, u, cl, hr⟩
    · simp only [Gh.new, e, false_or] at hc
      obtain ⟨v, a, b, x⟩ := I.cel c hc
      simp only [Gh.new, e, ite_false]
      exact ⟨v, by rw [List.getElem?_append_left (I.lt hc)]; exact a, b.ext I.ext_new, x⟩
  · intro l p t1 k l' p' t2 k' o o' n u _
    rcases key _ _ _ _ o with ⟨π, rfl, rfl, a, b, c⟩ | ⟨n1, n1', o1⟩ <;> rcases key _ _ _ _ o' with ⟨π', rfl, rfl, a', b', c'⟩ | ⟨n2, n2', o2⟩
    · simp only [F, ite_true]
      exact h.inj 0 _ π t1 p 0 _ π' t2 p' rfl a b c rfl a' b' c' u (.inr fun e => n (by rw [e]))
    · rw [hF l' n2]; simp only [F, ite_true]
      intro E
      have hz := (h.occ 0 _ π t1 p rfl a b c).2
      simp only [u, Bool.true_eq_false, or_false, E] at hz
      exact mine_ne n2' hz
    · rw [hF l n1]; simp only [F, ite_true]
      intro E
      have ho := h.occ 0 _ π' t2 p' rfl a' b' c'
      have hz := ho.2
      have ho1 := ho.1
      rw [← E] at ho1
      rw [← (o1.same ho1).2.1, u] at hz
      simp only [Bool.true_eq_false, or_false, ← E] at hz
      exact mine_ne n1' hz
    · rw [hF l n1, hF l' n2]; exact n
  · intro c π x h1 h2
    by_cases e : c = m.length
    · simp [Gh.new, e] at h1
    · simp only [Gh.new, e, ite_false, false_or] at h1 h2; exact ⟨h1, h2⟩
  · intro c π _ hl
    have := I.lt hl
    have e : c ≠ m.length := by omega
    exact ⟨.inr hl, by simp [Gh.new, e], by simp [Gh.new, e], look_old this⟩
  · intro l p t1 k c1 π1 o u1 E z
    rcases key _ _ _ _ o with ⟨π, rfl, rfl, a, b, c⟩ | ⟨n, _, o⟩
    · have hz := (h.occ 0 _ π t1 p rfl a b c).2
      simp only [F, ite_true] at E
      simp [u1, E, Mine] at hz
    · rw [hF l n] at E; exact E

/-- A place among l, seen with one more in front. -/
def up : Loc (Nat ⊕ ι) → Loc (Nat ⊕ ι) | .var (.inl i) π => .var (.inl (i + 1)) π | l => l
theorem up_inj {a b : Loc (Nat ⊕ ι)} (h : up a = up b) : a = b := by
  cases a with
  | var i π => cases i <;> cases b with
    | var j π' => cases j <;> simp_all [up]
    | cell => simp [up] at h
  | cell => cases b with
    | var j π' => cases j <;> simp_all [up]
    | cell => simpa [up] using h
theorem occ_cons {x : T × V} (o : Occ P (Fr (x :: xs) R) m G L p t k) :
    (∃ π, L = .var (.inl 0) π ∧ k = none ∧ x.1.way P.D π = some t ∧ x.2.at π = some p ∧ t.pt.isSome) ∨ (∃ L', L = up L' ∧ Occ P (Fr xs R) m G L' p t k) := by
  cases o with
  | @var i π t p k s a b c e z =>
    cases i with
    | inl i =>
      cases i with
      | zero => simp [sl] at a; subst a; exact .inl ⟨π, rfl, by simp [z], b, c, e⟩
      | succ i => exact .inr ⟨.var (.inl i) π, rfl, .var (s := s) (by simpa [sl] using a) b c e z⟩
    | inr i => exact .inr ⟨.var (.inr i) π, rfl, .var (s := s) a b c e z⟩
  | cell a b c e => exact .inr ⟨.cell _ _, rfl, .cell a b c e⟩
theorem Occ.first {x : T × V} (a : x.1.way P.D π = some t) (b : x.2.at π = some p) (e : t.pt.isSome) :
    Occ P (Fr (x :: xs) R) m G (.var (.inl 0) π) p t none := .var (s := ⟨x.2, x.1, none⟩) rfl a b e (by simp)

/-- One more arrow, to where no other leads. -/
theorem Inv.add {q : V} (I : Inv P d (Fr xs R) m G) (e : t.pt.isSome) (h : Has P G q t) (u : t.upto d = true)
    (no : ∀ l' p t' k, Occ P (Fr xs R) m G l' p t' k → ¬ Meet p q) (nh : ∀ c π x, Cov q c π → G.hm c π ≠ some x) (nz : ∀ c π, Cov q c π → ¬ Fz.Z c π) (hr : Here m q) :
    Inv P d (Fr ((t, q) :: xs) R) m G where
  ty i s a := by
    cases i with
    | inl i => cases i with
      | zero => simp [sl] at a; subst a; exact ⟨h, u⟩
      | succ i => exact I.ty (.inl i) s (by simpa [sl] using a)
    | inr i => exact I.ty (.inr i) s a
  cel := I.cel
  al l1 p t1 k l2 p' t2 k' o o' n w M := by
    rcases occ_cons o with ⟨π, rfl, rfl, a, b, _⟩ | ⟨L, rfl, oo⟩ <;> rcases occ_cons o' with ⟨π', rfl, rfl, a', b', _⟩ | ⟨L', rfl, oo'⟩
    · obtain ⟨rfl, _⟩ := atom e a; obtain ⟨rfl, _⟩ := atom e a'; exact absurd rfl n
    · obtain ⟨rfl, _⟩ := atom e a; cases atom_at b; exact absurd M.symm (no _ _ _ _ oo')
    · obtain ⟨rfl, _⟩ := atom e a'; cases atom_at b'; exact absurd M (no _ _ _ _ oo)
    · exact I.al _ _ _ _ _ _ _ _ oo oo' (fun h => n (by rw [h])) w M
  cov c π κ w l1 p t1 k h1 h2 o h4 := by
    rcases occ_cons o with ⟨π', rfl, rfl, a, b, _⟩ | ⟨L, rfl, oo⟩
    · obtain ⟨rfl, _⟩ := atom e a; cases atom_at b; exact absurd h1 (nh _ _ _ h4)
    · exact I.cov _ _ _ _ _ _ _ _ h1 h2 oo h4
  here l1 p t1 k o := by
    rcases occ_cons o with ⟨π', rfl, rfl, a, b, _⟩ | ⟨L, rfl, oo⟩
    · obtain ⟨rfl, _⟩ := atom e a; cases atom_at b; exact hr
    · exact I.here _ _ _ _ oo
  dz := I.dz
  fz := I.fz
  away l1 p t1 k c π o w a z := by
    rcases occ_cons o with ⟨π', rfl, rfl, a1, b, _⟩ | ⟨L, rfl, oo⟩
    · obtain ⟨rfl, _⟩ := atom e a1; cases atom_at b; exact absurd z (nz _ _ a)
    · rcases I.away _ _ _ _ _ _ oo w a z with ⟨c', π', rfl, z'⟩ | x
      · exact .inl ⟨c', π', rfl, z'⟩
      · exact .inr x
  lk l1 p t1 κ w o := by
    rcases occ_cons o with ⟨π', rfl, h, _⟩ | ⟨L, rfl, oo⟩
    · simp at h
    · exact I.lk _ _ _ _ _ oo

/-- A new cell with an arrow to it. -/
theorem Inv.new {f : Nat → List Step → Loc (Nat ⊕ ι)} {w : V} (I : Inv P d (Fr xs R) m G) (h : Src P (Fr xs R) m G Mine [(t, w)] f)
    (ty : Has P G w t) (u : t.upto d = true) (cl : t.cell = true) (hr : r ≤ d) (own : t' = .own t ∧ r = 0 ∨ t' = .ref b r t ∧ t.upto r = true) :
    ∃ G', Inv P d (Fr [(t', .ptr m.length [])] R) (m ++ [⟨some w, r, t⟩]) G' := by
  obtain ⟨J, no⟩ := I.cell h ty u cl hr
  refine ⟨_, J.add ?_ ?_ ?_ (fun _ _ _ _ o M => ?_) ?_ ?_ ?_⟩
  · rcases own with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · rcases own with ⟨rfl, rfl⟩ | ⟨rfl, a⟩
    · exact .own (by simp [Gh.new]) (by simp [Gh.new]) (by simp [Gh.new])
    · exact .ref (by simp [Gh.new]) (by simp [Gh.new, T.way]) (by simp [Gh.new]) (by simpa [Gh.new] using a)
  · rcases own with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [T.upto, u, hr]
  · obtain ⟨c, π, a, b⟩ := M; have := b.to; simp only [V.to] at this; subst this; exact no _ _ _ _ o a.to
  · intro c π x a; have := a.to; simp only [V.to] at this; subst this; simp [Gh.new]
  · intro c π a z; have := a.to; simp only [V.to] at this; subst this; exact Nat.lt_irrefl _ (I.lt (I.fz _ _ z).1)
  · simp [Here, look, V.at]

/-- An arrow becomes one to a part of what it leads to, for no shorter time (that it may be good for longer is said by its type). -/
theorem Inv.narrow {q q' : V} (I : Inv P d (Fr ((t, q) :: xs) R) m G) (e : t.pt.isSome) (e' : t'.pt.isSome) (h : Has P G q' t') (u : t'.upto d = true) (b : Sb q' q)
    (w : t'.uq = true → t.uq = true) (lf : t.life ≤ t'.life) (hr : Here m q') : Inv P d (Fr [(t', q')] R) m G := by
  have key : ∀ L p t1 k, Occ P (Fr [(t', q')] R) m G L p t1 k → (L = .var (.inl 0) [] ∧ k = none ∧ t1 = t' ∧ p = q') ∨
      ((∀ (i : Nat) π, L ≠ .var (.inl i) π) ∧ Occ P (Fr ((t, q) :: xs) R) m G L p t1 k) := by
    intro L p t1 k o
    cases o with
    | @var i π t p k s a b c e z =>
      cases i with
      | inl i =>
        obtain ⟨x, hx, rfl⟩ := sl_some a
        cases i <;> simp at hx
        subst hx; obtain ⟨rfl, rfl⟩ := atom e' b; cases atom_at c; exact .inl ⟨rfl, by simp [z], rfl, rfl⟩
      | inr i => exact .inr ⟨by simp, .var (s := s) a b c e z⟩
    | cell a b c e => exact .inr ⟨by simp, .cell a b c e⟩
  refine I.move id ?_ I.cel (Nat.le_refl _) ?_ (fun _ _ _ _ _ _ _ _ _ _ n _ _ => n) (fun _ _ _ a b => ⟨a, b⟩) ?_ ?_ ?_
  · intro i s a
    cases i with
    | inl i => obtain ⟨x, hx, rfl⟩ := sl_some a; cases i <;> simp at hx; subst hx; exact ⟨h, u⟩
    | inr i => exact I.ty (.inr i) s a
  · intro L p t1 k o
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, o⟩
    · exact ⟨q, t, .first (x := (t, q)) (by simp [T.way]) (by simp [V.at]) e, b, w, lf, by simp⟩
    · exact ⟨p, t1, o, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  · intro L p t1 k o
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, o⟩
    · exact hr
    · exact I.here _ _ _ _ o
  · exact fun _ _ _ h => ⟨h, rfl, rfl, rfl⟩
  · exact fun _ _ _ _ _ _ _ _ e _ => e

/-! ### Reading, writing, freeing -/

/-- Nothing in a cell is lent under an arrow that is not. -/
theorem Inv.unlent (I : Inv P d S m G) (o : Occ P S m G l p t none) (u : t.uq = true) (h : Cov p c π) : G.hm c π = none := by
  cases e : G.hm c π with
  | none => rfl
  | some x =>
    have hl := ((o.has I).tgt o.pt (o.upto I) h.to).1
    rcases I.cov c π x.1 x.2 _ _ _ _ e hl o h with ⟨_, _, _, a, _⟩ | ⟨a, _⟩
    · simp at a
    · simp [u] at a

/-- What meets a unique arrow that is not lent, is lent itself and covers it. -/
theorem Inv.sole (I : Inv P d S m G) (o : Occ P S m G l p t none) (u : t.uq = true) (o' : Occ P S m G l' p' t' k') (n : l ≠ l') (M : Meet p p') :
    t'.uq = true ∧ Lent k' p' t p := by
  rcases I.al _ _ _ _ _ _ _ _ o o' n u M with ⟨_, _, a, _⟩ | a
  · simp at a
  · exact a

theorem look_cel (I : Inv P d S m G) (h : G.lv c) : ∃ v, m[c]? = some ⟨some v, G.H c, G.M c⟩ ∧ Has P G v (G.M c) ∧ ∀ p, look m c p = v.at p := by
  obtain ⟨v, a, b, _⟩ := I.cel c h; exact ⟨v, a, b, fun p => by simp [look, a]⟩

/-- What a pointer in slot 0 leads to. -/
theorem Inv.leads (I : Inv P d (Fr ((.ref b r t, .ptr c p) :: xs) R) m G) :
    ∃ w v, G.lv c ∧ m[c]? = some ⟨some w, G.H c, G.M c⟩ ∧ Has P G w (G.M c) ∧ (∀ p, look m c p = w.at p) ∧ w.at p = some v ∧ (G.M c).way P.D p = some t ∧
      Has P G v t ∧ t.upto d = true := by
  have h := I.ty (.inl 0) ⟨_, _, _⟩ rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (I.here _ _ _ _ (.first (x := (.ref b r t, .ptr c p)) (π := []) rfl rfl rfl))
  rcases h.1.refd with ⟨c', p', e, a, b, _, b'⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
  obtain ⟨w, z, x, y⟩ := look_cel I a
  rw [y] at hv
  exact ⟨w, v, a, z, x, y, hv, b, at_has x b hv, by have := h.2; simp [T.upto] at this; exact this.2⟩

/-- A copy of what an arrow leads to. -/
theorem Inv.load (hD : P.D.Fine) (I : Inv P d (Fr ((.ref b r t, .ptr c p) :: xs) R) m G) (cp : t.copy P.D = true) :
    ∃ v, look m c p = some v ∧ Inv P d (Fr [(t, v)] R) m G := by
  obtain ⟨w, v, a, _, x, y, hv, b', hh, ut⟩ := I.leads
  refine ⟨v, by rw [y, hv], I.build (f := fun _ π => .cell c (p ++ π)) ⟨?_, ?_⟩ ?_⟩
  · intro i x' π u q e1 e2 e3 e4
    cases i <;> simp at e1; subst e1
    have nu : u.uq = false := T.copy_uq (way_copy hD e2 cp)
    have o : Occ P (Fr ((.ref b r t, .ptr c p) :: xs) R) m G (.cell c (p ++ π)) q u (G.hm c (p ++ π)) :=
      .cell a (by rw [way_append _ b']; exact e2) (by rw [y, at_append, hv]; exact e3) e4
    cases e : G.hm c (p ++ π) with
    | none => rw [e] at o; exact ⟨o, .inr nu⟩
    | some z => rw [e] at o; have := (I.lk _ _ _ z.1 z.2 o).2; simp [nu] at this
  · intro i x' π u q _ _ _ _ _ e1 e2 _ _ _ _ _ _ e3
    cases i <;> simp at e1; subst e1
    simp [T.copy_uq (way_copy hD e2 cp)] at e3
  · intro i x' e; cases i <;> simp at e; subst e; exact ⟨hh, ut⟩

omit [Fz] in
/-- What is put at p changes nothing beside it. -/
theorem put_apart : ∀ {p π : List Step} {v x w : V}, v.put p x = some w → ¬ p <+: π → ¬ π <+: p → w.at π = v.at π
  | [], _, _, _, _, _, a, _ => absurd List.nil_prefix a
  | _ :: _, [], _, _, _, _, _, b => absurd List.nil_prefix b
  | s :: p, s' :: π, v, x, w, h, a, b => by
    have step : ∀ (vs : List V) (i j : Nat) (v' w' : V), vs[i]? = some v' → v'.put p x = some w' → (i = j → s = s') → V.nth (vs.set i w') j π = V.nth vs j π := by
      intro vs i j v' w' h1 h2 e
      have hl := (List.getElem?_eq_some_iff.1 h1).1
      by_cases c : i = j
      · have e := e c; subst e; subst c
        simp only [nth_eq, List.getElem?_set_self hl, h1, Option.bind_some]
        exact put_apart h2 (fun h => a (by simpa using h)) (fun h => b (by simpa using h))
      · simp only [nth_eq, List.getElem?_set_ne c]
    cases v <;> cases s <;> simp only [V.put] at h <;> try simp at h
    all_goals
      split at h <;> simp at h
      first
        | obtain ⟨rfl, z, h2, rfl⟩ := h
        | obtain ⟨z, h2, rfl⟩ := h
      cases s' <;> simp only [V.at] <;> first | rfl | exact step _ _ _ _ _ (by assumption) h2 (by rintro rfl; rfl) | (split <;> first | rfl | (next e => exact step _ _ _ _ _ (by assumption) h2 (by rintro rfl; simp_all)))

theorem at_prefix {w x : V} {p' q : List Step} (h : w.at (p' ++ q) = some x) : (w.at p').isSome := by
  rw [at_append] at h
  cases e : w.at p' with
  | none => simp [e] at h
  | some => rfl

/-- Where arrows led to something, they do after x was put behind a unique arrow that is not lent. -/
theorem Inv.still {x w w' : V} (I : Inv P d S m G) (o : Occ P S m G l0 (.ptr c p) t0 none) (u : t0.uq = true) (hw : m[c]? = some ⟨some w, h0, T0⟩)
    (put : w.put p x = some w') (o' : Occ P S m G l1 q t1 k1) : Here (m.set c ⟨some w', h0, T0⟩) q := by
  have hh := I.here _ _ _ _ o'
  have hc : c < m.length := (List.getElem?_eq_some_iff.1 hw).1
  have ls : ∀ p, look (m.set c ⟨some w', h0, T0⟩) c p = w'.at p := by intro p; simp [look, hc]
  have lo : ∀ p, look m c p = w.at p := by intro p; simp [look, hw]
  have ln : ∀ c', c' ≠ c → ∀ p, look (m.set c ⟨some w', h0, T0⟩) c' p = look m c' p := by intro c' n p; simp [look, List.getElem?_set_ne (Ne.symm n)]
  obtain ⟨pa, pb, pc⟩ := put_at put
  have cover : Meet (.ptr c p) q → Cov q c p := by
    intro M
    by_cases e : l0 = l1
    · subst e; rw [← (o.same o').1]; exact ⟨rfl, List.prefix_rfl⟩
    · obtain ⟨_, _, _, _, _, sb, _⟩ := I.sole o u o' e M; exact sb _ _ ⟨rfl, List.prefix_rfl⟩
  cases q <;> simp only [Here] at hh ⊢
  case ptr c' p' =>
    by_cases e : c' = c
    · subst e
      rw [lo] at hh; rw [ls]
      by_cases e : p <+: p'
      · obtain ⟨_, q, rfl⟩ := cover ⟨c', p', ⟨rfl, e⟩, rfl, List.prefix_rfl⟩
        exact at_prefix (x := x) (by rw [← List.append_nil (p' ++ q), pa]; simp [V.at])
      · exact pc _ e hh
    · rw [ln _ e]; exact hh
  case cut c' o1 n =>
    intro hn
    obtain ⟨vs, a, b⟩ := hh hn
    by_cases e : c' = c
    · subst e
      rw [lo] at a; simp only [V.at, Option.some.injEq] at a; subst a
      rw [ls]
      cases p with
      | nil =>
        obtain ⟨_, _, _, _, x⟩ := cover ⟨c', [.elem o1], ⟨rfl, List.nil_prefix⟩, rfl, o1, Nat.le_refl _, by omega, List.prefix_rfl⟩
        simp at x
      | cons s p =>
        cases s with
        | part => simp [V.put] at put
        | elem i =>
          simp only [V.put] at put
          split at put <;> simp at put
          obtain ⟨z, _, rfl⟩ := put
          exact ⟨_, rfl, by simpa using b⟩
    · rw [ln _ e]; exact ⟨vs, a, b⟩

/-- The place behind an arrow gets a new value x; the arrows of x, and of the values L that are left over, come from the operands and from that place. -/
theorem Inv.rewrite {f : Nat → List Step → Loc (Nat ⊕ ι)} {x w w' : V} {L : List (T × V)} (I : Inv P d (Fr ((.ref true r t, .ptr c p) :: xs) R) m G)
    (hw : m[c]? = some ⟨some w, G.H c, G.M c⟩) (put : w.put p x = some w')
    (h : Src P (Fr ((.ref true r t, .ptr c p) :: xs) R) m G (fun l => Mine l ∨ ∃ π, l = .cell c (p ++ π)) ((t, x) :: L) f)
    (tx : Has P G x t) (ty : ∀ (i : Nat) (x : T × V), L[i]? = some x → Has P G x.2 x.1 ∧ x.1.upto d = true) :
    Inv P d (Fr L R) (m.set c ⟨some w', G.H c, G.M c⟩) G := by
  obtain ⟨w0, _, lv, hw0, hh, _, _, way, _⟩ := I.leads
  rw [hw] at hw0; simp at hw0; subst hw0
  have hc : c < m.length := I.lt lv
  have ls : ∀ p, look (m.set c ⟨some w', G.H c, G.M c⟩) c p = w'.at p := by intro p; simp [look, hc]
  have lo : ∀ p, look m c p = w.at p := by intro p; simp [look, hw]
  have ln : ∀ c', c' ≠ c → ∀ p, look (m.set c ⟨some w', G.H c, G.M c⟩) c' p = look m c' p := by intro c' n p; simp [look, List.getElem?_set_ne (Ne.symm n)]
  obtain ⟨pa, pb, pc⟩ := put_at put
  have hw' : Has P G w' (G.M c) := put_has hh way tx put
  have o0 : Occ P (Fr ((.ref true r t, .ptr c p) :: xs) R) m G (.var (.inl 0) []) (.ptr c p) (.ref true r t) none :=
    .first (x := (.ref true r t, .ptr c p)) (π := []) rfl rfl rfl
  have key : ∀ l q u k, Occ P (Fr L R) (m.set c ⟨some w', G.H c, G.M c⟩) G l q u k →
      (∃ (i : Nat) (y : T × V) (π : List Step), (l = .var (.inl i) π ∧ L[i]? = some y ∨ l = .cell c (p ++ π) ∧ y = (t, x)) ∧
        k = none ∧ y.1.way P.D π = some u ∧ y.2.at π = some q ∧ u.pt.isSome) ∨
      (¬ (Mine l ∨ ∃ π, l = .cell c (p ++ π)) ∧ Occ P (Fr ((.ref true r t, .ptr c p) :: xs) R) m G l q u k) := by
    intro l q u k o
    have ho := o
    cases o with
    | @var i π t p k s a b c e z =>
      cases i with
      | inl i => obtain ⟨y, hy, rfl⟩ := sl_some a; exact .inl ⟨i, y, π, .inl ⟨rfl, hy⟩, by simp [z], b, c, e⟩
      | inr i => exact .inr ⟨by simp [Mine], .var (s := s) a b c e z⟩
    | @cell c' π _ _ a b c1 e =>
      by_cases hc' : c' = c
      · subst hc'
        rw [ls] at c1
        by_cases hp : p <+: π
        · obtain ⟨π, rfl⟩ := hp
          rw [way_append _ way] at b; rw [pa] at c1
          exact .inl ⟨0, _, π, .inr ⟨rfl, rfl⟩, I.unlent o0 rfl ⟨rfl, List.prefix_append _ _⟩, b, c1, e⟩
        · refine .inr ⟨?_, .cell a b ?_ e⟩
          · rintro (h | ⟨π, h⟩)
            · exact h
            · cases h; exact hp (List.prefix_append _ _)
          · rw [lo]; exact (pb _ hp _ ((at_has hw' b c1).isPtr e)).1 c1
      · rw [ln _ hc'] at c1
        refine .inr ⟨?_, .cell a b c1 e⟩
        rintro (h | ⟨π, h⟩)
        · exact h
        · cases h; exact hc' rfl
  let F : Loc (Nat ⊕ ι) → Loc (Nat ⊕ ι) := fun l => match l with
    | .var (.inl i) π => f (i + 1) π
    | .cell c' π => if c' = c ∧ p <+: π then f 0 (π.drop p.length) else .cell c' π
    | l => l
  have hF : ∀ l, ¬ (Mine l ∨ ∃ π, l = .cell c (p ++ π)) → F l = l := by
    intro l h
    cases l with
    | var i π => cases i with
      | inl i => exact absurd (.inl trivial) h
      | inr i => rfl
    | cell c' π =>
      simp only [F]; split
      · next e => obtain ⟨rfl, π, rfl⟩ := e; exact absurd (.inr ⟨π, rfl⟩) h
      · rfl
  have hZ : ∀ {l : Loc (Nat ⊕ ι)} {i : Nat} {y : T × V} {π : List Step}, (l = .var (.inl i) π ∧ L[i]? = some y ∨ l = .cell c (p ++ π) ∧ y = (t, x)) →
      ∃ j, ((t, x) :: L)[j]? = some y ∧ F l = f j π ∧ (j = 0 → l = .cell c (p ++ π)) ∧ (∀ i, j = i + 1 → l = .var (.inl i) π) := by
    rintro l i y π (⟨rfl, h⟩ | ⟨rfl, rfl⟩)
    · exact ⟨i + 1, by simpa using h, rfl, by simp, by simp⟩
    · exact ⟨0, rfl, by simp [F], by simp, by simp⟩
  have old : ∀ l q u k, Occ P (Fr L R) (m.set c ⟨some w', G.H c, G.M c⟩) G l q u k → Occ P (Fr ((.ref true r t, .ptr c p) :: xs) R) m G (F l) q u k := by
    intro l q u k o
    rcases key _ _ _ _ o with ⟨i, y, π, a, rfl, b, c, e⟩ | ⟨n, o⟩
    · obtain ⟨j, h1, h2, _⟩ := hZ a; rw [h2]; exact (h.occ j y π u q h1 b c e).1
    · rw [hF l n]; exact o
  refine I.move F ?_ ?_ (Nat.le_refl _) (fun l q u k o => ⟨q, u, old _ _ _ _ o, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩) ?_ (fun _ _ _ a b => ⟨a, b⟩)
    (fun l q u k o => I.still o0 rfl hw put (old _ _ _ _ o)) ?_ ?_
  · intro i s a
    cases i with
    | inl i => obtain ⟨y, hy, rfl⟩ := sl_some a; exact ty i y hy
    | inr i => exact I.ty (.inr i) s a
  · intro c' hl
    by_cases e : c' = c
    · subst e; obtain ⟨_, _, _, b⟩ := I.cel _ hl; exact ⟨w', by simp [hc], hw', b⟩
    · obtain ⟨v, a, b⟩ := I.cel _ hl; exact ⟨v, by rw [List.getElem?_set_ne (Ne.symm e)]; exact a, b⟩
  · intro l q u k l' q' u' k' o o' n hu _
    rcases key _ _ _ _ o with ⟨i, y, π, a, rfl, b, c1, e⟩ | ⟨n1, o1⟩ <;> rcases key _ _ _ _ o' with ⟨i', y', π', a', rfl, b', c1', e'⟩ | ⟨n2, o2⟩
    · obtain ⟨j, h1, h2, h3, h4⟩ := hZ a
      obtain ⟨j', h1', h2', h3', h4'⟩ := hZ a'
      rw [h2, h2']
      refine h.inj j y π u q j' y' π' u' q' h1 b c1 e h1' b' c1' e' hu ?_
      by_cases e1 : j = j'
      · refine .inr fun e2 => n ?_
        subst e1 e2
        cases j with
        | zero => rw [h3 rfl, h3' rfl]
        | succ j => rw [h4 _ rfl, h4' _ rfl]
      · exact .inl e1
    · obtain ⟨j, h1, h2, _⟩ := hZ a
      rw [hF l' n2, h2]
      intro E
      have hz := (h.occ j y π u q h1 b c1 e).2
      simp only [hu, Bool.true_eq_false, or_false, E] at hz
      exact n2 hz
    · obtain ⟨j, h1, h2, _⟩ := hZ a'
      rw [hF l n1, h2]
      intro E
      have ho := h.occ j y' π' u' q' h1 b' c1' e'
      have ho1 := ho.1
      have hz := ho.2
      rw [← E] at ho1
      rw [← (o1.same ho1).2.1, hu] at hz
      simp only [Bool.true_eq_false, or_false, ← E] at hz
      exact n1 hz
    · rw [hF l n1, hF l' n2]; exact n
  · intro c' π z hl
    refine ⟨hl, rfl, rfl, ?_⟩
    by_cases e : c' = c
    · subst e
      rw [ls, lo]
      exact put_apart put (fun h => I.clear o0 rfl ⟨rfl, h⟩ z) (fun ⟨ρ, h⟩ => I.clear o0 rfl ⟨rfl, List.prefix_rfl⟩ (h ▸ Fz.ext _ _ ρ z))
    · exact ln _ e _
  · intro l q u k c1 π1 o hu E z
    rcases key _ _ _ _ o with ⟨i, y, π, a, rfl, b, c2, e⟩ | ⟨n, o⟩
    · obtain ⟨j, h1, h2, _⟩ := hZ a
      have hz := (h.occ j y π u q h1 b c2 e).2
      rw [h2] at E
      simp only [hu, Bool.true_eq_false, or_false, E, Mine, false_or] at hz
      obtain ⟨π2, hz⟩ := hz
      cases hz
      exact absurd z (I.clear o0 rfl ⟨rfl, List.prefix_append _ _⟩)
    · rw [hF l n] at E; exact E

/-- Put x where the arrow leads, and have what was there. -/
theorem Inv.swap {x : V} (I : Inv P d (Fr [(.ref true r t, .ptr c p), (t, x)] R) m G) :
    ∃ v w w', look m c p = some v ∧ m[c]? = some ⟨some w, G.H c, G.M c⟩ ∧ w.put p x = some w' ∧ Inv P d (Fr [(t, v)] R) (m.set c ⟨some w', G.H c, G.M c⟩) G := by
  obtain ⟨w, v, lv, hw, hh, y, hv, way, hvt, ut⟩ := I.leads
  obtain ⟨w', put⟩ := put_some x (v := w) (p := p) (by simp [hv])
  refine ⟨v, w, w', by rw [y, hv], hw, put, ?_⟩
  have o0 : Occ P (Fr [(.ref true r t, .ptr c p), (t, x)] R) m G (.var (.inl 0) []) (.ptr c p) (.ref true r t) none :=
    .first (x := (.ref true r t, .ptr c p)) (π := []) rfl rfl rfl
  refine I.rewrite (f := fun i π => if i = 0 then .var (.inl 1) π else .cell c (p ++ π)) hw put ⟨?_, ?_⟩ (I.ty (.inl 1) ⟨_, _, _⟩ rfl).1 ?_
  · intro i z π u q a b c' e
    match i with
    | 0 =>
      simp at a; subst a
      exact ⟨.var (s := ⟨x, t, none⟩) rfl b c' e (by simp), .inl (.inl trivial)⟩
    | 1 =>
      simp at a; subst a
      have := Occ.cell (S := Fr [(.ref true r t, .ptr c p), (t, x)] R) (P := P) (m := m) (G := G) (c := c) (π := p ++ π) (t := u) (p := q) lv
        (by rw [way_append _ way]; exact b) (by rw [y, at_append, hv]; exact c') e
      rw [I.unlent o0 rfl ⟨rfl, List.prefix_append _ _⟩] at this
      exact ⟨this, .inl (.inr ⟨π, rfl⟩)⟩
    | i + 2 => simp at a
  · intro i z π u q i' z' π' u' q' a _ _ _ a' _ _ _ _ n
    match i, i' with
    | 0, 0 | 1, 1 => simpa using n
    | 0, 1 | 1, 0 => simp
    | i + 2, _ => simp at a
    | _, i + 2 => simp at a'
  · intro i z a; cases i <;> simp at a; subst a; exact ⟨hvt, ut⟩

/-- The array behind the arrow gets n more elements, copies of x. -/
theorem Inv.grow {x : V} (I : Inv P d (Fr ((.ref true r (.arr t), .ptr c []) :: a :: (t, x) :: xs) R) m G) (dup : ∀ π u, t.way P.D π = some u → (x.at π).isSome → u.pt.isSome → u.uq = false) :
    ∃ vs, look m c [] = some (.arr vs) ∧ m[c]? = some ⟨some (.arr vs), G.H c, G.M c⟩ ∧
      Inv P d (Fr [] R) (m.set c ⟨some (.arr (vs ++ List.replicate n x)), G.H c, G.M c⟩) G := by
  obtain ⟨w, v, lv, hw, hh, y, hv, way, hvt, ut⟩ := I.leads
  simp [V.at] at hv; subst hv
  obtain ⟨vs, rfl, he⟩ := hvt.elems
  refine ⟨vs, by rw [y]; rfl, hw, ?_⟩
  have o0 : Occ P (Fr ((.ref true r (.arr t), .ptr c []) :: a :: (t, x) :: xs) R) m G (.var (.inl 0) []) (.ptr c []) (.ref true r (.arr t)) none :=
    .first (x := (.ref true r (.arr t), .ptr c [])) (π := []) rfl rfl rfl
  have hx := (I.ty (.inl 2) ⟨_, _, _⟩ rfl).1
  have elem : ∀ {i : Nat} {q : V} {π : List Step}, V.nth (vs ++ List.replicate n x) i π = some q → (i < vs.length ∧ V.nth vs i π = some q) ∨ (¬ i < vs.length ∧ x.at π = some q) := by
    intro i q π h
    rw [nth_eq] at h ⊢
    by_cases e : i < vs.length
    · rw [List.getElem?_append_left e] at h; exact .inl ⟨e, h⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
      split at h
      · exact .inr ⟨e, h⟩
      · simp at h
  refine I.rewrite (f := fun _ π => match π with
    | .elem i :: π => if i < vs.length then .cell c (.elem i :: π) else .var (.inl 2) π | π => .cell c π) (L := []) (p := []) hw rfl ⟨?_, ?_⟩ ?_ (by simp)
  · intro i z π u q a b c' e
    cases i <;> simp at a; subst a
    cases π with
    | nil => simp [T.way] at b; subst b; simp [T.pt] at e
    | cons s π =>
      cases s with
      | part => simp [T.way] at b
      | elem i =>
        simp only [V.at] at c'
        rcases elem c' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := Occ.cell (S := Fr ((.ref true r (.arr t), .ptr c []) :: a :: (t, x) :: xs) R) (P := P) (m := m) (G := G) (c := c) (π := .elem i :: π) (t := u) (p := q) lv
            (by simp [T.way] at way; rw [way]; exact b) (by rw [y]; exact h2) e
          rw [I.unlent o0 rfl ⟨rfl, List.nil_prefix⟩] at this
          simp only [h1, ite_true]
          exact ⟨this, .inl (.inr ⟨_, rfl⟩)⟩
        · simp only [h1, ite_false]
          exact ⟨.var (s := ⟨x, t, none⟩) rfl b h2 e (by simp), .inl (.inl trivial)⟩
  · intro i z π u q i' z' π' u' q' a b c' e a' b' c1 e' hu n
    cases i <;> simp at a; subst a
    cases i' <;> simp at a'; subst a'
    cases π with
    | nil => simp [T.way] at b; subst b; simp [T.pt] at e
    | cons s π =>
      cases s with
      | part => simp [T.way] at b
      | elem i =>
        cases π' with
        | nil => simp [T.way] at b'; subst b'; simp [T.pt] at e'
        | cons s' π' =>
          cases s' with
          | part => simp [T.way] at b'
          | elem i' =>
            simp only [V.at] at c'
            rcases elem c' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [h1, ite_true]; split
              · simpa using n
              · simp
            · simp [dup π u b (by simp [h2]) e] at hu
  · refine .arr fun i v h => ?_
    by_cases e : i < vs.length
    · rw [List.getElem?_append_left e] at h; exact he i v h
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
      split at h <;> simp at h
      subst h; exact hx

theorem free_ne {m : Mem} {f : Cell → Cell} (n : c' ≠ c) : (m.modify c f)[c']? = m[c']? := by
  rw [List.getElem?_modify]; simp [Ne.symm n]

/-- Without cell c. -/
def Gh.free (G : Gh) (c : Nat) : Gh := { G with lv := fun x => G.lv x ∧ x ≠ c }

/-- What an owner owns, out of its cell, which is freed. -/
theorem Inv.take (I : Inv P d (Fr ((.own t, .ptr c []) :: xs) R) m G) :
    ∃ w, look m c [] = some w ∧ Inv P d (Fr ((t, w) :: xs) R) (m.modify c fun k => { k with v := none }) (G.free c) := by
  have h := I.ty (.inl 0) ⟨_, _, _⟩ rfl
  obtain ⟨c', e, lv, hM, hH⟩ := h.1.owned
  cases e
  obtain ⟨w, hw, hh, y⟩ := look_cel I lv
  rw [hM] at hh
  refine ⟨w, by rw [y]; simp [V.at], ?_⟩
  have o0 : Occ P (Fr ((.own t, .ptr c []) :: xs) R) m G (.var (.inl 0) []) (.ptr c []) (.own t) none :=
    .first (x := (.own t, .ptr c [])) (π := []) rfl rfl rfl
  have alone : ∀ l q u k, Occ P (Fr ((.own t, .ptr c []) :: xs) R) m G l q u k → .var (.inl 0) [] ≠ l → ¬ q.to c := by
    intro l q u k o n hq
    obtain ⟨π, hπ⟩ := hq.cov
    obtain ⟨_, _, _, _, a, _⟩ := I.sole o0 rfl o n ⟨c, π, ⟨rfl, List.nil_prefix⟩, hπ⟩
    simp [T.life] at a
  have ln : ∀ c', c' ≠ c → ∀ p, look (m.modify c fun k => { k with v := none }) c' p = look m c' p := by
    intro c' n p; simp [look, free_ne n]
  let F : Loc (Nat ⊕ ι) → Loc (Nat ⊕ ι) := fun | .var (.inl 0) π => .cell c π | l => l
  have hF : ∀ l, F l ≠ .var (.inl 0) [] := by
    intro l h
    cases l with
    | var i π => cases i with
      | inl i => cases i <;> simp [F] at h
      | inr i => simp [F] at h
    | cell => simp [F] at h
  have old : ∀ l q u k, Occ P (Fr ((t, w) :: xs) R) (m.modify c fun k => { k with v := none }) (G.free c) l q u k → Occ P (Fr ((.own t, .ptr c []) :: xs) R) m G (F l) q u k := by
    intro l q u k o
    cases o with
    | @var i π t p k s a b c1 e z =>
      cases i with
      | inl i =>
        cases i with
        | zero =>
          simp [sl] at a; subst a
          simp at z; subst z
          have := Occ.cell (S := Fr ((.own t, .ptr c []) :: xs) R) (P := P) (m := m) (G := G) (π := π) lv (by rw [hM]; exact b) (by rw [y]; exact c1) e
          rw [I.unlent o0 rfl ⟨rfl, List.nil_prefix⟩] at this
          exact this
        | succ i => exact .var (s := s) (by simpa [sl] using a) b c1 e z
      | inr i => exact .var (s := s) a b c1 e z
    | @cell c' π _ _ a b c1 e => rw [ln _ a.2] at c1; exact .cell a.1 b c1 e
  have keep : ∀ {v u} (g : List Step → Loc (Nat ⊕ ι)), Has P G v u → (∀ π u' q, u.way P.D π = some u' → v.at π = some q → u'.pt.isSome →
      ∃ k, Occ P (Fr ((.own t, .ptr c []) :: xs) R) m G (g π) q u' k ∧ g π ≠ .var (.inl 0) []) → Has P (G.free c) v u := by
    intro v u g h1 h2
    refine h1.keep fun π u' q c' a b e to hl => ⟨⟨hl, ?_⟩, rfl, rfl⟩
    rintro rfl
    obtain ⟨k, o, n⟩ := h2 π u' q a b e
    exact alone _ _ _ _ o n.symm to
  refine I.move F ?_ ?_ (Nat.le_refl _) (fun l q u k o => ⟨q, u, old _ _ _ _ o, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩) ?_ (fun _ _ _ a b => ⟨a, b.1⟩) ?_ ?_ ?_
  · intro i s a
    cases i with
    | inl i =>
      cases i with
      | zero =>
        simp [sl] at a; subst a
        refine ⟨keep (.cell c) hh fun π u q a b e => ⟨_, .cell lv (by rw [hM]; exact a) (by rw [y]; exact b) e, by simp⟩, by simpa [T.upto] using h.2⟩
      | succ i =>
        have a' : (Fr ((.own t, .ptr c []) :: xs) R) (.inl (i + 1)) = some s := by simpa [sl] using a
        have := I.ty _ s a'
        exact ⟨keep (.var (.inl (i + 1))) this.1 fun π u q a b e => ⟨_, .var a' a b e rfl, by simp⟩, this.2⟩
    | inr i =>
      have a' : (Fr ((.own t, .ptr c []) :: xs) R) (.inr i) = some s := a
      have := I.ty _ s a'
      exact ⟨keep (.var (.inr i)) this.1 fun π u q a b e => ⟨_, .var a' a b e rfl, by simp⟩, this.2⟩
  · intro c' hl
    obtain ⟨v, a, b, x⟩ := I.cel c' hl.1
    refine ⟨v, by rw [free_ne hl.2]; exact a, keep (.cell c') b fun π u q a' b' e => ⟨_, .cell hl.1 a' ?_ e, by simp⟩, x⟩
    simp [look, a, b']
  · intro l q u k l' q' u' k' o o' n _ _
    cases o with
    | @var i π _ _ _ _ a _ _ _ _ =>
      cases o' with
      | @var i' π' _ _ _ _ a' _ _ _ _ =>
        rcases i with (_ | i) | i <;> rcases i' with (_ | i') | i' <;> simp_all [F]
      | cell a' => rcases i with (_ | i) | i <;> simp_all [F]; exact fun e => absurd e.symm a'.2
    | cell a =>
      cases o' with
      | @var i' π' _ _ _ _ a' _ _ _ _ => rcases i' with (_ | i') | i' <;> simp_all [F]; exact fun e => absurd e a.2
      | cell a' => exact n
  · intro l q u k o
    have o1 := old _ _ _ _ o
    have nc := alone _ _ _ _ o1 (hF l).symm
    have hh := I.here _ _ _ _ o1
    cases q <;> simp only [Here] at hh ⊢
    · rw [ln _ (fun e => nc e)]; exact hh
    · intro hn; rw [ln _ (fun e => nc ⟨e, hn⟩)]; exact hh hn
  · intro c' π z hl
    have n : c' ≠ c := by rintro rfl; exact I.clear o0 rfl ⟨rfl, List.nil_prefix⟩ z
    exact ⟨⟨hl, n⟩, rfl, rfl, ln _ n _⟩
  · intro l q u k c1 π1 _ _ E z
    cases l with
    | var i π => cases i with
      | inl i => cases i with
        | zero => simp only [F, Loc.cell.injEq] at E; obtain ⟨rfl, rfl⟩ := E; exact absurd z (I.clear o0 rfl ⟨rfl, List.nil_prefix⟩)
        | succ i => simp [F] at E
      | inr i => simp [F] at E
    | cell => simpa [F] using E
end Ki.Own
