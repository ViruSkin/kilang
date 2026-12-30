import Ki.Own.Loans
/-!
# The variables of a function, as the checker sees them and as they are
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {κ : Type} {K : κ → Option Sl} {m : Mem} {G : Gh} {d : Nat} {xs : List (T × V)} {θ : List Nat} {Γ Δ Γ' : Env} {ρ : List V}
variable [Fz]

/-! ### What the checker does to the variables -/

/-- In Γ' less can be used than in Γ. -/
def Le (Γ' Γ : Env) : Prop := Γ'.length = Γ.length ∧ ∀ (i : Nat) t m, Γ[i]? = some (t, m) → ∃ m', Γ'[i]? = some (t, m') ∧ (m' = m ∨ m' = .moved)
theorem Le.refl : Le Γ Γ := ⟨rfl, fun _ _ m h => ⟨m, h, .inl rfl⟩⟩
theorem Le.trans (a : Le Γ Δ) (b : Le Δ Γ') : Le Γ Γ' := by
  refine ⟨a.1.trans b.1, fun i t m h => ?_⟩
  obtain ⟨m1, h1, h2⟩ := b.2 i t m h
  obtain ⟨m2, h3, h4⟩ := a.2 i t m1 h1
  refine ⟨m2, h3, ?_⟩
  rcases h4 with rfl | rfl
  · exact h2
  · exact .inr rfl

/-- Γ' is Γ but for variables that cannot be copied and are moved, none of the first `keep`. -/
def Same (D : Decls) (keep : Nat) (Γ Γ' : Env) : Prop := Γ'.length = Γ.length ∧ ∀ (i : Nat) t m, Γ[i]? = some (t, m) →
  ∃ m', Γ'[i]? = some (t, m') ∧ (m' = m ∨ m = .free ∧ t.copy D = false ∧ m' = .moved ∧ keep + i < Γ.length)
variable {D : Decls} {keep : Nat}
theorem Same.refl : Same D keep Γ Γ := ⟨rfl, fun _ _ m h => ⟨m, h, .inl rfl⟩⟩
theorem Same.trans (a : Same D keep Γ Δ) (b : Same D keep Δ Γ') : Same D keep Γ Γ' := by
  refine ⟨b.1.trans a.1, fun i t m h => ?_⟩
  obtain ⟨m1, h1, h2⟩ := a.2 i t m h
  obtain ⟨m2, h3, h4⟩ := b.2 i t m1 h1
  refine ⟨m2, h3, ?_⟩
  rcases h2 with rfl | h2
  · rw [a.1] at h4; exact h4
  · rcases h4 with rfl | h4
    · exact .inr h2
    · exact .inr ⟨h2.1, h2.2.1, h4.2.2.1, h2.2.2.2⟩
theorem Same.le (a : Same D keep Γ Γ') : Le Γ' Γ := ⟨a.1, fun i t m h => by
  obtain ⟨m', h1, h2⟩ := a.2 i t m h; exact ⟨m', h1, h2.imp id fun h => h.2.2.1⟩⟩
theorem Same.weaken (a : Same D k Γ Γ') (h : keep ≤ k) : Same D keep Γ Γ' := ⟨a.1, fun i t m e => by
  obtain ⟨m', h1, h2⟩ := a.2 i t m e; exact ⟨m', h1, h2.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, by omega⟩⟩⟩
theorem Same.tail {A : Env} (a : Same D keep (A ++ Γ) Δ) : Same D keep Γ (Δ.drop A.length) := by
  refine ⟨by have := a.1; simp at this ⊢; omega, fun i t m h => ?_⟩
  obtain ⟨m', h1, h2⟩ := a.2 (A.length + i) t m (by rw [List.getElem?_append_right (by omega)]; simpa using h)
  refine ⟨m', by rw [List.getElem?_drop]; exact h1, h2.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; simp at this; omega⟩⟩

theorem join_get : ∀ {Γ Δ : Env} {i : Nat} {t : T} {a b : Mark}, Γ[i]? = some (t, a) → Δ[i]? = some (t, b) → (join Γ Δ)[i]? = some (t, if a = b then a else .moved)
  | (t, a) :: Γ, (u, b) :: Δ, 0, _, _, _, h, h' => by simp at h h'; simp [join, h, h']
  | (t, a) :: Γ, (u, b) :: Δ, i + 1, _, _, _, h, h' => by simp [join]; exact join_get (by simpa using h) (by simpa using h')
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
theorem join_len : ∀ {Γ Δ : Env}, Γ.length = Δ.length → (join Γ Δ).length = Γ.length
  | [], [], _ => rfl
  | (_, _) :: Γ, (_, _) :: Δ, h => by simp [join]; exact join_len (by simpa using h)
theorem Same.join (a : Same D keep Γ Δ) (b : Same D keep Γ Γ') : Same D keep Γ (join Δ Γ') ∧ Le (join Δ Γ') Δ ∧ Le (join Δ Γ') Γ' := by
  have hl : (Ki.Own.join Δ Γ').length = Δ.length := join_len (by rw [a.1, b.1])
  have get : ∀ (i : Nat) t, (∃ m, Δ[i]? = some (t, m)) ∨ (∃ m, Γ'[i]? = some (t, m)) → ∃ m, Γ[i]? = some (t, m) := by
    rintro i t (⟨m, h⟩ | ⟨m, h⟩)
    · have : i < Γ.length := by rw [← a.1]; exact (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨m', h1, _⟩ := a.2 i _ _ (List.getElem?_eq_getElem this)
      rw [h] at h1; simp at h1; exact ⟨Γ[i].2, by rw [List.getElem?_eq_getElem this, h1.1]⟩
    · have : i < Γ.length := by rw [← b.1]; exact (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨m', h1, _⟩ := b.2 i _ _ (List.getElem?_eq_getElem this)
      rw [h] at h1; simp at h1; exact ⟨Γ[i].2, by rw [List.getElem?_eq_getElem this, h1.1]⟩
  refine ⟨⟨hl.trans a.1, fun i t m h => ?_⟩, ⟨hl, fun i t m h => ?_⟩, ⟨hl.trans (a.1.trans b.1.symm), fun i t m h => ?_⟩⟩
  · obtain ⟨m1, h1, h2⟩ := a.2 i t m h
    obtain ⟨m2, h3, h4⟩ := b.2 i t m h
    refine ⟨_, join_get h1 h3, ?_⟩
    split
    · exact h2
    · next n =>
      rcases h2 with rfl | h2
      · rcases h4 with rfl | h4
        · exact absurd rfl n
        · exact .inr ⟨h4.1, h4.2.1, rfl, h4.2.2.2⟩
      · exact .inr ⟨h2.1, h2.2.1, rfl, h2.2.2.2⟩
  · obtain ⟨m0, h0⟩ := get i t (.inl ⟨m, h⟩)
    obtain ⟨m2, h3, h4⟩ := b.2 i t m0 h0
    refine ⟨_, join_get h h3, ?_⟩; split <;> simp
  · obtain ⟨m0, h0⟩ := get i t (.inr ⟨m, h⟩)
    obtain ⟨m2, h3, h4⟩ := a.2 i t m0 h0
    refine ⟨_, join_get h3 h, ?_⟩; split <;> simp_all

/-- What is left when only the first `keep` count. -/
def hide (keep : Nat) : Env → Env | [] => [] | (t, m) :: Γ => (t, if keep ≤ Γ.length then .moved else m) :: hide keep Γ
theorem ite_iff {a b : Prop} [Decidable a] [Decidable b] {x y : α} (h : a ↔ b) : (if a then x else y) = if b then x else y := by simp [h]
theorem hide_len : ∀ {Γ : Env}, (hide keep Γ).length = Γ.length | [] => rfl | _ :: Γ => by simp [hide, hide_len (Γ := Γ)]
theorem hide_get : ∀ {Γ : Env} {i : Nat}, (hide keep Γ)[i]? = (Γ[i]?).map fun x => (x.1, if keep + i < Γ.length then .moved else x.2)
  | [], i => by simp [hide]
  | (t, m) :: Γ, 0 => by simp only [hide, List.getElem?_cons_zero, Option.map_some, List.length_cons]; congr 2; exact ite_iff (by omega)
  | (t, m) :: Γ, i + 1 => by simp only [hide, List.getElem?_cons_succ, hide_get (Γ := Γ), List.length_cons]; congr 1; funext x; congr 1; exact ite_iff (by omega)
theorem hide_le : Le (hide keep Γ) Γ := ⟨hide_len, fun i t m h => ⟨_, by rw [hide_get, h]; rfl, by split <;> simp⟩⟩
theorem hide_drop {A : Env} : (hide keep (A ++ Γ)).drop A.length = hide keep Γ := by
  induction A with
  | nil => rfl
  | cons a A ih => simpa [hide] using ih
theorem Same.hide (a : Same D keep Γ Γ') : hide keep Γ' = hide keep Γ := by
  apply List.ext_getElem?
  intro i
  rw [hide_get, hide_get, a.1]
  cases h : Γ[i]? with
  | none =>
    have : Γ'[i]? = none := by rw [List.getElem?_eq_none_iff, a.1]; exact List.getElem?_eq_none_iff.1 h
    simp [this]
  | some x =>
    obtain ⟨m', h1, h2⟩ := a.2 i x.1 x.2 h
    rw [h1]; simp
    rcases h2 with rfl | h2
    · rfl
    · simp [h2.2.2.2]
theorem Same.hide_le (a : Same D keep Γ Γ') : Le (Ki.Own.hide keep Γ) Γ' := by rw [← a.hide]; exact Ki.Own.hide_le

theorem use_same (h : use D keep Γ i = some (t, Γ')) : Same D keep Γ Γ' := by
  unfold use at h
  split at h
  · next t' e =>
    split at h
    · simp at h; rw [h.2]; exact .refl
    · next c =>
      split at h <;> simp at h
      next k =>
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, fun j u m h => ?_⟩
        by_cases hj : i = j
        · subst hj; rw [e] at h; cases h
          exact ⟨.moved, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1], .inr ⟨rfl, by simpa using c, rfl, k⟩⟩
        · exact ⟨m, by rw [List.getElem?_set_ne hj]; exact h, .inl rfl⟩
  · simp at h
theorem uses_same : ∀ {js Γ ts Γ'}, uses D keep Γ js = some (ts, Γ') → Same D keep Γ Γ'
  | [], Γ, ts, Γ', h => by simp [uses] at h; rw [h.2]; exact .refl
  | j :: js, Γ, ts, Γ', h => by
    simp only [uses] at h
    split at h
    · next h1 =>
      split at h <;> simp at h
      next h2 => obtain ⟨_, rfl⟩ := h; exact (use_same h1).trans (uses_same h2)
    · simp at h

/-! ### The variables as they are -/

def slot (θ : List Nat) (t : T) (v : V) : Mark → Option Sl
  | .free => some ⟨v, t.sub θ, none⟩ | .lent n u => some ⟨v, t.sub θ, some (rg θ n, u)⟩ | .moved => none
def fr (θ : List Nat) (Γ : Env) (ρ : List V) (i : Nat) : Option Sl := match Γ[i]?, ρ[i]? with | some (t, m), some v => slot θ t v m | _, _ => none
abbrev Fm (θ : List Nat) (Γ : Env) (ρ : List V) (K : κ → Option Sl) : Nat ⊕ κ → Option Sl := Sum.elim (fr θ Γ ρ) K

theorem fr_some (h : fr θ Γ ρ i = some s) : ∃ t m v, Γ[i]? = some (t, m) ∧ ρ[i]? = some v ∧ slot θ t v m = some s := by
  unfold fr at h; split at h
  · next t m v a b => exact ⟨t, m, v, a, b, h⟩
  · simp at h
theorem fr_get {m : Mark} {i : Nat} (a : Γ[i]? = some (t, m)) (b : ρ[i]? = some v) : fr θ Γ ρ i = slot θ t v m := by simp [fr, a, b]

/-- Other variables of a function, each of them one that was there. -/
theorem Inv.vars (hD : P.D.Fine) (I : Inv P d (Fm θ Γ ρ K) m G) (g : Nat → Nat)
    (h : ∀ i t m v s, Γ'[i]? = some (t, m) → ρ'[i]? = some v → slot θ' t v m = some s → fr θ Γ ρ (g i) = some s)
    (inj : ∀ i j, i < Γ'.length → j < Γ'.length → g i = g j → i = j) : Inv P d (Fm θ' Γ' ρ' K) m G := by
  refine I.pull hD (fun | .inl i => .inl (g i) | .inr i => .inr i) ?_ ?_
  · rintro (i | i) s e
    · obtain ⟨t, m, v, a, b, c⟩ := fr_some e; exact h i t m v s a b c
    · exact e
  · rintro (i | i) s (j | j) s' e e' x
    · left
      obtain ⟨_, _, _, a, _⟩ := fr_some e; obtain ⟨_, _, _, a', _⟩ := fr_some e'
      simp at x; rw [inj i j (List.getElem?_eq_some_iff.1 a).1 (List.getElem?_eq_some_iff.1 a').1 x]
    · simp at x
    · simp at x
    · left; simpa using x

theorem slot_le {m m' : Mark} (h : m' = m ∨ m' = .moved) (e : slot θ t v m' = some s) : slot θ t v m = some s := by
  rcases h with rfl | rfl
  · exact e
  · simp [slot] at e
theorem Le.get {i : Nat} {t : T} {m' : Mark} (h : Le Γ' Γ) (e : Γ'[i]? = some (t, m')) : ∃ m, Γ[i]? = some (t, m) ∧ (m' = m ∨ m' = .moved) := by
  have hi : i < Γ.length := by rw [← h.1]; exact (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨m1, a, b⟩ := h.2 i _ _ (List.getElem?_eq_getElem hi)
  rw [e] at a; simp at a; exact ⟨Γ[i].2, by rw [List.getElem?_eq_getElem hi, a.1], a.2 ▸ b⟩

theorem fresh_len : (fresh ts).length = ts.length := by simp [fresh]
theorem fresh_get {ts : List T} {i : Nat} : (fresh ts)[i]? = (ts[i]?).map (·, Mark.free) := by simp [fresh]

/-- Leave out the variables vs in the middle, and what Γ' does not have. -/
theorem Inv.cutv (hD : P.D.Fine) {us vs : List V} {A : List T} (I : Inv P d (Fm θ (fresh A ++ Δ) (us ++ (vs ++ ρ)) K) m G) (hu : us.length = A.length)
    (h : Le Γ' (Δ.drop vs.length)) : Inv P d (Fm θ (fresh A ++ Γ') (us ++ ρ) K) m G := by
  refine I.vars hD (fun i => if i < A.length then i else i + vs.length) (fun i t m v s a b c => ?_) (fun i j _ _ e => by split at e <;> split at e <;> omega)
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left (by rw [fresh_len]; exact hi)] at a
    rw [List.getElem?_append_left (by omega)] at b
    simp only [hi, ite_true]
    rw [fr_get (t := t) (m := m) (v := v) (by rw [List.getElem?_append_left (by rw [fresh_len]; exact hi)]; exact a) (by rw [List.getElem?_append_left (by omega)]; exact b)]; exact c
  · rw [List.getElem?_append_right (by rw [fresh_len]; omega), fresh_len] at a
    rw [List.getElem?_append_right (by omega)] at b
    simp only [hi, ite_false]
    obtain ⟨m1, a1, a2⟩ := Le.get h a
    rw [List.getElem?_drop] at a1
    rw [fr_get (t := t) (m := m1) (v := v) (by rw [List.getElem?_append_right (by rw [fresh_len]; omega), fresh_len, ← a1]; congr 1; omega)
      (by rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← b]; congr 1; omega)]
    exact slot_le a2 c

/-- Fewer variables that can be used. -/
theorem Inv.less (hD : P.D.Fine) (I : Inv P d (Fm θ Γ ρ K) m G) (h : Le Γ' Γ) : Inv P d (Fm θ Γ' ρ K) m G :=
  Inv.cutv (A := []) (us := []) (vs := []) (Δ := Γ) hD I rfl h

/-- Values that lie beside become variables. -/
theorem Inv.push (hD : P.D.Fine) {ts : List T} {vs : List V} (I : Inv P d (Fr ((ts.map (T.sub θ)).zip vs) (Fm θ Γ ρ K)) m G) (hl : vs.length = ts.length) :
    Inv P d (Fm θ (fresh ts ++ Γ) (vs ++ ρ) K) m G := by
  refine I.pull hD (fun | .inl i => if i < ts.length then .inl i else .inr (.inl (i - ts.length)) | .inr i => .inr (.inr i)) ?_ ?_
  · rintro (i | i) s e
    · obtain ⟨t, m, v, a, b, c⟩ := fr_some e
      by_cases hi : i < ts.length
      · rw [List.getElem?_append_left (by rw [fresh_len]; exact hi), fresh_get] at a
        rw [List.getElem?_append_left (by omega)] at b
        simp only [Option.map_eq_some_iff] at a; obtain ⟨t', a, e'⟩ := a; cases e'
        have z : ((ts.map (T.sub θ)).zip vs)[i]? = some (t.sub θ, v) := List.getElem?_zip_eq_some.2 ⟨by rw [List.getElem?_map, a]; rfl, b⟩
        simp only [hi, ite_true, Sum.elim_inl, sl, z]
        exact c
      · rw [List.getElem?_append_right (by rw [fresh_len]; omega), fresh_len] at a
        rw [List.getElem?_append_right (by omega), hl] at b
        simp only [hi, ite_false, Sum.elim_inr, Sum.elim_inl]
        rw [fr_get a b]; exact c
    · exact e
  · rintro (i | i) s (j | j) s' e e' x <;> simp only at x
    · left; split at x <;> split at x <;> simp at x <;> congr 1 <;> omega
    · split at x <;> simp at x
    · split at x <;> simp at x
    · left; simpa using x

/-- The variables of a function that is done go. -/
theorem Inv.done (hD : P.D.Fine) (I : Inv P d (Fm θ ((t, .free) :: Γ) (v :: ρ) K) m G) : Inv P d (Fr [(t.sub θ, v)] K) m G := by
  refine I.pull hD (fun | .inl i => .inl i | .inr i => .inr i) ?_ ?_
  · rintro (i | i) s e
    · obtain ⟨x, a, rfl⟩ := sl_some e
      cases i <;> simp at a; subst a; rfl
    · exact e
  · rintro (i | i) s (j | j) s' e e' x <;> simp at x <;> simp [x]

/-- A variable is used: its value lies beside. -/
theorem use_ok (hD : P.D.Fine) (I : Inv P d (Fr xs (Fm θ Γ ρ K)) m G) (hl : ρ.length = Γ.length) (h : use P.D keep Γ j = some (t, Γ')) :
    ∃ v, ρ[j]? = some v ∧ Inv P d (Fr (xs ++ [(t.sub θ, v)]) (Fm θ Γ' ρ K)) m G := by
  have hs := use_same h
  have hf : Γ[j]? = some (t, .free) ∧ (t.copy P.D = true ∨ Γ' = Γ.set j (t, .moved)) := by
    unfold use at h; split at h
    · next t' e =>
      split at h
      · next c => simp at h; obtain ⟨rfl, _⟩ := h; exact ⟨e, .inl c⟩
      · split at h <;> simp at h; obtain ⟨rfl, h⟩ := h; exact ⟨e, .inr h.symm⟩
    · simp at h
  have hj := (List.getElem?_eq_some_iff.1 hf.1).1
  refine ⟨ρ[j], List.getElem?_eq_getElem (by omega), I.pull hD (fun | .inl i => if i < xs.length then .inl i else .inr (.inl j) | .inr i => .inr i) ?_ ?_⟩
  · rintro (i | i | i) s e
    · obtain ⟨x, a, rfl⟩ := sl_some e
      by_cases hi : i < xs.length
      · rw [List.getElem?_append_left hi] at a; simp only [hi, ite_true, Sum.elim_inl, sl, a, Option.map_some]
      · rw [List.getElem?_append_right (by omega)] at a
        cases hx : i - xs.length <;> rw [hx] at a <;> simp at a
        subst a; simp only [hi, ite_false, Sum.elim_inr, Sum.elim_inl]
        rw [fr_get hf.1 (List.getElem?_eq_getElem (by omega))]; rfl
    · obtain ⟨t1, m1, v, a, b, c⟩ := fr_some e
      obtain ⟨m2, a1, a2⟩ := Le.get hs.le a
      simp only [Sum.elim_inr, Sum.elim_inl]; rw [fr_get a1 b]; exact slot_le a2 c
    · exact e
  · have free : ∀ s, (Fr xs (Fm θ Γ' ρ K)) (.inr (.inl j)) = some s → t.copy P.D = true := by
      intro s e
      rcases hf.2 with c | rfl
      · exact c
      · obtain ⟨t1, m1, v, a, b, c⟩ := fr_some (Γ := Γ.set j (t, .moved)) (ρ := ρ) (θ := θ) e
        rw [List.getElem?_set_self hj] at a; cases a; simp [slot] at c
    rintro (i | i) s (k | k) s' e e' x <;> simp only at x
    · obtain ⟨y, a, rfl⟩ := sl_some e; obtain ⟨y', a', _⟩ := sl_some e'
      have h1 := (List.getElem?_eq_some_iff.1 a).1; have h2 := (List.getElem?_eq_some_iff.1 a').1
      simp at h1 h2
      left; split at x <;> split at x <;> simp at x <;> congr 1 <;> omega
    · split at x <;> simp at x
      subst x
      obtain ⟨y, a, rfl⟩ := sl_some e
      right
      next hi =>
        rw [List.getElem?_append_right (by omega)] at a
        cases hx : i - xs.length <;> rw [hx] at a <;> simp at a
        subst a; simpa using free _ e'
    · split at x <;> simp at x
      subst x
      right
      next hi =>
        have := free _ e
        obtain ⟨t1, m1, v, a, b, c⟩ := fr_some e
        obtain ⟨m2, a1, a2⟩ := Le.get hs.le a
        rw [hf.1] at a1; cases a1
        cases m1 <;> simp [slot] at c <;> subst c <;> simpa using this
    · left; simpa using x

theorem uses_ok (hD : P.D.Fine) : ∀ {js : List Nat} {xs Γ ts Γ'}, Inv P d (Fr xs (Fm θ Γ ρ K)) m G → ρ.length = Γ.length → uses P.D keep Γ js = some (ts, Γ') →
    ∃ vs, pick ρ js = some vs ∧ vs.length = ts.length ∧ Inv P d (Fr (xs ++ (ts.map (T.sub θ)).zip vs) (Fm θ Γ' ρ K)) m G
  | [], xs, Γ, ts, Γ', I, _, h => by simp [uses] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], rfl, rfl, by simpa using I⟩
  | j :: js, xs, Γ, ts, Γ', I, hl, h => by
    simp only [uses] at h
    split at h
    · next t Γ1 h1 =>
      split at h <;> simp at h
      next ts' Γ2 h2 =>
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, a, J⟩ := use_ok hD I hl h1
        obtain ⟨vs, b, c, J⟩ := uses_ok hD J (by rw [(use_same h1).1]; exact hl) h2
        exact ⟨v :: vs, by simp [pick, a, b], by simp [c], by simpa using J⟩
    · simp at h
end Ki.Own
