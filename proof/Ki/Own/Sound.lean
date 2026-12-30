import Ki.Own.Leaf
/-!
# A checked program never uses memory that is gone

`checked_safe`: a function of a program that `Prog.check` takes, called with values of its types, is never `stuck` (one thing taken for another) and
never `gone` (a pointer that leads to memory that is there no more: after its region ended, or after it was freed; so nothing is freed twice), after
any number of steps, whatever a world answers that is `Good`; what it does to the world is among the effects it names.
-/
namespace Ki.Own
variable {P : Prog} {ι κ : Type} {K : κ → Option Sl} {m : Mem} {G : Gh} {d : Nat} {xs : List (T × V)} {θ : List Nat} {Γ Δ Γ' : Env} {ρ : List V}

/-! ### What the checker leaves of the variables -/

theorem mask_len : (mask js Γ).length = Γ.length := by simp [mask]
theorem mask_get {i : Nat} : (mask js Γ)[i]? = (Γ[i]?).map fun x => (x.1, if js.contains i then .moved else x.2) := by simp [mask, List.getElem?_mapIdx]
theorem mix_get {Γ Δ : Env} {i : Nat} : (mix js Γ Δ)[i]? = (Γ[i]?).map fun x => (x.1, if js.contains i then x.2 else ((Δ[i]?).map (·.2)).getD .moved) := by simp [mix, List.getElem?_mapIdx]
theorem Same.mix {Γ Δ : Env} (a : Same D keep (mask js Γ) Δ) : Same D keep Γ (mix js Γ Δ) := by
  refine ⟨by simp [Ki.Own.mix], fun i t m h => ?_⟩
  rw [mix_get, h]
  cases hj : js.contains i with
  | true => exact ⟨m, by simp only [Option.map_some, ite_true], .inl rfl⟩
  | false =>
    obtain ⟨m', h1, h2⟩ := a.2 i t m (by rw [mask_get, h]; simp only [Option.map_some, hj]; rfl)
    rw [mask_len] at h2
    exact ⟨m', by rw [h1]; simp, h2⟩

theorem inferLeaf_same (h : inferLeaf P x keep Γ l = some (t, Γ')) : Same P.D keep Γ Γ' := by
  cases l <;> simp only [inferLeaf] at h
  case var => exact use_same h
  case newArr =>
    split at h
    · next h1 =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨⟨_, _⟩, h1, _, _, _, e, _⟩ := h1
      simp only at e; subst e
      split at h
      · simp at h
      · split at h
        · split at h <;> simp at h; rw [← h.2]; exact use_same h1
        · simp at h; rw [← h.2]; exact use_same h1
    · simp at h
  case grow =>
    split at h
    · next h1 =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨⟨_, _⟩, h1, _, _, _, e, _⟩ := h1
      simp only at e; subst e
      split at h <;> simp at h; rw [← h.2]; exact uses_same h1
    · simp at h
  all_goals
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (simp at h; rw [← h.2]; exact .refl)
      | (simp at h; rw [← h.2.2]; exact .refl)
      | (simp at h; rw [← h.2]; exact use_same (by assumption))
      | (simp at h; rw [← h.2.2]; exact use_same (by assumption))
      | (simp at h; rw [← h.2]; exact uses_same (by assumption))
      | (simp at h; rw [← h.2.2]; exact uses_same (by assumption))

theorem Same.set {m m' : Mark} {keep : Nat} (a : Same D keep (x :: Γ.set i (t, m')) Δ) (h : Γ[i]? = some (t, m)) : Same D keep Γ ((Δ.drop 1).set i (t, m)) := by
  have b := Same.tail (A := [x]) a
  refine ⟨by have := b.1; simp at this ⊢; exact this, fun j u n e => ?_⟩
  by_cases hj : i = j
  · subst hj; rw [h] at e; cases e
    refine ⟨m, ?_, .inl rfl⟩
    rw [List.getElem?_set_self]
    have := b.1; simp at this ⊢; have := (List.getElem?_eq_some_iff.1 h).1; omega
  · obtain ⟨n', h1, h2⟩ := b.2 j u n (by rw [List.getElem?_set_ne hj]; exact e)
    exact ⟨n', by rw [List.getElem?_set_ne hj]; exact h1, by simpa using h2⟩

mutual
theorem infer_same {x : At} {keep : Nat} {Γ Γ' : Env} {L : Option (List T)} {R : List T} {F : List String} {t : T} :
    ∀ (e : E), infer P x keep Γ L R F e = some (t, Γ') → keep ≤ Γ.length → Same P.D keep Γ Γ'
  | .leaf l, h, k => by 
    rw [infer] at h; split at h
    · exact inferLeaf_same h
    · simp at h
  | .bind a b, h, k => by
    rw [infer] at h
    split at h
    · next h1 =>
      split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      next h2 =>
        obtain ⟨rfl, rfl⟩ := h
        have a1 := infer_same a h1 k
        exact a1.trans (Same.tail (A := [_]) (infer_same b h2 (by simp; have := a1.1; omega)))
    · simp at h
  | .ite i a b, h, k => by
    rw [infer] at h
    split at h
    · split at h
      · next h1 h2 => split at h <;> simp at h; rw [← h.2]; exact ((infer_same a h1 k).join (infer_same b h2 k)).1
      · simp at h
    · simp at h
  | .loop js b, h, k => by
    rw [infer] at h
    split at h
    · next h1 =>
      split at h
      · split at h <;> simp at h
        next h2 =>
          obtain ⟨rfl, rfl⟩ := h
          have a1 := uses_same h1
          have := Same.tail (infer_same b h2 (by simp))
          rw [fresh_len] at this
          exact a1.trans (this.weaken (by rw [a1.1]; exact k))
      · simp at h
    · simp at h
  | .recur js _, h, k => by
    unfold infer at h
    cases L with
    | none => simp at h
    | some ts =>
      cases e : uses P.D keep Γ js with
      | none => simp [e] at h
      | some p =>
        simp only [e] at h
        split at h
        · cases h; exact .refl
        · simp at h
  | .call f rs js, h, k => by
    rw [infer] at h
    split at h
    · next h1 => split at h <;> simp at h; rw [← h.2]; exact uses_same h1
    · simp at h
  | .callv i rs js, h, k => by
    rw [infer] at h
    split at h
    · next h1 =>
      split at h
      · split at h <;> simp at h; rw [← h.2]; exact uses_same h1
      · simp at h
    · simp at h
  | .sw r i arms e t', h, k => by
    rw [infer] at h
    split at h
    · next h1 =>
      split at h
      · simp at h
      · split at h
        · split at h <;> simp at h
          next h2 =>
            obtain ⟨rfl, rfl⟩ := h
            have a1 := use_same h1
            have k' := a1.1 ▸ k
            exact a1.trans (inferArms_same arms h2 k' (fun u Δ hd => infer_same e hd k')).1
        · simp at h
    · next h1 =>
      split at h
      · split at h
        · split at h <;> simp at h
          next h2 =>
            obtain ⟨rfl, rfl⟩ := h
            have a1 := use_same h1
            have k' := a1.1 ▸ k
            exact a1.trans (inferArms_same arms h2 k' (fun u Δ hd => infer_same e hd k')).1
        · simp at h
      · simp at h
    · simp at h
  | .raise i u _, h, k => by
    rw [infer] at h
    split at h
    · split at h <;> simp at h; rw [← h.2]; exact .refl
    · simp at h
  | .try u a b, h, k => by
    rw [infer] at h
    split at h
    · next h1 =>
      split at h
      · next h2 => split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h; rw [← h.2]; exact Same.tail (A := [_]) (infer_same b h2 (by simp; omega))
      · simp at h
    · simp at h
  | .halt _, h, k => by rw [infer] at h; simp at h; rw [← h.2]; exact .refl
  | .region b, h, k => by
    rw [infer] at h
    split at h
    · split at h
      · next h1 => split at h <;> simp at h; rw [← h.2]; exact infer_same b h1 k
      · simp at h
    · simp at h
  | .split i j b, h, k => by
    rw [infer] at h
    split at h
    · next h1 =>
      split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      next h2 =>
        obtain ⟨rfl, rfl⟩ := h
        have a1 := uses_same h1
        have := Same.tail (infer_same b h2 (by have := a1.1; simp; omega))
        exact a1.trans this
    · simp at h
  | .par js ks zs a b, h, k => by
    rw [infer] at h
    split at h
    · split at h
      · next h1 =>
        dsimp only at h
        split at h
        · next h2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
          have s1 := (infer_same a h1 (by rw [mask_len]; exact k)).mix
          exact s1.trans (infer_same b h2 (by rw [mask_len, s1.1]; exact k)).mix
        · simp at h
      · simp at h
    · simp at h
  | .borrow u i b, h, k => by
    rw [infer] at h
    split at h
    · split at h
      · next h0 =>
        split at h
        · split at h
          · next h1 => split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h; rw [← h.2]; exact (infer_same b h1 (by simp; omega)).set h0
          · simp at h
        · simp at h
      · simp at h
    · simp at h
theorem inferArms_same {x : At} {keep : Nat} {Γ Γ' : Env} {L : Option (List T)} {R : List T} {F : List String} {w : T → T} {t : T} {dd : Option (T × Env)} :
    ∀ (arms : Arms) {vs : List (List T)}, inferArms P x keep Γ L R F w t dd vs arms = some Γ' → keep ≤ Γ.length → (∀ u Δ, dd = some (u, Δ) → Same P.D keep Γ Δ) →
      Same P.D keep Γ Γ' ∧ ∀ (g : Nat) ts, vs[g]? = some ts → ∃ o, arms.get g = some o ∧ match o with
        | some b => ∃ Δ, infer P x keep (fresh (ts.map w) ++ Γ) L R F b = some (t, Δ) ∧ Same P.D keep (fresh (ts.map w) ++ Γ) Δ ∧ Le Γ' (Δ.drop ts.length)
        | none => ∃ Δ, dd = some (t, Δ) ∧ Le Γ' Δ
  | .nil, [], h, _, _ => by unfold inferArms at h; simp at h; rw [← h]; exact ⟨.refl, by simp⟩
  | .nil, _ :: _, h, _, _ => by unfold inferArms at h; simp at h
  | .arm b r, [], h, _, _ => by unfold inferArms at h; simp at h
  | .skip r, [], h, _, _ => by unfold inferArms at h; simp at h
  | .arm b r, ts :: vs, h, k, hd => by
    unfold inferArms at h
    split at h
    · next u Δ Δ' h1 h2 =>
      split at h <;> simp at h
      next e =>
        subst e; subst h
        have s1 := infer_same b h1 (by simp; omega)
        obtain ⟨s2, z⟩ := inferArms_same r h2 k hd
        have s3 := Same.tail s1
        rw [fresh_len, List.length_map] at s3
        obtain ⟨a1, a2, a3⟩ := s3.join s2
        refine ⟨a1, fun g ts' hg => ?_⟩
        cases g with
        | zero => simp at hg; subst hg; exact ⟨some b, rfl, Δ, h1, s1, a2⟩
        | succ g =>
          obtain ⟨o, o1, o2⟩ := z g ts' (by simpa using hg)
          refine ⟨o, o1, ?_⟩
          cases o with
          | some b => obtain ⟨Δ1, b1, b2, b3⟩ := o2; exact ⟨Δ1, b1, b2, a3.trans b3⟩
          | none => obtain ⟨Δ1, b1, b2⟩ := o2; exact ⟨Δ1, b1, a3.trans b2⟩
    · simp at h
  | .skip r, ts :: vs, h, k, hd => by
    unfold inferArms at h
    split at h
    · next u Δ Δ' h1 =>
      split at h <;> simp at h
      next e =>
        subst e; subst h
        obtain ⟨s2, z⟩ := inferArms_same r h1 k hd
        obtain ⟨a1, a2, a3⟩ := (hd _ _ rfl).join s2
        refine ⟨a1, fun g ts' hg => ?_⟩
        cases g with
        | zero => exact ⟨none, rfl, Δ, rfl, a2⟩
        | succ g =>
          obtain ⟨o, o1, o2⟩ := z g ts' (by simpa using hg)
          refine ⟨o, o1, ?_⟩
          cases o with
          | some b => obtain ⟨Δ1, b1, b2, b3⟩ := o2; exact ⟨Δ1, b1, b2, a3.trans b3⟩
          | none => obtain ⟨Δ1, b1, b2⟩ := o2; exact ⟨Δ1, b1, a3.trans b2⟩
    · simp at h
end

theorem hide_full : ∀ {Γ : Env}, hide Γ.length Γ = Γ := by
  intro Γ; apply List.ext_getElem?; intro i; rw [hide_get]
  cases h : Γ[i]? with
  | none => rfl
  | some x => have : ¬ (Γ.length + i < Γ.length) := by omega
              simp [this]
theorem Same.full (a : Same D Γ.length Γ Δ) : Le Γ Δ := by
  have := a.hide_le; rwa [hide_full] at this

/-! ### Values taken apart, and small moves of variables -/

/-- The parts of a value, each beside. -/
theorem Inv.parts {R : ι → Option Sl} (I : Inv P d (Fr ((.data k rs, .data g vs) :: xs) R) m G) (hp : P.D.parts k rs g = some ts) (hl : vs.length = ts.length) :
    Inv P d (Fr (ts.zip vs) R) m G := by
  obtain ⟨g', vs', ts', e, h1, h2, he⟩ := (I.at_ty (i := 0) rfl).1.made
  cases e
  rw [hp] at h1; cases h1
  have hu := (I.at_ty (i := 0) rfl).2
  refine I.build (f := fun i π => .var (.inl 0) (.part g i :: π)) ⟨?_, ?_⟩ ?_
  · intro i x π u q a b c e
    obtain ⟨a1, a2⟩ := List.getElem?_zip_eq_some.1 a
    exact ⟨I.at_occ (i := 0) rfl (by simp [T.way, hp, a1, b]) (by simp [V.at, nth_eq, a2, c]) e, .inl trivial⟩
  · intro i x π u q i' x' π' u' q' _ _ _ _ _ _ _ _ _ n e; simp at e; rcases n with n | n
    · exact n e.1
    · exact n e.2
  · intro i x a
    obtain ⟨a1, a2⟩ := List.getElem?_zip_eq_some.1 a
    exact ⟨he i _ _ a2 a1, way_upto (D := P.D) (p := [.part g i]) (by simp [T.way, hp, a1]) hu⟩

/-- References to the parts of a value behind a reference. -/
theorem Inv.split {R : ι → Option Sl} (I : Inv P d (Fr ((.ref b r (.data k rs), .ptr c p) :: xs) R) m G) :
    ∃ g vs ts, look m c p = some (.data g vs) ∧ P.D.parts k rs g = some ts ∧ vs.length = ts.length ∧
      Inv P d (Fr ((ts.map (.ref b r)).zip ((List.range vs.length).map fun i => .ptr c (p ++ [.part g i]))) R) m G := by
  obtain ⟨w, v, lv, _, _, y, hv, way, hvt, ut⟩ := I.leads
  obtain ⟨g, vs, ts, rfl, hp, hl, he⟩ := Has.made hvt
  refine ⟨g, vs, ts, by rw [y, hv], hp, hl, ?_⟩
  have t0 := I.at_ty (i := 0) rfl
  have hr := t0.2; simp [T.upto] at hr
  have hh : G.H c ≤ r ∧ (G.M c).upto r = true := by
    rcases t0.1.refd with ⟨_, _, e, _, _, a, b⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
    exact ⟨a, b⟩
  have get : ∀ {i : Nat} {x : T × V}, ((ts.map (T.ref b r)).zip ((List.range vs.length).map fun i => V.ptr c (p ++ [.part g i])))[i]? = some x →
      ∃ t, ts[i]? = some t ∧ x = (.ref b r t, .ptr c (p ++ [.part g i])) := by
    intro i x e
    obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 e
    simp only [List.getElem?_map, Option.map_eq_some_iff] at a b
    obtain ⟨t, a1, a2⟩ := a
    obtain ⟨j, b1, b2⟩ := b
    have := (List.getElem?_eq_some_iff.1 b1); simp at this; obtain ⟨_, rfl⟩ := this
    exact ⟨t, a1, by rw [Prod.ext_iff]; exact ⟨a2.symm, b2.symm⟩⟩
  have o0 : Occ P (Fr ((.ref b r (.data k rs), .ptr c p) :: xs) R) m G (.var (.inl 0) []) (.ptr c p) (.ref b r (.data k rs)) none :=
    .first (x := (.ref b r (.data k rs), .ptr c p)) (π := []) rfl rfl rfl
  have key : ∀ l q u k', Occ P (Fr ((ts.map (T.ref b r)).zip ((List.range vs.length).map fun i => V.ptr c (p ++ [.part g i]))) R) m G l q u k' →
      (∃ i t, l = .var (.inl i) [] ∧ ts[i]? = some t ∧ q = .ptr c (p ++ [.part g i]) ∧ u = .ref b r t ∧ k' = none) ∨
      ((∀ (i : Nat) π, l ≠ .var (.inl i) π) ∧ Occ P (Fr ((.ref b r (.data k rs), .ptr c p) :: xs) R) m G l q u k') := by
    intro l q u k' o
    cases o with
    | @var i π _ _ _ s a a1 c1 e z =>
      cases i with
      | inl i =>
        obtain ⟨x, hx, rfl⟩ := sl_some a
        obtain ⟨t, h1, rfl⟩ := get hx
        obtain ⟨rfl, rfl⟩ := atom rfl a1; cases atom_at c1
        exact .inl ⟨i, t, rfl, h1, rfl, rfl, by simp [z]⟩
      | inr i => exact .inr ⟨by simp, .var (s := s) a a1 c1 e z⟩
    | cell a a1 c1 e => exact .inr ⟨by simp, .cell a a1 c1 e⟩
  have hway : ∀ {i : Nat} {t : T}, ts[i]? = some t → (G.M c).way P.D (p ++ [.part g i]) = some t := by
    intro i t h; rw [way_append _ way]; simp [T.way, hp, h]
  refine I.move (via fun _ _ => .var (.inl 0) []) ?_ I.cel (Nat.le_refl _) ?_ ?_ (fun _ _ _ a b => ⟨a, b⟩) ?_
  · rintro (i | i) s a
    · obtain ⟨x, hx, rfl⟩ := sl_some a
      obtain ⟨t, h1, rfl⟩ := get hx
      exact ⟨.ref lv (hway h1) hh.1 hh.2, by simp [T.upto, hr.1]; exact way_upto (D := P.D) (p := [.part g i]) (by simp [T.way, hp, h1]) ut⟩
    · exact I.ty (.inr i) s a
  · intro l q u k' o
    rcases key _ _ _ _ o with ⟨i, t, rfl, h1, rfl, rfl, rfl⟩ | ⟨n, o⟩
    · exact ⟨_, _, o0, fun c' π e => ⟨e.1, (List.prefix_append _ _).trans e.2⟩, id, Nat.le_refl _, by simp⟩
    · rw [via_ne n]; exact ⟨q, u, o, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  · intro l q u k' l' q' u' k'' o o' n _ M
    rcases key _ _ _ _ o with ⟨i, t, rfl, h1, rfl, rfl, rfl⟩ | ⟨n1, o1⟩ <;> rcases key _ _ _ _ o' with ⟨i', t', rfl, h1', rfl, rfl, rfl⟩ | ⟨n2, o2⟩
    · exfalso
      obtain ⟨c', π, ⟨_, a⟩, _, b⟩ := M
      have := List.prefix_of_prefix_length_le a b (by simp)
      have := List.IsPrefix.eq_of_length this (by simp)
      simp at this; subst this; exact n rfl
    · rw [via_ne n2]; exact fun e => n2 _ _ e.symm
    · rw [via_ne n1]; exact fun e => n1 _ _ e
    · rw [via_ne n1, via_ne n2]; exact n
  · intro l q u k' o
    rcases key _ _ _ _ o with ⟨i, t, rfl, h1, rfl, rfl, rfl⟩ | ⟨_, o⟩
    · have hi : i < vs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h1).1
      simp [Here, y, at_append, hv, V.at, nth_eq, hi]
    · exact I.here _ _ _ _ o

/-- No variables of a function yet. -/
theorem Inv.empty (hD : P.D.Fine) (I : Inv P d (Fr xs K) m G) : Inv P d (Fr xs (Fm θ [] [] K)) m G := by
  refine I.pull hD (fun | .inl i => .inl i | .inr (.inl _) => .inl 0 | .inr (.inr i) => .inr i) ?_ ?_
  · rintro (i | i | i) s e
    · exact e
    · simp [fr] at e
    · exact e
  · rintro (i | i | i) s (j | j | j) s' e e' x <;> first | (simp [fr] at e; done) | (simp [fr] at e'; done) | (simp at x; done) | (left; simpa using x)

/-! ### Regions -/

/-- What is lent in K, is until a region that is there ends. -/
def Marks (d : Nat) (K : κ → Option Sl) : Prop := ∀ i s κ u, K i = some s → s.m = some (κ, u) → κ ≤ d

theorem Marks.fm (h : Marks d K) (hθ : ∀ r ∈ θ, r ≤ d) : Marks d (Fm θ Γ ρ K) := by
  rintro (i | i) s κ u e e'
  · obtain ⟨t, m, v, _, _, c⟩ := fr_some e
    cases m <;> simp [slot] at c <;> subst c <;> simp at e'
    rw [← e'.1]; exact rg_le hθ _
  · exact h i s κ u e e'

/-- What the variables js are, for as long as something runs that may not touch them. -/
def Rest (js : List Nat) (θ : List Nat) (Γ : Env) (ρ : List V) (K : κ → Option Sl) : Nat ⊕ κ → Option Sl :=
  Sum.elim (fun i => if js.contains i then fr θ Γ ρ i else none) K

/-- Some variables are put aside: whatever runs now does so in a state in which they are still all right, and leaves one. By `Inv.sole` nothing it
can write is a place that these lead to. -/
theorem Inv.aside (hD : P.D.Fine) (I : Inv P d (Fm θ Γ ρ K) m G) (js : List Nat) : Inv P d (Fm θ (mask js Γ) ρ (Rest js θ Γ ρ K)) m G := by
  have look : ∀ {i : Nat} {s}, fr θ (mask js Γ) ρ i = some s → js.contains i = false ∧ fr θ Γ ρ i = some s := by
    intro i s e
    obtain ⟨t, m1, v, a, b, c⟩ := fr_some e
    rw [mask_get, Option.map_eq_some_iff] at a
    obtain ⟨⟨t', m'⟩, a, a'⟩ := a
    simp only [Prod.mk.injEq] at a'
    obtain ⟨rfl, rfl⟩ := a'
    cases hj : js.contains i with
    | true => simp only [hj, ite_true, slot] at c; exact absurd c (by simp)
    | false => simp only [hj] at c; exact ⟨rfl, by rw [fr_get a b]; simpa using c⟩
  have rest : ∀ {i : Nat} {s}, Rest js θ Γ ρ K (.inl i) = some s → js.contains i = true ∧ fr θ Γ ρ i = some s := by
    intro i s e
    simp only [Rest, Sum.elim_inl] at e
    split at e
    · next h => exact ⟨h, e⟩
    · simp at e
  refine I.pull hD (fun | .inl i => .inl i | .inr (.inl i) => .inl i | .inr (.inr k) => .inr k) ?_ ?_
  · rintro (i | i | i) s e
    · exact (look e).2
    · exact (rest e).2
    · exact e
  · rintro (i | i | i) s (j | j | j) s' e e' x <;> simp at x <;> subst x
    · exact .inl rfl
    · have := (look e).1; rw [(rest e').1] at this; simp at this
    · have := (look e').1; rw [(rest e).1] at this; simp at this
    · exact .inl rfl
    · exact .inl rfl

/-- ... and taken up again. -/
theorem Inv.back (hD : P.D.Fine) {js : List Nat} (I : Inv P d (Fm θ Δ ρ (Rest js θ Γ ρ K)) m G) (hs : Same P.D keep (mask js Γ) Δ) : Inv P d (Fm θ (mix js Γ Δ) ρ K) m G := by
  refine I.pull hD (fun | .inl i => if js.contains i then .inr (.inl i) else .inl i | .inr k => .inr (.inr k)) ?_ ?_
  · rintro (i | i) s e
    · obtain ⟨t, m1, v, a, b, c⟩ := fr_some e
      rw [mix_get, Option.map_eq_some_iff] at a
      obtain ⟨⟨t', m0⟩, a, a'⟩ := a
      simp only [Prod.mk.injEq] at a'
      obtain ⟨rfl, a'⟩ := a'
      simp only
      split
      · next h => rw [if_pos h] at a'; subst a'; simp only [Sum.elim_inr, Rest, Sum.elim_inl, h, ite_true]; rw [fr_get a b]; exact c
      · next h =>
        rw [if_neg h] at a'
        obtain ⟨m', h1, _⟩ := hs.2 i t' m0 (by rw [mask_get, a]; simp only [Option.map_some]; rw [if_neg h])
        rw [h1] at a'; simp only [Option.map_some, Option.getD_some] at a'; subst a'
        simp only [Sum.elim_inl]; rw [fr_get h1 b]; exact c
    · exact e
  · rintro (i | i) s (j | j) s' _ _ x
    · left; simp only at x; split at x <;> split at x <;> simp at x <;> rw [x]
    · simp only at x; split at x <;> simp at x
    · simp only at x; split at x <;> simp at x
    · simp at x; exact .inl (by rw [x])

theorem Marks.rest (h : Marks d K) (hθ : ∀ r ∈ θ, r ≤ d) : Marks d (Rest js θ Γ ρ K) := by
  rintro (i | i) s κ u e e'
  · simp only [Rest, Sum.elim_inl] at e
    split at e
    · exact h.fm hθ (.inl i) s κ u e e'
    · simp at e
  · exact h i s κ u e e'

/-- Everything in Γ is of the first n regions. -/
def Within (n : Nat) (Γ : Env) : Prop := ∀ (i : Nat) t m, Γ[i]? = some (t, m) → t.upto n = true ∧ ∀ k u, m = .lent k u → k ≤ n
theorem stay_within (h : stay n Γ L = true) : Within n Γ ∧ ∀ ts, L = some ts → ∀ t ∈ ts, t.upto n = true := by
  simp only [stay, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i t m e => ?_, fun ts e => by subst e; exact h.2⟩
  have := h.1 _ (List.mem_of_getElem? e)
  refine ⟨this.1, fun k u e => ?_⟩
  subst e; simpa using this.2
theorem Within.le (h : Within n Γ) (a : Le Δ Γ) : Within n Δ := fun i t m e => by
  obtain ⟨m', h1, h2⟩ := Le.get a e
  obtain ⟨h3, h4⟩ := h i t m' h1
  refine ⟨h3, fun k u e => ?_⟩
  rcases h2 with rfl | rfl
  · exact h4 k u e
  · simp at e

theorem fr_app (h : Within θ.length Γ) : fr (θ ++ [κ']) Γ ρ = fr θ Γ ρ := by
  funext i
  unfold fr
  split
  · next t m v a b =>
    obtain ⟨h1, h2⟩ := h i t m a
    cases m <;> simp only [slot, T.sub_app h1]
    rw [rg_app (h2 _ _ rfl)]
  · rfl

/-- Γb after the region θ.length + 1 ended, where it was Γa before. -/
def Back (n : Nat) (Γa Γb : Env) : Prop := ∀ (i : Nat) t mb, Γb[i]? = some (t, mb) → mb ≠ .moved → ∃ ma, Γa[i]? = some (t, ma) ∧ t.upto n = true ∧
  (ma = mb ∧ (∀ k u, mb = .lent k u → k ≤ n) ∨ (∃ u, ma = .lent (n + 1) u) ∧ mb = .free)
theorem Within.back (h : Within n Γ) : Back n Γ Γ := fun i t mb e _ => ⟨mb, e, (h i t mb e).1, .inl ⟨rfl, (h i t mb e).2⟩⟩
theorem Back.fresh {A : List T} (h : Back n Γ Δ) (a : ∀ t ∈ A, t.upto n = true) : Back n (fresh A ++ Γ) (fresh A ++ Δ) := by
  intro i t mb e n
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left (by rw [fresh_len]; exact hi)] at e ⊢
    refine ⟨mb, e, ?_, ?_⟩
    · rw [fresh_get, Option.map_eq_some_iff] at e; obtain ⟨t', e, e'⟩ := e; cases e'; exact a _ (List.mem_of_getElem? e)
    · rw [fresh_get, Option.map_eq_some_iff] at e; obtain ⟨t', e, e'⟩ := e; cases e'; exact .inl ⟨rfl, by simp⟩
  · rw [List.getElem?_append_right (by rw [fresh_len]; omega)] at e ⊢; exact h _ t mb e n

theorem Inv.leaveFm (hK : Marks d K) (tK : ∀ i s, K i = some s → s.t.upto d = true) (hθ : ∀ r ∈ θ, r ≤ d) (I : Inv P (d + 1) (Fm (θ ++ [d + 1]) Γ ρ K) m G)
    (h : Back θ.length Γ Δ) : Inv P d (Fm θ Δ ρ K) (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
  refine I.leave ?_
  rintro (i | i) s e
  · obtain ⟨t, mb, v, a, b, c⟩ := fr_some e
    obtain ⟨ma, h1, h2, h3⟩ := h i t mb a (by rintro rfl; simp [slot] at c)
    simp only [Sum.elim_inl]; rw [fr_get h1 b]
    rcases h3 with ⟨rfl, h3⟩ | ⟨⟨u, rfl⟩, rfl⟩
    · cases ma <;> simp [slot] at c <;> subst c <;> simp only [slot, T.sub_app h2]
      · exact ⟨_, rfl, rfl, rfl, T.sub_upto hθ _, .inl ⟨rfl, by simp⟩⟩
      · rw [rg_app (h3 _ _ rfl)]
        exact ⟨_, rfl, rfl, rfl, T.sub_upto hθ _, .inl ⟨rfl, by intro κ u e; simp at e; rw [← e.1]; exact rg_le hθ _⟩⟩
    · simp [slot] at c; subst c
      simp only [slot, T.sub_app h2, rg_last]
      exact ⟨_, rfl, rfl, rfl, T.sub_upto hθ _, .inr ⟨⟨_, _, rfl, by omega⟩, by simp⟩⟩
  · exact ⟨s, e, rfl, rfl, tK i s e, .inl ⟨rfl, fun κ u e' => hK i s κ u e e'⟩⟩

theorem Rel.deeper {x : At} (h : Rel x θ d) : Rel { x with n := x.n + 1 } (θ ++ [d + 1]) (d + 1) where
  len := by simp [h.len]
  np := by have := h.np; simp; omega
  le := by intro r hr; simp at hr; rcases hr with hr | rfl
           · have := h.le r hr; omega
           · exact Nat.le_refl _
  ord a b h1 h2 h3 := by
    simp only at h1 h2
    by_cases hb : b = x.n + 1
    · subst hb; rw [← h.len, rg_last]
      refine rg_le (fun r hr => ?_) a
      simp at hr; rcases hr with hr | rfl
      · have := h.le r hr; omega
      · exact Nat.le_refl _
    · rw [rg_app (by rw [h.len]; omega), rg_app (by rw [h.len]; omega)]; exact h.ord a b h1 (by omega) h3
  out a b e := by
    obtain ⟨h1, h2, h3⟩ := h.out a b e
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    rw [rg_app (by rw [h.len]; omega), rg_app (by rw [h.len]; omega)]; exact h3

/-! ### What a program comes to -/

/-- The result is what the checker says, and so is what is left. -/
def Fit (P : Prog) (d : Nat) (θ : List Nat) (ρ : List V) (K : κ → Option Sl) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (t : T) (Γ' : Env)
    (r : Res) (m : Mem) (G : Gh) : Prop := match r with
  | .ok v => Inv P d (Fm θ (fresh [t] ++ Γ') ([v] ++ ρ) K) m G
  | .err u v => u ∈ R ∧ u.upto 0 = true ∧ Inv P d (Fm θ (fresh [u] ++ hide keep Γ) ([v] ++ ρ) K) m G
  | .again vs => ∃ ts, L = some ts ∧ vs.length = ts.length ∧ Inv P d (Fm θ (fresh ts ++ hide keep Γ) (vs ++ ρ) K) m G
  | .stop | .out => True
  | .gone | .stuck => False

def Good (P : Prog) (d : Nat) (θ : List Nat) (ρ : List V) (K : κ → Option Sl) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) (t : T) (Γ' : Env)
    (did : List String) (r : Res × St) : Prop := (∀ e ∈ r.2.did, e ∈ did ∨ e ∈ F) ∧ ∃ G, Fit P d θ ρ K keep Γ L R t Γ' r.1 r.2.mem G

variable {L L' : Option (List T)} {R : List T} {F : List String} {t : T} {keep k' : Nat}

theorem Fit.cut (hD : P.D.Fine) {vs : List V} {Γi : Env} (h : Fit P d θ (vs ++ ρ) K k' Γi L' R t Δ r m G) (a : Le Γ' (Δ.drop vs.length))
    (b : Le (hide keep Γ) ((hide k' Γi).drop vs.length)) (hL : ∀ ts, L' = some ts → L = some ts) : Fit P d θ ρ K keep Γ L R t Γ' r m G := by
  cases r with
  | ok v => exact Inv.cutv (A := [t]) (us := [v]) hD h rfl a
  | err u v => exact ⟨h.1, h.2.1, Inv.cutv (A := [u]) (us := [v]) hD h.2.2 rfl b⟩
  | again us => obtain ⟨ts, h1, h2, h3⟩ := h; exact ⟨ts, hL ts h1, h2, Inv.cutv hD h3 h2 b⟩
  | stop | out => trivial
  | gone | stuck => exact h
theorem Good.cut (hD : P.D.Fine) {vs : List V} {Γi : Env} {did : List String} {r : Res × St} (h : Good P d θ (vs ++ ρ) K k' Γi L' R F t Δ did' r) (e : ∀ e ∈ did', e ∈ did ∨ e ∈ F)
    (a : Le Γ' (Δ.drop vs.length)) (b : Le (hide keep Γ) ((hide k' Γi).drop vs.length)) (hL : ∀ ts, L' = some ts → L = some ts) :
    Good P d θ ρ K keep Γ L R F t Γ' did r := by
  obtain ⟨h1, G, h2⟩ := h
  exact ⟨fun x hx => (h1 x hx).elim (e x) .inr, G, h2.cut hD a b hL⟩

theorem Fit.leave (hK : Marks d K) (tK : ∀ i s, K i = some s → s.t.upto d = true) (hθ : ∀ r ∈ θ, r ≤ d) {Γi : Env}
    (h : Fit P (d + 1) (θ ++ [d + 1]) ρ K keep Γi L R t Δ r m G) (ht : t.upto θ.length = true) (hL : ∀ ts, L = some ts → ∀ t ∈ ts, t.upto θ.length = true)
    (a : Back θ.length Δ Γ') (b : Back θ.length (hide keep Γi) (hide keep Γ)) :
    Fit P d θ ρ K keep Γ L R t Γ' r (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
  cases r with
  | ok v => exact Inv.leaveFm hK tK hθ h (a.fresh (by simpa using ht))
  | err u v => exact ⟨h.1, h.2.1, Inv.leaveFm hK tK hθ h.2.2 (b.fresh (by simpa using T.upto_mono h.2.1 (Nat.zero_le _)))⟩
  | again us => obtain ⟨ts, h1, h2, h3⟩ := h; exact ⟨ts, h1, h2, Inv.leaveFm hK tK hθ h3 (b.fresh (hL ts h1))⟩
  | stop | out => trivial
  | gone | stuck => exact h

/-- What a call comes to. -/
def Called (P : Prog) (d : Nat) (rs : List Nat) (K : κ → Option Sl) (g : Sig) (did : List String) (r : Res × St) : Prop :=
  (∀ e ∈ r.2.did, e ∈ did ∨ e ∈ g.effs) ∧ ∃ G, match r.1 with
    | .ok v => Inv P d (Fr [(g.out.sub rs, v)] K) r.2.mem G
    | .err u v => u ∈ g.errs ∧ u.upto 0 = true ∧ Inv P d (Fr [(u, v)] K) r.2.mem G
    | .stop | .out => True
    | _ => False

theorem Good.stop {did : List String} (h : ∀ e ∈ s.did, e ∈ did ∨ e ∈ F) : Good P d θ ρ K keep Γ L R F t Γ' did (.stop, s) :=
  ⟨h, ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩, trivial⟩
theorem Good.out {did : List String} (h : ∀ e ∈ s.did, e ∈ did ∨ e ∈ F) : Good P d θ ρ K keep Γ L R F t Γ' did (.out, s) :=
  ⟨h, ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩, trivial⟩

theorem subs_sub (ts : List T) (θ rs : List Nat) : (ts.map (T.sub rs)).map (T.sub θ) = ts.map (T.sub (rs.map (rg θ))) := by
  rw [List.map_map]; exact List.map_congr_left fun t _ => T.sub_sub θ rs t

theorem lend_ok {m m' : Mark} (h : lend n u t m = some (t', m')) : ∃ b r0, t.pt = some (b, r0, t') ∧
    (b = true ∧ m = .free ∧ m' = .lent n u ∨ u = false ∧ m' = m ∧ (m = .free → b = false) ∧ m ≠ .moved ∧ ∀ k w, m = .lent k w → w = false) := by
  unfold lend at h
  split at h
  · next v r0 t1 e =>
    split at h
    · next c => simp at h c; obtain ⟨rfl, rfl⟩ := h; exact ⟨v, r0, e, .inl ⟨c.1, c.2, rfl⟩⟩
    · next c =>
      cases m with
      | free => simp at c h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨v, r0, e, .inr ⟨rfl, rfl, fun _ => c, by simp, by simp⟩⟩
      | lent k w => simp at h; obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; exact ⟨v, r0, e, .inr ⟨rfl, rfl, by simp, by simp, by simp⟩⟩
      | moved => simp at h
  · simp at h

theorem Called.good (hD : P.D.Fine) {did : List String} {r : Res × St} {g : Sig} {rs : List Nat} {Γ1 : Env} (h : Called P d (rs.map (rg θ)) (Fm θ Γ1 ρ K) g did r)
    (c : callOk x R F g rs ts = true) (a : Same P.D keep Γ Γ1) : Good P d θ ρ K keep Γ L R F (g.out.sub rs) Γ1 did r := by
  simp only [callOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at c
  obtain ⟨⟨⟨_, c1⟩, c2⟩, _⟩ := c
  obtain ⟨h1, G, h2⟩ := h
  refine ⟨fun e he => (h1 e he).imp id (c2 e), G, ?_⟩
  revert h2
  cases r.1 with
  | ok v => intro h2; exact Inv.push (ts := [g.out.sub rs]) (vs := [v]) hD (by simpa [T.sub_sub] using h2) rfl
  | err u v =>
    intro h2
    refine ⟨c1 u h2.1, h2.2.1, ?_⟩
    have := Inv.push (ts := [u]) (vs := [v]) hD (by simpa [T.sub_zero h2.2.1] using h2.2.2) rfl
    exact Inv.cutv (A := [u]) (us := [v]) (vs := []) hD this rfl a.hide_le
  | stop | out => intro _; trivial
  | gone | stuck | again => intro h; exact h.elim

set_option maxHeartbeats 3200000 in
theorem all_ok {W : World} (hW : W.Good P) (hP : P.check = true) : ∀ n,
    (∀ {κ : Type} (K : κ → Option Sl) x θ d ρ s e keep Γ L R F t Γ' G, infer P x keep Γ L R F e = some (t, Γ') → Rel x θ d → keep ≤ Γ.length → ρ.length = Γ.length →
      Marks d K → Inv P d (Fm θ Γ ρ K) s.mem G → Good P d θ ρ K keep Γ L R F t Γ' s.did (eval P W n d θ ρ s e)) ∧
    (∀ {κ : Type} (K : κ → Option Sl) x θ d ρ s b Γ ts vs R F t Γ' G, infer P x Γ.length (fresh ts ++ Γ) (some ts) R F b = some (t, Γ') → Rel x θ d → ρ.length = Γ.length →
      vs.length = ts.length → Marks d K → Inv P d (Fm θ (fresh ts ++ Γ) (vs ++ ρ) K) s.mem G →
      Good P d θ ρ K Γ.length Γ none R F t (Γ'.drop ts.length) s.did (rounds P W n d θ ρ s vs b)) ∧
    (∀ {κ : Type} (K : κ → Option Sl) d s f rs vs g G, P.fns[f]? = some g → rs.length = g.sig.rn → (∀ r ∈ rs, r ≤ d) → (∀ a b, (a, b) ∈ g.sig.outl → rg rs a ≤ rg rs b) →
      vs.length = g.sig.ps.length → Marks d K → Inv P d (Fr ((g.sig.ps.map (T.sub rs)).zip vs) K) s.mem G → Called P d rs K g.sig s.did (run P W n d s f rs vs)) := by
  have hP' := hP
  simp only [Prog.check, Bool.and_eq_true] at hP'
  have hD : P.D.Fine := Decls.ok_fine hP'.1
  have nothing : ∀ {s : St} {F : List String}, ∀ e ∈ s.did, e ∈ s.did ∨ e ∈ F := fun e h => .inl h
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intros; rw [eval]; exact .out nothing
    · intros; rw [rounds]; exact .out nothing
    · intros; rw [run]; exact ⟨nothing, ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩, trivial⟩
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro κ K x θ d ρ s e keep Γ L R F t Γ' G h hx hk hl hK I
      have uses1 : ∀ {js ts Δ}, uses P.D keep Γ js = some (ts, Δ) → ∃ vs, pick ρ js = some vs ∧ vs.length = ts.length ∧
          Inv P d (Fr ((ts.map (T.sub θ)).zip vs) (Fm θ Δ ρ K)) s.mem G := fun h => by simpa using uses_ok hD I.ops hl h
      have less : ∀ {Δ}, Le Δ Γ → Inv P d (Fm θ Δ ρ K) s.mem G := fun h => I.less hD h
      cases e with
      | leaf l =>
        rw [infer] at h; rw [eval]
        split at h
        · next hf =>
          have := leaf_ok (s := { s with did := l.effs ++ s.did }) (n := n) hW hD hx I hl h
          obtain ⟨h1, G', h2⟩ := this
          simp only [List.all_eq_true, List.contains_iff_mem] at hf
          refine ⟨fun e he => ?_, G', ?_⟩
          · rw [h1] at he; simp at he; exact he.elim (fun h => .inr (hf e h)) .inl
          · revert h2
            cases (leaf P W θ n ρ { s with did := l.effs ++ s.did } l).1 with
            | ok v => intro h2; exact Inv.push (ts := [t]) (vs := [v]) hD h2 rfl
            | stop | out => intro _; trivial
            | _ => intro h; exact h.elim
        · simp at h
      | bind a b =>
        rw [infer] at h; rw [eval]
        split at h
        · next t1 Γ1 h1 =>
          split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          next t2 Γ2 h2 =>
            obtain ⟨rfl, rfl⟩ := h
            have s1 := infer_same a h1 hk
            obtain ⟨g1, G1, g2⟩ := ev K x θ d ρ s a keep Γ none R F t1 Γ1 G h1 hx hk hl hK I
            split
            · next v s' e =>
              rw [e] at g1 g2
              have := ev K x θ d (v :: ρ) s' b keep _ L R F t2 Γ2 G1 h2 hx (by simp [s1.1]; omega) (by simp [s1.1, hl]) hK g2
              refine Good.cut (vs := [v]) hD this g1 .refl ?_ (fun _ h => h)
              have := hide_drop (keep := keep) (Γ := Γ1) (A := [(t1, .free)])
              simp only [List.singleton_append, List.length_singleton] at this
              rw [List.length_singleton, this, s1.hide]; exact .refl
            · next r hr =>
              refine ⟨g1, G1, ?_⟩
              revert g2 hr
              generalize eval P W n d θ ρ s a = r
              obtain ⟨r, s'⟩ := r
              cases r with
              | ok v => intro _ hr; exact absurd rfl (hr v s')
              | err u v => intro g2 _; exact g2
              | again vs => rintro ⟨_, h, _⟩; simp at h
              | stop | out => intro _ _; trivial
              | gone | stuck => intro g2; exact g2.elim
        · simp at h
      | ite i a b =>
        rw [infer] at h; rw [eval]
        split at h
        · next h0 =>
          split at h
          · next t1 Γ1 t2 Γ2 h1 h2 =>
            split at h <;> simp at h
            next e =>
              obtain ⟨rfl, rfl⟩ := h; subst e
              obtain ⟨_, l1, l2⟩ := (infer_same a h1 hk).join (infer_same b h2 hk)
              have hi : i < ρ.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h0).1
              have h3 := I.ty (.inl i) ⟨ρ[i], .bool, none⟩ (by simp only [Sum.elim_inl]; rw [fr_get h0 (List.getElem?_eq_getElem hi)]; rfl)
              obtain ⟨v, hv⟩ := h3.1.bool
              simp only at hv
              rw [List.getElem?_eq_getElem hi, hv]
              cases v
              · exact Good.cut (vs := []) hD (ev K x θ d ρ s b keep Γ L R F t1 Γ2 G h2 hx hk hl hK I) nothing l2 .refl (fun _ h => h)
              · exact Good.cut (vs := []) hD (ev K x θ d ρ s a keep Γ L R F t1 Γ1 G h1 hx hk hl hK I) nothing l1 .refl (fun _ h => h)
          · simp at h
        · simp at h
      | loop js b =>
        rw [infer] at h; rw [eval]
        split at h
        · next ts Γ1 h1 =>
          split at h
          · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
            next t1 Γ2 h2 =>
              obtain ⟨rfl, rfl⟩ := h
              have s1 := uses_same h1
              obtain ⟨vs, p, l, J⟩ := uses1 h1
              simp only [p]
              exact Good.cut (vs := []) hD (ro K x θ d ρ s b Γ1 ts vs R F t1 Γ2 G h2 hx (by rw [hl, s1.1]) l hK (J.push hD l)) nothing .refl
                (by simp only [List.length_nil, List.drop_zero, hide_full]; exact s1.hide_le) (by simp)
          · simp at h
        · simp at h
      | recur js t0 =>
        unfold infer at h; rw [eval]
        cases L with
        | none => simp at h
        | some ts =>
          cases h1 : uses P.D keep Γ js with
          | none => simp [h1] at h
          | some p =>
            obtain ⟨us, Γ1⟩ := p
            simp only [h1] at h
            split at h <;> simp at h
            next e =>
              subst e
              obtain ⟨vs, p, l, J⟩ := uses1 h1
              simp only [p]
              exact ⟨nothing, G, ts, rfl, l, Inv.cutv (vs := []) hD (J.push hD l) l (uses_same h1).hide_le⟩
      | call f rs js =>
        rw [infer] at h; rw [eval]
        split at h
        · next g ts Γ1 h0 h1 =>
          split at h <;> simp at h
          next c =>
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨vs, p, l, J⟩ := uses1 h1
            have c' := c
            simp only [callOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c'
            obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, _⟩, c4⟩ := c'
            simp only [p]
            refine Called.good hD (ru (Fm θ Γ1 ρ K) d s f (rs.map (rg θ)) vs g G h0 (by simp [c1]) ?_ ?_ ?_ (hK.fm hx.le) ?_) c (uses_same h1)
            · intro r hr; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr; exact rg_le hx.le r
            · intro a b e; rw [← rg_rg, ← rg_rg]; exact hx.over (c4 _ e)
            · rw [l, ← c3]; simp
            · rw [← subs_sub, c3]; exact J
        · simp at h
      | callv i rs js =>
        rw [infer] at h; rw [eval]
        split at h
        · next k ts Γ1 h0 h1 =>
          split at h
          · next g h3 =>
            split at h <;> simp at h
            next c =>
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨vs, p, l, J⟩ := uses1 h1
              have c' := c
              simp only [callOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c'
              obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, _⟩, c4⟩ := c'
              have hi : i < ρ.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h0).1
              have h4 := I.ty (.inl i) ⟨ρ[i], .fn k, none⟩ (by simp only [Sum.elim_inl]; rw [fr_get h0 (List.getElem?_eq_getElem hi)]; rfl)
              obtain ⟨f, g', hv, h5, h6⟩ := h4.1.func
              simp only at hv
              rw [h3] at h6; cases h6
              rw [List.getElem?_eq_getElem hi, hv]
              simp only [p]
              refine Called.good hD (ru (Fm θ Γ1 ρ K) d s f (rs.map (rg θ)) vs g' G h5 (by simp [c1]) ?_ ?_ ?_ (hK.fm hx.le) ?_) c (uses_same h1)
              · intro r hr; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr; exact rg_le hx.le r
              · intro a b e; rw [← rg_rg, ← rg_rg]; exact hx.over (c4 _ e)
              · rw [l, ← c3]; simp
              · rw [← subs_sub, c3]; exact J
          · simp at h
        · simp at h
      | sw r i arms e t0 =>
        -- (an arm, or what the arms left out do, once the parts are variables)
        have arm : ∀ {Γ1 : Env} {w : T → T} {vs0 : List (List T)} {g : Nat} {us : List T} {vs : List V} {o : Option E}, Same P.D keep Γ Γ1 →
            inferArms P x keep Γ1 L R F w t0 (infer P x keep Γ1 L R F e) vs0 arms = some Γ' → vs0[g]? = some us → vs.length = us.length →
            Inv P d (Fr (((us.map w).map (T.sub θ)).zip vs) (Fm θ Γ1 ρ K)) s.mem G → arms.get g = some o →
            Good P d θ ρ K keep Γ L R F t0 Γ' s.did (match o with | some b => eval P W n d θ (vs ++ ρ) s b | none => eval P W n d θ ρ s e) := by
          intro Γ1 w vs0 g us vs o s1 h1 h2 l J ho
          have hk1 : keep ≤ Γ1.length := s1.1 ▸ hk
          obtain ⟨o', a1, a2⟩ := (inferArms_same arms h1 hk1 (fun u Δ hd => infer_same e hd hk1)).2 g us h2
          rw [ho] at a1; cases a1
          cases o with
          | some b =>
            obtain ⟨Δ, b1, b2, b3⟩ := a2
            have := ev K x θ d (vs ++ ρ) s b keep _ L R F t0 Δ G b1 hx (by simp; omega) (by simp [fresh_len, l, s1.1, hl]) hK (J.push hD (by simp [l]))
            refine Good.cut hD this nothing (by rw [l]; exact b3) ?_ (fun _ h => h)
            have := hide_drop (keep := keep) (Γ := Γ1) (A := fresh (us.map w))
            rw [fresh_len, List.length_map, ← l] at this
            rw [this, s1.hide]; exact .refl
          | none =>
            obtain ⟨Δ, b1, b2⟩ := a2
            exact Good.cut (vs := []) hD (ev K x θ d ρ s e keep Γ1 L R F t0 Δ G b1 hx hk1 (by rw [hl, s1.1]) hK (Inv.push (ts := []) (vs := []) hD J.drop rfl)) nothing b2
              (by simp only [List.length_nil, List.drop_zero, s1.hide]; exact .refl) (fun _ h => h)
        have find : ∀ {k rs g ts vs0}, P.D.datas[k]? = some vs0 → P.D.parts k rs g = some ts → ∃ us, vs0.toList[g]? = some us ∧ ts = us.map (T.sub rs) := by
          intro k rs g ts vs0 a b
          simp only [Decls.parts, a, Option.bind_some, Option.map_eq_some_iff] at b
          obtain ⟨us, b1, b2⟩ := b
          exact ⟨us, by simpa using b1, b2.symm⟩
        have got : ∀ {Γ1 : Env} {w : T → T} {vs0 : List (List T)} {g : Nat} {us : List T}, keep ≤ Γ1.length →
            inferArms P x keep Γ1 L R F w t0 (infer P x keep Γ1 L R F e) vs0 arms = some Γ' → vs0[g]? = some us → ∃ o, arms.get g = some o := by
          intro Γ1 w vs0 g us hk1 h1 h2
          obtain ⟨o, a, _⟩ := (inferArms_same arms h1 hk1 (fun u Δ hd => infer_same e hd hk1)).2 g us h2
          exact ⟨o, a⟩
        rw [infer] at h
        split at h
        · next k rs Γ1 h1 =>
          split at h
          · simp at h
          · next hr =>
            simp at hr; subst hr
            rw [eval]
            split at h
            · next vs0 h2 =>
              split at h <;> simp at h
              next h3 =>
                obtain ⟨rfl, rfl⟩ := h
                have s1 := use_same h1
                obtain ⟨v, a, J⟩ := use_ok hD I.ops hl h1
                simp only [List.nil_append] at J
                obtain ⟨g, vs, ts, rfl, hp, l, _⟩ := (J.at_ty (i := 0) rfl).1.made
                obtain ⟨us, hu, rfl⟩ := find h2 hp
                obtain ⟨o, ho⟩ := got (s1.1 ▸ hk) h3 hu
                have := arm (vs := vs) s1 h3 hu (by simpa using l) (by rw [subs_sub]; exact J.parts hp l) ho
                simp only [a, ho]
                cases o <;> exact this
            · simp at h
        · next u a k rs Γ1 h1 =>
          split at h
          · next hr =>
            subst hr
            rw [eval]
            split at h
            · next vs0 h2 =>
              split at h <;> simp at h
              next h3 =>
                obtain ⟨rfl, rfl⟩ := h
                have s1 := use_same h1
                obtain ⟨v, a', J⟩ := use_ok hD I.ops hl h1
                simp only [List.nil_append] at J
                rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
                · obtain ⟨g, vs, ts, h4, hp, l, J⟩ := J.split
                  obtain ⟨us, hu, rfl⟩ := find h2 hp
                  obtain ⟨o, ho⟩ := got (s1.1 ▸ hk) h3 hu
                  have := arm (vs := (List.range vs.length).map fun i => .ptr c (p ++ [.part g i])) s1 h3 hu (by simpa using l) (by
                    simpa [List.map_map, Function.comp_def, T.sub, T.sub_sub] using J) ho
                  simp only [a', St.at_look, h4, ho]
                  cases o <;> exact this
                · simp [T.sub] at e
            · simp at h
          · simp at h
        · simp at h
      | raise i u t0 =>
        rw [infer] at h; rw [eval]
        split at h
        · next v Γ1 h1 =>
          split at h <;> simp at h
          next c =>
            obtain ⟨rfl, rfl⟩ := h
            simp at c; obtain ⟨⟨rfl, c1⟩, c2⟩ := c
            obtain ⟨w, a, J⟩ := use_ok hD I.ops hl h1
            simp only [a]
            exact ⟨nothing, G, c1, c2, Inv.cutv (A := [v]) (us := [w]) (vs := []) hD (Inv.push (ts := [v]) (vs := [w]) hD J rfl) rfl (use_same h1).hide_le⟩
        · simp at h
      | «try» u a b =>
        rw [infer] at h; rw [eval]
        split at h
        · next t1 Γ1 h1 =>
          split at h
          · next t2 Γ2 h2 =>
            split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
            next e =>
              obtain ⟨rfl, rfl⟩ := h; subst e
              have s2 := Same.tail (A := [_]) (infer_same b h2 (by simp; omega))
              have s1 := infer_same a h1 (Nat.le_refl _)
              obtain ⟨g1, G1, g2⟩ := ev K x θ d ρ s a Γ.length Γ none (u :: R) F t1 Γ1 G h1 hx (Nat.le_refl _) hl hK I
              split
              · next u' v s' e =>
                rw [e] at g1 g2
                obtain ⟨g3, g4, g5⟩ := g2
                rw [hide_full] at g5
                split
                · next e => 
                  subst e
                  refine Good.cut (vs := [v]) hD (ev K x θ d (v :: ρ) s' b keep _ L R F t1 Γ2 G1 h2 hx (by simp; omega) (by simp [hl]) hK g5) g1 .refl ?_ (fun _ h => h)
                  have := hide_drop (keep := keep) (Γ := Γ) (A := [(u', .free)])
                  simp only [List.singleton_append, List.length_singleton] at this
                  rw [List.length_singleton, this]; exact .refl
                · next e =>
                  exact ⟨g1, G1, by simpa [e] using g3, g4, Inv.cutv (A := [u']) (us := [v]) (vs := []) hD g5 rfl hide_le⟩
              · next r hr =>
                refine ⟨g1, G1, ?_⟩
                revert g2 hr
                generalize eval P W n d θ ρ s a = r
                obtain ⟨r, s'⟩ := r
                cases r with
                | ok v => intro g2 _; exact Inv.cutv (A := [t1]) (us := [v]) (vs := []) hD g2 rfl (s2.le.trans s1.full)
                | err u v => intro _ hr; exact absurd rfl (hr u v s')
                | again vs => rintro ⟨_, h, _⟩; simp at h
                | stop | out => intro _ _; trivial
                | gone | stuck => intro g2; exact g2.elim
          · simp at h
        · simp at h
      | halt t0 => rw [eval]; exact .stop nothing
      | region b =>
        rw [infer] at h; rw [eval]
        split at h
        · next st =>
          obtain ⟨w1, w2⟩ := stay_within st
          split at h
          · next t1 Γ1 h1 =>
            split at h <;> simp at h
            next ut =>
              obtain ⟨rfl, rfl⟩ := h
              rw [← hx.len] at w1 w2 ut
              have s1 := infer_same b h1 hk
              have J : Inv P (d + 1) (Fm (θ ++ [d + 1]) Γ ρ K) s.mem G := by simp only [Fm, fr_app w1]; exact I.enter
              obtain ⟨g1, G1, g2⟩ := ev K _ _ (d + 1) ρ s b keep Γ L R F t1 Γ1 G h1 hx.deeper hk hl (fun i s κ u a b => by have := hK i s κ u a b; omega) J
              exact ⟨g1, _, g2.leave hK (fun i s e => (I.ty (.inr i) s e).2) hx.le ut w2 (w1.le s1.le).back (w1.le hide_le).back⟩
          · simp at h
        · simp at h
      | borrow u i b =>
        rw [infer] at h; rw [eval]
        split at h
        · next st =>
          obtain ⟨w1, w2⟩ := stay_within st
          split at h
          · next t0 m0 h0 =>
            split at h
            · next t' m' hm =>
              split at h
              · next t1 Γ1 h1 =>
                split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
                next ut =>
                  obtain ⟨rfl, rfl⟩ := h
                  rw [← hx.len] at w1 w2 ut
                  have h1' := h1
                  rw [← hx.len] at hm
                  have hi : i < Γ.length := (List.getElem?_eq_some_iff.1 h0).1
                  have hi' : i < ρ.length := by omega
                  obtain ⟨b0, r0, hp, hc⟩ := lend_ok hm
                  have s1 := infer_same b h1 (by simp; omega)
                  have s2 := Same.tail (A := [_]) s1
                  simp only [List.length_singleton] at s2
                  -- (the variable, as it is lent)
                  have hs : ∃ s0, slot θ t0 ρ[i] m0 = some s0 ∧ s0.v = ρ[i] ∧ s0.t = t0.sub θ ∧ ∃ m1, slot (θ ++ [d + 1]) t0 ρ[i] m' = some { s0 with m := m1 } ∧
                      (b0 = true ∧ s0.m = none ∧ m1 = some (d + 1, u) ∨ u = false ∧ m1 = s0.m ∧ (s0.m = none → b0 = false) ∧ ∀ κ w, s0.m = some (κ, w) → w = false) := by
                    have ut0 := (w1 i t0 m0 h0)
                    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, c1, c2, c3⟩
                    · exact ⟨_, rfl, rfl, rfl, some (d + 1, u), by simp [slot, T.sub_app ut0.1, rg_last], .inl ⟨rfl, rfl, rfl⟩⟩
                    · cases m' with
                      | free => exact ⟨_, rfl, rfl, rfl, none, by simp [slot, T.sub_app ut0.1], .inr ⟨rfl, rfl, fun _ => c1 rfl, by simp⟩⟩
                      | lent k w =>
                        exact ⟨_, rfl, rfl, rfl, some (rg θ k, w), by simp [slot, T.sub_app ut0.1, rg_app (ut0.2 k w rfl)], .inr ⟨rfl, rfl, by simp, by
                          intro κ w' e; simp at e; rw [← e.2]; exact c3 k w rfl⟩⟩
                      | moved => exact absurd rfl c2
                  obtain ⟨s0, a1, a2, a3, m1, a4, a5⟩ := hs
                  let S' : Option (Nat ⊕ κ) → Option Sl := fun
                    | none => some ⟨s0.v, .ref u (d + 1) (t'.sub θ), none⟩
                    | some (.inl j) => if j = i then some { s0 with m := m1 } else fr θ Γ ρ j
                    | some (.inr k) => K k
                  have J : Inv P (d + 1) S' s.mem G := I.borrow (i := .inl i) (S' := S') (s := s0) (by simp only [Sum.elim_inl]; rw [fr_get h0 (List.getElem?_eq_getElem hi')]; exact a1)
                    (by rw [a3]; exact pt_sub hp) a5 rfl (by simp [S']) (by
                      rintro (j | j) hj
                      · simp only [S']; rw [if_neg (by simpa using hj)]; rfl
                      · rfl)
                  have ut' := pt_upto hp (w1 i t0 m0 h0).1
                  have J : Inv P (d + 1) (Fm (θ ++ [d + 1]) ((.ref u (x.n + 1) t', .free) :: Γ.set i (t0, m')) (ρ[i] :: ρ) K) s.mem G := by
                    refine J.pull hD (fun | .inl 0 => none | .inl (j + 1) => some (.inl j) | .inr k => some (.inr k)) ?_ ?_
                    · rintro ((_ | j) | k) s e
                      · obtain ⟨_, _, _, a, b, c⟩ := fr_some (θ := θ ++ [d + 1]) (Γ := (.ref u (x.n + 1) t', .free) :: Γ.set i (t0, m')) (ρ := ρ[i] :: ρ) (i := 0) e
                        simp at a b; obtain ⟨rfl, rfl⟩ := a; subst b
                        simp only [slot, Option.some.injEq] at c; subst c
                        simp only [S', a2, T.sub, ← hx.len, rg_last, T.sub_app ut']
                      · obtain ⟨t2, m2, v2, a, b, c⟩ := fr_some e
                        simp only [List.getElem?_cons_succ] at a b
                        simp only [S']
                        split
                        · next hj =>
                          subst hj
                          rw [List.getElem?_set_self hi] at a; cases a
                          rw [List.getElem?_eq_getElem hi'] at b; cases b
                          rw [← a4]; exact c
                        · next hj =>
                          rw [List.getElem?_set_ne (Ne.symm hj)] at a
                          rw [← fr_app w1 (κ' := d + 1), fr_get a b]; exact c
                      · exact e
                    · rintro ((_ | j) | k) s ((_ | j') | k') s' _ _ e <;> simp at e <;> simp [e]
                  obtain ⟨g1, G1, g2⟩ := ev K _ _ (d + 1) (ρ[i] :: ρ) s b keep _ L R F t1 Γ1 G h1 hx.deeper (by simp; omega) (by simp [hl])
                    (fun i s κ u a b => by have := hK i s κ u a b; omega) J
                  rw [List.getElem?_eq_getElem hi']
                  have g2 : Fit P (d + 1) (θ ++ [d + 1]) ρ K keep (Γ.set i (t0, m')) L R t1 (Γ1.drop 1) _ _ G1 := Fit.cut (vs := [ρ[i]]) hD g2 .refl (by
                    have := hide_drop (keep := keep) (Γ := Γ.set i (t0, m')) (A := [(.ref u (x.n + 1) t', .free)])
                    simp only [List.singleton_append, List.length_singleton] at this
                    rw [List.length_singleton, this]; exact .refl) (fun _ h => h)
                  refine ⟨g1, _, g2.leave hK (fun i s e => (I.ty (.inr i) s e).2) hx.le ut w2 ?_ ?_⟩
                  · intro j t2 mb e n
                    have hj1 : j < Γ.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := s2.1; simp at *; omega
                    by_cases hj : i = j
                    · subst hj
                      obtain ⟨m2, b1, b2⟩ := s2.2 i t0 m' (by rw [List.getElem?_set_self hi])
                      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 b1).1] at e; cases e
                      have : m2 = m' := by
                        rcases b2 with b2 | ⟨b2, b3, _⟩
                        · exact b2
                        · subst b2
                          rcases hc with ⟨_, _, c⟩ | ⟨_, c, c1, _⟩
                          · simp at c
                          · have := c1 c.symm; subst this
                            cases t0 <;> simp [T.pt] at hp; simp [T.copy, hp.1] at b3
                      subst this
                      refine ⟨_, b1, (w1 i t0 _ h0).1, ?_⟩
                      rcases hc with ⟨_, c1, c2⟩ | ⟨_, c1, _⟩
                      · exact .inr ⟨⟨u, c2⟩, c1⟩
                      · exact .inl ⟨c1, (w1 i t0 _ h0).2⟩
                    · rw [List.getElem?_set_ne hj] at e
                      have hw : ∃ m2, Γ[j]? = some (t2, m2) ∧ (mb = m2 ∨ mb = .moved) := by
                        obtain ⟨m2, b1, b2⟩ := Le.get s2.le e
                        rw [List.getElem?_set_ne hj] at b1; exact ⟨m2, b1, b2⟩
                      obtain ⟨m2, b1, rfl | b2⟩ := hw
                      · exact ⟨_, e, (w1 j t2 _ b1).1, .inl ⟨rfl, (w1 j t2 _ b1).2⟩⟩
                      · exact absurd b2 n
                  · intro j t2 mb e n
                    rw [hide_get, Option.map_eq_some_iff] at e
                    obtain ⟨⟨t3, m3⟩, e, e'⟩ := e
                    simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl⟩ := e'
                    split at n
                    · exact absurd rfl n
                    · next hk' =>
                      simp only [hk', ite_false]
                      rw [hide_get]
                      by_cases hj : i = j
                      · subst hj
                        rw [h0] at e; cases e
                        rw [List.getElem?_set_self hi]
                        refine ⟨m', by simp [hk'], (w1 i _ _ h0).1, ?_⟩
                        rcases hc with ⟨_, c1, c2⟩ | ⟨_, c1, _⟩
                        · exact .inr ⟨⟨u, c2⟩, c1⟩
                        · exact .inl ⟨c1, (w1 i _ _ h0).2⟩
                      · rw [List.getElem?_set_ne hj, e]
                        exact ⟨m3, by simp [hk'], (w1 j _ _ e).1, .inl ⟨rfl, (w1 j _ _ e).2⟩⟩
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      | split i j b =>
        rw [infer] at h; rw [eval]
        split at h
        · next u r t0 Γ1 h1 =>
          split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          next t1 Γ2 h2 =>
            obtain ⟨rfl, rfl⟩ := h
            have s1 := uses_same h1
            have hk1 : keep ≤ Γ1.length := s1.1 ▸ hk
            obtain ⟨vs, p, l, J⟩ := uses1 h1
            obtain ⟨a, w, a1, a2, rfl⟩ := pick2 p
            obtain ⟨y, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
            obtain ⟨c, o, m, e, hh⟩ := Inv.halves hD (by simpa [T.sub] using J)
            simp only [a1, a2, e]
            split
            · next hm =>
              have := ev K x θ d ([.cut c o y.toNat, .cut c (o + y.toNat) (m - y.toNat)] ++ ρ) s b keep _ L R F t1 Γ2 G h2 hx (by simp; omega) (by simp [fresh, s1.1, hl]) hK
                (Inv.push (ts := [.ref u r (.arr t0), .ref u r (.arr t0)]) hD (by simpa [T.sub] using hh _ hm) rfl)
              refine Good.cut hD this nothing .refl ?_ (fun _ h => h)
              have := hide_drop (keep := keep) (Γ := Γ1) (A := fresh [.ref u r (.arr t0), .ref u r (.arr t0)])
              rw [fresh_len] at this
              simp only [List.length_cons, List.length_nil] at this ⊢
              rw [this, s1.hide]; exact .refl
            · exact .stop nothing
        · simp at h
      | par js ks us a b =>
        rw [infer] at h; rw [eval]
        split at h
        · -- (one branch: what is the other's is put aside, and as it was after)
          have one : ∀ {zs : List Nat} {e : E} {Γ1 Δ : Env} {s : St} {G : Gh}, infer P x keep (mask zs Γ1) none [] F e = some (.unit, Δ) → Γ1.length = Γ.length → Inv P d (Fm θ Γ1 ρ K) s.mem G →
              Good P d θ ρ K keep Γ L R F .unit (mix zs Γ1 Δ) s.did (eval P W n d θ ρ s e) := by
            intro zs e Γ1 Δ s G h1 e1 I
            have l := infer_same e h1 (by rw [mask_len, e1]; exact hk)
            obtain ⟨g1, G1, g2⟩ := ev (Rest zs θ Γ1 ρ K) x θ d ρ s e keep _ none [] F .unit Δ G h1 hx (by rw [mask_len, e1]; exact hk) (by rw [mask_len, hl, e1]) (hK.rest hx.le) (I.aside hD zs)
            refine ⟨g1, G1, ?_⟩
            revert g2
            cases (eval P W n d θ ρ s e).1 with
            | ok v =>
              intro g2
              have hv := (g2.ty (.inl 0) ⟨v, .unit, none⟩ rfl).1
              have J0 : Inv P d (Fm θ Δ ρ (Rest zs θ Γ1 ρ K)) (eval P W n d θ ρ s e).2.mem G1 :=
                Inv.cutv (A := []) (us := []) (vs := [v]) (Δ := fresh [.unit] ++ _) (ρ := ρ) hD g2 rfl .refl
              have B : Inv P d (Fr [(T.unit, v)] (Fm θ (mix zs Γ1 Δ) ρ K)) (eval P W n d θ ρ s e).2.mem G1 := (Inv.back hD J0 l).ops.plain (flat_bare rfl) hv rfl
              exact Inv.push (ts := [.unit]) (vs := [v]) hD B rfl
            | err u v => intro g2; have := g2.1; simp at this
            | again vs => rintro ⟨_, h, _⟩; simp at h
            | stop | out => intro _; trivial
            | gone | stuck => intro g2; exact g2.elim
          split at h
          · next h1 =>
            dsimp only at h
            split at h
            · next h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have l1 := (infer_same a h1 (by rw [mask_len]; exact hk)).mix.1
              obtain ⟨g1, G1, g2⟩ := one h1 rfl I
              split
              · next v s' e =>
                rw [e] at g1 g2
                have J := Inv.cutv (A := []) (us := []) (vs := [v]) (ρ := ρ) (Δ := fresh [.unit] ++ _) hD g2 rfl .refl
                obtain ⟨g3, G2, g4⟩ := one h2 l1 J
                exact ⟨fun e he => (g3 e he).elim (g1 e) .inr, G2, g4⟩
              · next r hr =>
                refine ⟨g1, G1, ?_⟩
                revert g2 hr
                generalize eval P W n d θ ρ s a = r0
                obtain ⟨r1, s1⟩ := r0
                cases r1 with
                | ok v => intro _ hr; exact (hr v s1 rfl).elim
                | err u v => intro g2 _; exact g2
                | again vs => intro g2 _; exact g2
                | stop | out => intro _ _; trivial
                | gone | stuck => intro g2 _; exact g2.elim
            · simp at h
          · simp at h
        · simp at h
    · intro κ K x θ d ρ s b Γ ts vs R F t Γ' G h hx hl hv hK I
      rw [rounds]
      have s1 := infer_same b h (by simp)
      have hd : (hide Γ.length (fresh ts ++ Γ)).drop vs.length = Γ := by rw [hv, ← fresh_len (ts := ts), hide_drop, hide_full]
      obtain ⟨g1, G1, g2⟩ := ev K x θ d (vs ++ ρ) s b Γ.length _ (some ts) R F t Γ' G h hx (by simp) (by simp [fresh_len, hv, hl]) hK I
      split
      · next us s' e =>
        rw [e] at g1 g2
        obtain ⟨ts', e1, g3, g4⟩ := g2
        cases e1
        have := ro K x θ d ρ s' b Γ ts us R F t Γ' G1 h hx hl g3 hK (Inv.cutv hD g4 g3 (by rw [hd]; exact .refl))
        exact Good.cut (vs := []) hD this g1 .refl .refl (fun _ h => h)
      · next r hr =>
        refine ⟨g1, G1, ?_⟩
        revert g2 hr
        generalize eval P W n d θ (vs ++ ρ) s b = r
        obtain ⟨r, s'⟩ := r
        cases r with
        | again us => intro _ hr; exact absurd rfl (hr us s')
        | ok v => intro g2 _; exact Inv.cutv (A := [t]) (us := [v]) hD g2 rfl (by rw [hv]; exact .refl)
        | err u v => intro g2 _; exact ⟨g2.1, g2.2.1, Inv.cutv (A := [u]) (us := [v]) hD g2.2.2 rfl (by rw [hd]; exact hide_le)⟩
        | stop | out => intro _ _; trivial
        | gone | stuck => intro g2; exact g2.elim
    · intro κ K d s f rs vs g G hf hr hle hout hv hK I
      rw [run]
      simp only [hf]
      have hg := hP'.2
      rw [Array.all_eq_true_iff_forall_mem] at hg
      have hg := hg g (Array.mem_of_getElem? hf)
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      split at h3
      · next t Γ1 h4 =>
        simp at h3; obtain ⟨rfl, _⟩ := h3
        have hx : Rel ⟨g.sig.rn, g.sig.rn, g.sig.outl⟩ rs d := ⟨hr, Nat.le_refl _, hle, fun a b h1 h2 _ => by simp at h1 h2; omega, fun a b e => by
          have := List.all_eq_true.1 h2 _ e; simp at this; exact ⟨this.1, this.2, hout a b e⟩⟩
        have J := (I.empty hD).push hD hv
        simp only [List.append_nil] at J
        obtain ⟨g1, G1, g2⟩ := ev K _ rs d vs s g.body 0 _ none g.sig.errs g.sig.effs _ Γ1 G h4 hx (Nat.zero_le _) (by simp [fresh_len, hv]) hK J
        split
        · next us s' e => rw [e] at g2; obtain ⟨_, h, _⟩ := g2; simp at h
        · next r hr =>
          refine ⟨g1, G1, ?_⟩
          revert g2 hr
          generalize eval P W n d rs vs s g.body = r
          obtain ⟨r, s'⟩ := r
          cases r with
          | again us => intro _ hr; exact absurd rfl (hr us s')
          | ok v => intro g2 _; exact Inv.done hD g2
          | err u v => intro g2 _; exact ⟨g2.1, g2.2.1, by have := Inv.done hD g2.2.2; rwa [T.sub_zero g2.2.1] at this⟩
          | stop | out => intro _ _; trivial
          | gone | stuck => intro g2; exact g2.elim
      · simp at h3

/-- See the head of this file. The call is given numbers (and other values with no arrows in them) in an empty memory: so a program begins. -/
theorem checked_safe {W : World} (hP : P.check = true) (hW : W.Good P) (n : Nat) (f : Nat) (g : Fn) (vs : List V)
    (hf : P.fns[f]? = some g) (hr : g.sig.rn = 0) (hl : vs.length = g.sig.ps.length) (ho : ∀ a b, (a, b) ∈ g.sig.outl → a = b)
    (hv : ∀ (i : Nat) t v, g.sig.ps[i]? = some t → vs[i]? = some v → t.flat = true ∧ ∀ G, Has P G v t) :
    (run P W n 0 ⟨[], 0, []⟩ f [] vs).1 ≠ .stuck ∧ (run P W n 0 ⟨[], 0, []⟩ f [] vs).1 ≠ .gone ∧
    ∀ e ∈ (run P W n 0 ⟨[], 0, []⟩ f [] vs).2.did, e ∈ g.sig.effs := by
  let G : Gh := ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩
  let K : Empty → Option Sl := fun _ => none
  have fl : ∀ {t : T}, t.flat = true → t.sub [] = t := by intro t h; cases t <;> first | rfl | simp [T.flat] at h
  have get : ∀ {i : Nat} {x : T × V}, ((g.sig.ps.map (T.sub [])).zip vs)[i]? = some x → x.1.flat = true ∧ Has P G x.2 x.1 := by
    intro i x e
    obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 e
    rw [List.getElem?_map, Option.map_eq_some_iff] at a
    obtain ⟨t, a, e⟩ := a
    obtain ⟨h1, h2⟩ := hv i t x.2 a b
    rw [fl h1] at e; subst e; exact ⟨h1, h2 G⟩
  have no : ∀ l p t k, ¬ Occ P (Fr ((g.sig.ps.map (T.sub [])).zip vs) K) [] G l p t k := by
    intro l p t k o
    cases o with
    | @var i π _ _ _ s a b _ e _ =>
      cases i with
      | inl i => obtain ⟨x, hx, rfl⟩ := sl_some a; simp [flat_way (get hx).1 b] at e
      | inr i => cases i
    | cell a => exact a
  have I : Inv P 0 (Fr ((g.sig.ps.map (T.sub [])).zip vs) K) [] G := {
    ty := by
      rintro (i | i) s a
      · obtain ⟨x, hx, rfl⟩ := sl_some a
        obtain ⟨h1, h2⟩ := get hx
        exact ⟨h2, by revert h1; cases x.1 <;> simp [T.flat, T.upto]⟩
      · cases i
    cel := fun _ h => h.elim
    al := fun _ _ _ _ _ _ _ _ o => (no _ _ _ _ o).elim
    cov := fun _ _ _ _ _ _ _ _ _ h => h.elim
    here := fun _ _ _ _ o => (no _ _ _ _ o).elim
    lk := fun _ _ _ _ _ o => (no _ _ _ _ o).elim }
  obtain ⟨h1, _, h2⟩ := (all_ok hW hP n).2.2 K 0 ⟨[], 0, []⟩ f [] vs g G hf (by simp [hr]) (by simp) (fun a b e => by rw [ho a b e]; exact Nat.le_refl _) hl
    (fun i => i.elim) I
  refine ⟨fun e => by rw [e] at h2; exact h2, fun e => by rw [e] at h2; exact h2, fun e he => ?_⟩
  simpa using h1 e he

/-- There is a world that is good: one that always ends the program. So the theorem speaks of something. -/
theorem world_there : ∃ W : World, W.Good P := ⟨fun _ _ _ _ _ => none, by intro _ _ _ _ _ _ _ _ _ _ h; simp at h⟩
end Ki.Own
