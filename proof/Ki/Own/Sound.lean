import Ki.Own.Share
/-!
# A checked program never uses memory that is gone

`checked_safe`: a function of a program that `Prog.check` takes, called with values of its types, is never `stuck` (one thing taken for another) and
never `gone` (a pointer that leads to memory that is there no more: after its region ended, or after it was freed; so nothing is freed twice), after
any number of steps, whatever a world answers that is `Good`; what it does to the world is among the effects it names.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {ι κ : Type} {K : κ → Option Sl} {m : Mem} {G : Gh} {d : Nat} {xs : List (T × V)} {θ : List Nat} {Γ Δ Γ' : Env} {ρ : List V}
variable [Fz]

/-! ### What the checker leaves of the variables -/

theorem seen_len : (seen D n js zs Γ).length = Γ.length := by simp [seen]
theorem kept_len : (kept D n js zs Γ).length = Γ.length := by simp [kept]
theorem after_len : (after D js zs Γ Δ).length = Γ.length := by simp [after]
theorem after_get {Γ Δ : Env} {i : Nat} : (after D js zs Γ Δ)[i]? = (Γ[i]?).map fun x => (x.1, if held D js zs i x.1 then x.2 else ((Δ[i]?).map (·.2)).getD .moved) := by
  simp [after, List.getElem?_mapIdx]
/-- What a branch has of its own is as it was. -/
theorem seen_own {Γ : Env} {m : Mark} (h : Γ[i]? = some (t, m)) (e : held D js zs i t = false) : (seen D n js zs Γ)[i]? = some (t, m) := by
  simp only [held, Bool.or_eq_false_iff] at e
  simp only [seen, List.getElem?_mapIdx, h, Option.map_some, e.1, e.2]; rfl
theorem seen_held {Γ : Env} {m : Mark} (h : Γ[i]? = some (t, m)) (e : held D js zs i t = true) :
    (∃ t', (seen D n js zs Γ)[i]? = some (t', .moved)) ∨
    ∃ b r u, js.contains i = false ∧ t.copy D = false ∧ t.pt = some (b, r, u) ∧ (m = .free ∨ ∃ κ, m = .lent κ false) ∧ (seen D n js zs Γ)[i]? = some (.ref false (n + 1) u, .free) := by
  simp only [seen, List.getElem?_mapIdx, h, Option.map_some]
  cases hj : js.contains i with
  | true => exact .inl ⟨t, by simp⟩
  | false =>
    have e2 : (zs.contains i && !t.copy D) = true := by simp only [held, hj, Bool.false_or] at e; exact e
    simp only [Bool.false_eq_true, ite_false, e2, ite_true]
    split
    · next hp => exact .inr ⟨_, _, _, by simp, by simp at e2; exact e2.2, hp, .inl rfl, rfl⟩
    · next hp => exact .inr ⟨_, _, _, by simp, by simp at e2; exact e2.2, hp, .inr ⟨_, rfl⟩, rfl⟩
    · exact .inl ⟨_, rfl⟩
theorem kept_get {Γ : Env} {m : Mark} (h : Γ[i]? = some (t, m)) : ∃ m', (kept D n js zs Γ)[i]? = some (t, m') ∧
    (held D js zs i t = true ∧ (m' = m ∨ m = .free ∧ js.contains i = false ∧ t.copy D = false ∧ t.pt.isSome = true ∧ m' = .lent (n + 1) false) ∨ held D js zs i t = false ∧ m' = .moved) ∧
    (js.contains i = false → m = .free → t.pt.isSome = true → m' ≠ .free) := by
  simp only [kept, List.getElem?_mapIdx, h, Option.map_some, held]
  cases hj : js.contains i with
  | true => exact ⟨m, by simp, .inl ⟨by simp, .inl rfl⟩, by simp⟩
  | false =>
    cases e2 : (zs.contains i && !t.copy D) with
    | false => exact ⟨.moved, by simp, .inr ⟨by simp, rfl⟩, by simp⟩
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true]
      split
      · next hp => exact ⟨_, rfl, .inl ⟨by simp, .inr ⟨rfl, by simp, by simp at e2; exact e2.2, by simp [hp], rfl⟩⟩, by simp⟩
      · next hp => exact ⟨_, rfl, .inl ⟨by simp, .inl rfl⟩, by
          intros
          cases hq : t.pt with
          | none => simp_all
          | some x => intro e; exact hp x hq e⟩
theorem Same.after {Γ Δ : Env} (a : Same D keep (seen D n js zs Γ) Δ) : Same D keep Γ (after D js zs Γ Δ) := by
  refine ⟨after_len, fun i t m h => ?_⟩
  rw [after_get, h]
  cases hj : held D js zs i t with
  | true => exact ⟨m, by simp [hj], .inl rfl⟩
  | false =>
    obtain ⟨m', h1, h2⟩ := a.2 i t m (seen_own h hj)
    rw [seen_len] at h2
    exact ⟨m', by simp [hj, h1], h2⟩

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
  case renew =>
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

omit [Fz] in
theorem arm_get {D : Decls} {k : Nat} {vs0 : Array (List T)} {g n : Nat} {us : List T} {arms : Arms} (h : D.datas[k]? = some vs0) (hu : vs0.toList[g]? = some us) (l : n = us.length) :
    D.arm k arms g n = arms.get g := by
  have : vs0[g]? = some us := by simpa using hu
  simp [Decls.arm, h, this, l]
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
  | .sw r kk i arms e t', h, k => by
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
        split at h
        · next h2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
          have s1 := (infer_same a h1 (by rw [seen_len]; exact k)).after
          exact s1.trans (infer_same b h2 (by rw [seen_len, s1.1]; exact k)).after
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
  refine I.move (via fun _ _ => .var (.inl 0) []) ?_ I.cel (Nat.le_refl _) ?_ ?_ (fun _ _ _ a b => ⟨a, b⟩) ?_ (fun _ _ _ h => ⟨h, rfl, rfl, rfl⟩) ?_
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
  · intro l q u k' c1 π1 o _ E _
    rcases key _ _ _ _ o with ⟨i, t, rfl, h1, rfl, rfl, rfl⟩ | ⟨n, o⟩
    · simp [via] at E
    · rw [via_ne n] at E; exact E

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

theorem Inv.leaveFm (hK : Marks d K) (tK : ∀ i s, K i = some s → s.t.upto d = true) (hθ : ∀ r ∈ θ, r ≤ d) (hz : Fz.d0 ≤ d) (I : Inv P (d + 1) (Fm (θ ++ [d + 1]) Γ ρ K) m G)
    (h : Back θ.length Γ Δ) : Inv P d (Fm θ Δ ρ K) (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
  refine I.leave hz ?_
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

/-! ### The two sides of a `par` -/

/-- Is variable i of Γ kept from the branch? -/
def heldAt (D : Decls) (js zs : List Nat) (Γ : Env) (i : Nat) : Bool := match Γ[i]? with | some (t, _) => held D js zs i t | none => false
theorem heldAt_get {Γ : Env} {m : Mark} (h : Γ[i]? = some (t, m)) : heldAt D js zs Γ i = held D js zs i t := by simp [heldAt, h]

/-- What is kept while a branch runs. -/
abbrev Aside (D : Decls) (d : Nat) (js zs : List Nat) (θ : List Nat) (Γ : Env) (ρ : List V) (K : κ → Option Sl) : Nat ⊕ κ → Option Sl :=
  Sum.elim (fr (θ ++ [d + 1]) (kept D θ.length js zs Γ) ρ) K

theorem slot_app {m : Mark} (h : t.upto θ.length = true) (h' : ∀ k u, m = .lent k u → k ≤ θ.length) : slot (θ ++ [κ']) t v m = slot θ t v m := by
  cases m <;> simp only [slot, T.sub_app h]
  rw [rg_app (h' _ _ rfl)]

/-- Into a branch: it has what is its own, and what both read lent to it for as long as it runs. -/
theorem Inv.part (I : Inv P d (Fm θ Γ ρ K) m G) (w : Within θ.length Γ) (js zs : List Nat) :
    Inv P (d + 1) (Fm (θ ++ [d + 1]) (seen P.D θ.length js zs Γ) ρ (Aside P.D d js zs θ Γ ρ K)) m G := by
  have back : ∀ {i : Nat} {x : T × Mark}, i < Γ.length → ∃ t m1, Γ[i]? = some (t, m1) := fun h => ⟨_, _, List.getElem?_eq_getElem h⟩
  refine I.share (S := Fm θ Γ ρ K) (fun i => heldAt P.D js zs Γ i = true) ?_ ?_ ?_
  · intro i s' e
    obtain ⟨t1, m1, v, a, b, c⟩ := fr_some e
    have hi : i < Γ.length := by have := (List.getElem?_eq_some_iff.1 a).1; rwa [seen_len] at this
    obtain ⟨⟨t0, m0⟩, h0⟩ : ∃ x, Γ[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [Sum.elim_inl, fr_get h0 b, heldAt_get h0]
    cases hh : held P.D js zs i t0 with
    | false =>
      rw [seen_own h0 hh] at a; cases a
      rw [slot_app (w i _ _ h0).1 (w i _ _ h0).2] at c
      exact ⟨s', c, .inl ⟨by simp, rfl⟩⟩
    | true =>
      rcases seen_held (n := θ.length) h0 hh with ⟨t', h1⟩ | ⟨b1, r, u, _, _, h3, h4, h5⟩
      · rw [h1] at a; cases a; simp [slot] at c
      · rw [h5] at a; cases a
        simp only [slot, Option.some.injEq] at c; subst c
        have hu : u.upto θ.length = true := pt_upto h3 (w i _ _ h0).1
        rcases h4 with rfl | ⟨κ1, rfl⟩
        · exact ⟨_, rfl, .inr ⟨rfl, b1, _, _, pt_sub h3, .inl rfl, by simp only [T.sub, rg_last, T.sub_app hu]⟩⟩
        · exact ⟨_, rfl, .inr ⟨rfl, b1, _, _, pt_sub h3, .inr ⟨_, rfl⟩, by simp only [T.sub, rg_last, T.sub_app hu]⟩⟩
  · intro i s' e
    obtain ⟨t1, m1, v, a, b, c⟩ := fr_some e
    have hi : i < Γ.length := by have := (List.getElem?_eq_some_iff.1 a).1; rwa [kept_len] at this
    obtain ⟨⟨t0, m0⟩, h0⟩ : ∃ x, Γ[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    simp only [Sum.elim_inl, fr_get h0 b, heldAt_get h0]
    obtain ⟨m', h1, h2, _⟩ := kept_get (D := P.D) (n := θ.length) (js := js) (zs := zs) h0
    rw [h1] at a; cases a
    rcases h2 with ⟨hh, rfl | ⟨rfl, _, hc, hp, rfl⟩⟩ | ⟨_, rfl⟩
    · rw [slot_app (w i _ _ h0).1 (w i _ _ h0).2] at c
      exact ⟨s', c, hh, .inl rfl⟩
    · simp only [slot, Option.some.injEq, T.sub_app (w i _ _ h0).1, rg_last] at c; subst c
      obtain ⟨⟨b1, r, u⟩, hp⟩ := Option.isSome_iff_exists.1 hp
      refine ⟨_, rfl, hh, .inr ⟨rfl, ?_, by simp [pt_sub hp], rfl⟩⟩
      cases t1 <;> simp_all [T.uq, T.pt, T.copy, T.sub]
    · simp [slot] at c
  · intro i s1 s2 e1 e2
    obtain ⟨t1, m1, v, a, b, c⟩ := fr_some e1
    obtain ⟨t2, m2, v', a', b', c'⟩ := fr_some e2
    have hi : i < Γ.length := by have := (List.getElem?_eq_some_iff.1 a).1; rwa [seen_len] at this
    obtain ⟨⟨t0, m0⟩, h0⟩ : ∃ x, Γ[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨m', h1, h2, h3⟩ := kept_get (D := P.D) (n := θ.length) (js := js) (zs := zs) h0
    rw [h1] at a'; cases a'
    cases m2 with
    | moved => simp [slot] at c'
    | lent => simp only [slot, Option.some.injEq] at c'; subst c'; simp
    | free =>
      exfalso
      rcases h2 with ⟨hh, h2⟩ | ⟨_, h2⟩
      · rcases seen_held (n := θ.length) h0 hh with ⟨t', h4⟩ | ⟨b1, r, u, h4, _, h5, h6, _⟩
        · rw [h4] at a; cases a; simp [slot] at c
        · rcases h2 with rfl | ⟨_, _, _, _, h2⟩
          · exact h3 h4 rfl (by simp [h5]) rfl
          · simp at h2
      · simp at h2

/-- ... and out of it: all is again as it was, but for what the branch took of its own. -/
theorem Inv.join (hD : P.D.Fine) (I : Inv P (d + 1) (Fm (θ ++ [d + 1]) Δ ρ (Aside P.D d js zs θ Γ ρ K)) m G) (hz : Fz.d0 ≤ d) (w : Within θ.length Γ)
    (hs : Same P.D keep (seen P.D θ.length js zs Γ) Δ) (hθ : ∀ r ∈ θ, r ≤ d) (hK : Marks d K) (tK : ∀ i s, K i = some s → s.t.upto d = true) :
    Inv P d (Fm θ (after P.D js zs Γ Δ) ρ K) (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
  have J : Inv P d (Sum.elim (fun i => if heldAt P.D js zs Γ i then none else fr θ (after P.D js zs Γ Δ) ρ i)
      (Sum.elim (fun i => if heldAt P.D js zs Γ i then fr θ (after P.D js zs Γ Δ) ρ i else none) K))
      (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
    refine I.leave hz ?_
    have get : ∀ {i : Nat} {s}, fr θ (after P.D js zs Γ Δ) ρ i = some s → ∃ t m0 m1 v, Γ[i]? = some (t, m0) ∧ ρ[i]? = some v ∧
        m1 = (if held P.D js zs i t then m0 else ((Δ[i]?).map (·.2)).getD .moved) ∧ slot θ t v m1 = some s := by
      intro i s e
      obtain ⟨t, m1, v, a, b, c⟩ := fr_some e
      rw [after_get, Option.map_eq_some_iff] at a
      obtain ⟨⟨t0, m0⟩, a, a'⟩ := a
      simp only [Prod.mk.injEq] at a'
      obtain ⟨rfl, rfl⟩ := a'
      exact ⟨_, _, _, _, a, b, rfl, c⟩
    have same : ∀ {t : T} {m1 : Mark} {v s'}, t.upto θ.length = true → (∀ k u, m1 = .lent k u → k ≤ θ.length) → slot θ t v m1 = some s' →
        ∃ s, slot (θ ++ [d + 1]) t v m1 = some s ∧ s'.v = s.v ∧ s'.t = s.t ∧ s.t.upto d = true ∧
          (s'.m = s.m ∧ (∀ κ u, s.m = some (κ, u) → κ ≤ d) ∨ (∃ κ u, s.m = some (κ, u) ∧ d < κ) ∧ s'.m = none) := by
      intro t m1 v s' a b c
      rw [slot_app a b]
      refine ⟨s', c, rfl, rfl, ?_, .inl ⟨rfl, ?_⟩⟩
      · cases m1 <;> simp [slot] at c <;> subst c <;> exact T.sub_upto hθ _
      · intro κ u e
        cases m1 <;> simp [slot] at c <;> subst c <;> simp at e
        rw [← e.1]; exact rg_le hθ _
    rintro (i | i | i) s' e
    · simp only [Sum.elim_inl] at e
      split at e
      · simp at e
      · next hh =>
        obtain ⟨t, m0, m1, v, a, b, e1, c⟩ := get e
        rw [heldAt_get a] at hh
        obtain ⟨m2, h1, h2⟩ := hs.2 i t m0 (seen_own a (by simpa using hh))
        rw [if_neg hh, h1] at e1; simp only [Option.map_some, Option.getD_some] at e1; subst e1
        simp only [Sum.elim_inl, fr_get h1 b]
        refine same (w i _ _ a).1 ?_ c
        rintro k u rfl
        rcases h2 with h2 | ⟨_, _, h2, _⟩
        · exact (w i _ _ a).2 k u h2.symm
        · exact Mark.noConfusion h2
    · simp only [Sum.elim_inr, Sum.elim_inl] at e
      split at e
      · next hh =>
        obtain ⟨t, m0, m1, v, a, b, e1, c⟩ := get e
        rw [heldAt_get a] at hh
        rw [if_pos hh] at e1; subst e1
        obtain ⟨m', h1, h2, _⟩ := kept_get (D := P.D) (n := θ.length) (js := js) (zs := zs) a
        simp only [Sum.elim_inr, Sum.elim_inl, fr_get h1 b]
        rcases h2 with ⟨_, rfl | ⟨rfl, _, _, _, rfl⟩⟩ | ⟨h2, _⟩
        · exact same (w i _ _ a).1 (w i _ _ a).2 c
        · simp only [slot, Option.some.injEq] at c; subst c
          simp only [slot, T.sub_app (w i _ _ a).1, rg_last]
          exact ⟨_, rfl, rfl, rfl, T.sub_upto hθ _, .inr ⟨⟨_, _, rfl, by omega⟩, by simp⟩⟩
        · rw [h2] at hh; simp at hh
      · simp at e
    · exact ⟨s', e, rfl, rfl, tK i s' e, .inl ⟨rfl, fun κ u e' => hK i s' κ u e e'⟩⟩
  refine J.pull hD (fun | .inl i => if heldAt P.D js zs Γ i then .inr (.inl i) else .inl i | .inr k => .inr (.inr k)) ?_ ?_
  · rintro (i | i) s e
    · simp only
      split
      · next h => simpa [h] using e
      · next h => simpa [h] using e
    · exact e
  · rintro (i | i) s (j | j) s' _ _ x
    · left; simp only at x; split at x <;> split at x <;> simp at x <;> rw [x]
    · simp only at x; split at x <;> simp at x
    · simp only at x; split at x <;> simp at x
    · simp at x; exact .inl (by rw [x])

/-! ### What a program comes to -/

/-- An effect that is named; a state in which all is as it was that is to stay. -/
def Ev.Fine (F : List String) : Ev → Prop | .eff e => e ∈ F | .was m => ∀ c π, Fz.Z c π → look m c π = Fz.M0 c π | _ => True
theorem Ev.Fine.mono {F F' : List String} (h : ∀ x ∈ F, x ∈ F') : ∀ {e : Ev}, e.Fine F → e.Fine F' | .eff _, a => h _ a | .was _, a => a | .own _, _ | .caught _, _ => trivial

/-- The result is what the checker says, and so is what is left. -/
def Fit (P : Prog) (d : Nat) (θ : List Nat) (ρ : List V) (K : κ → Option Sl) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (t : T) (Γ' : Env)
    (r : Res) (m : Mem) (G : Gh) : Prop := match r with
  | .ok v => Inv P d (Fm θ (fresh [t] ++ Γ') ([v] ++ ρ) K) m G
  | .err u v => u ∈ R ∧ u.upto 0 = true ∧ Inv P d (Fm θ (fresh [u] ++ hide keep Γ) ([v] ++ ρ) K) m G
  | .again vs => ∃ ts, L = some ts ∧ vs.length = ts.length ∧ Inv P d (Fm θ (fresh ts ++ hide keep Γ) (vs ++ ρ) K) m G
  | .stop | .out => True
  | .gone | .stuck => False

def Good (P : Prog) (d : Nat) (θ : List Nat) (ρ : List V) (K : κ → Option Sl) (keep : Nat) (Γ : Env) (L : Option (List T)) (R : List T) (F : List String) (t : T) (Γ' : Env)
    (did : List Ev) (r : Res × St) : Prop := (∀ e ∈ r.2.did, e ∈ did ∨ e.Fine F) ∧ ∃ G, Fit P d θ ρ K keep Γ L R t Γ' r.1 r.2.mem G

variable {L L' : Option (List T)} {R : List T} {F : List String} {t : T} {keep k' : Nat}

theorem Fit.cut (hD : P.D.Fine) {vs : List V} {Γi : Env} (h : Fit P d θ (vs ++ ρ) K k' Γi L' R t Δ r m G) (a : Le Γ' (Δ.drop vs.length))
    (b : Le (hide keep Γ) ((hide k' Γi).drop vs.length)) (hL : ∀ ts, L' = some ts → L = some ts) : Fit P d θ ρ K keep Γ L R t Γ' r m G := by
  cases r with
  | ok v => exact Inv.cutv (A := [t]) (us := [v]) hD h rfl a
  | err u v => exact ⟨h.1, h.2.1, Inv.cutv (A := [u]) (us := [v]) hD h.2.2 rfl b⟩
  | again us => obtain ⟨ts, h1, h2, h3⟩ := h; exact ⟨ts, hL ts h1, h2, Inv.cutv hD h3 h2 b⟩
  | stop | out => trivial
  | gone | stuck => exact h
theorem Good.cut (hD : P.D.Fine) {vs : List V} {Γi : Env} {did : List Ev} {r : Res × St} (h : Good P d θ (vs ++ ρ) K k' Γi L' R F t Δ did' r) (e : ∀ e ∈ did', e ∈ did ∨ e.Fine F)
    (a : Le Γ' (Δ.drop vs.length)) (b : Le (hide keep Γ) ((hide k' Γi).drop vs.length)) (hL : ∀ ts, L' = some ts → L = some ts) :
    Good P d θ ρ K keep Γ L R F t Γ' did r := by
  obtain ⟨h1, G, h2⟩ := h
  exact ⟨fun x hx => (h1 x hx).elim (e x) .inr, G, h2.cut hD a b hL⟩

theorem Fit.leave (hK : Marks d K) (tK : ∀ i s, K i = some s → s.t.upto d = true) (hθ : ∀ r ∈ θ, r ≤ d) (hz : Fz.d0 ≤ d) {Γi : Env}
    (h : Fit P (d + 1) (θ ++ [d + 1]) ρ K keep Γi L R t Δ r m G) (ht : t.upto θ.length = true) (hL : ∀ ts, L = some ts → ∀ t ∈ ts, t.upto θ.length = true)
    (a : Back θ.length Δ Γ') (b : Back θ.length (hide keep Γi) (hide keep Γ)) :
    Fit P d θ ρ K keep Γ L R t Γ' r (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
  cases r with
  | ok v => exact Inv.leaveFm hK tK hθ hz h (a.fresh (by simpa using ht))
  | err u v => exact ⟨h.1, h.2.1, Inv.leaveFm hK tK hθ hz h.2.2 (b.fresh (by simpa using T.upto_mono h.2.1 (Nat.zero_le _)))⟩
  | again us => obtain ⟨ts, h1, h2, h3⟩ := h; exact ⟨ts, h1, h2, Inv.leaveFm hK tK hθ hz h3 (b.fresh (hL ts h1))⟩
  | stop | out => trivial
  | gone | stuck => exact h

/-- What a call comes to. -/
def Called (P : Prog) (d : Nat) (rs : List Nat) (K : κ → Option Sl) (g : Sig) (did : List Ev) (r : Res × St) : Prop :=
  (∀ e ∈ r.2.did, e ∈ did ∨ e.Fine g.effs) ∧ ∃ G, match r.1 with
    | .ok v => Inv P d (Fr [(g.out.sub rs, v)] K) r.2.mem G
    | .err u v => u ∈ g.errs ∧ u.upto 0 = true ∧ Inv P d (Fr [(u, v)] K) r.2.mem G
    | .stop | .out => True
    | _ => False

theorem Good.noted {s : St} {S : Nat ⊕ κ → Option Sl} {r : Res × St} (I : Inv P d S s.mem G) (h : Good P d θ ρ K keep Γ L R F t Γ' s.note.did r) : Good P d θ ρ K keep Γ L R F t Γ' s.did r := by
  refine ⟨fun e he => ?_, h.2⟩
  rcases h.1 e he with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · exact .inr fun c π z => (I.fz c π z).2.2.2
    · exact .inl h
  · exact .inr h
theorem Good.stop {did : List Ev} (h : ∀ e ∈ s.did, e ∈ did ∨ e.Fine F) : Good P d θ ρ K keep Γ L R F t Γ' did (.stop, s) :=
  ⟨h, ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩, trivial⟩
theorem Good.out {did : List Ev} (h : ∀ e ∈ s.did, e ∈ did ∨ e.Fine F) : Good P d θ ρ K keep Γ L R F t Γ' did (.out, s) :=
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

/-- What the pointer i leads to is lent to a new variable, in a new region. -/
theorem Inv.borrowed (hD : P.D.Fine) {x : At} {s : St} {i : Nat} {m0 m' : Mark} {t0 t' : T} {u : Bool} (I : Inv P d (Fm θ Γ ρ K) s.mem G) (hx : Rel x θ d) (h0 : Γ[i]? = some (t0, m0))
    (hm : lend (θ.length + 1) u t0 m0 = some (t', m')) (hi' : i < ρ.length) (w1 : Within θ.length Γ) :
    Inv P (d + 1) (Fm (θ ++ [d + 1]) ((.ref u (x.n + 1) t', .free) :: Γ.set i (t0, m')) (ρ[i] :: ρ) K) s.mem G := by
  have hi : i < Γ.length := (List.getElem?_eq_some_iff.1 h0).1
  obtain ⟨b0, r0, hp, hc⟩ := lend_ok hm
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
  exact J

theorem Called.good (hD : P.D.Fine) {did : List Ev} {r : Res × St} {g : Sig} {rs : List Nat} {Γ1 : Env} (h : Called P d (rs.map (rg θ)) (Fm θ Γ1 ρ K) g did r)
    (c : callOk x R F g rs ts = true) (a : Same P.D keep Γ Γ1) : Good P d θ ρ K keep Γ L R F (g.out.sub rs) Γ1 did r := by
  simp only [callOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at c
  obtain ⟨⟨⟨_, c1⟩, c2⟩, _⟩ := c
  obtain ⟨h1, G, h2⟩ := h
  refine ⟨fun e he => (h1 e he).imp id (Ev.Fine.mono c2), G, ?_⟩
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
theorem all_ok {W : World} (hW : W.Good P) (hc : W.Calm P) (hP : P.check = true) : ∀ n,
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
  have nothing : ∀ {s : St} {F : List String}, ∀ e ∈ s.did, e ∈ s.did ∨ e.Fine F := fun e h => .inl h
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
    · intro κ K x θ d ρ s0 e keep Γ L R F t Γ' G h hx hk hl hK I0
      refine Good.noted I0 ?_
      obtain ⟨s, hs, I⟩ : ∃ s, s0.note = s ∧ Inv P d (Fm θ Γ ρ K) s.mem G := ⟨_, rfl, I0⟩
      rw [hs]; clear I0
      have uses1 : ∀ {js ts Δ}, uses P.D keep Γ js = some (ts, Δ) → ∃ vs, pick ρ js = some vs ∧ vs.length = ts.length ∧
          Inv P d (Fr ((ts.map (T.sub θ)).zip vs) (Fm θ Δ ρ K)) s.mem G := fun h => by simpa using uses_ok hD I.ops hl h
      have less : ∀ {Δ}, Le Δ Γ → Inv P d (Fm θ Δ ρ K) s.mem G := fun h => I.less hD h
      cases e with
      | leaf l =>
        rw [infer] at h; rw [eval, hs]
        split at h
        · next hf =>
          have := leaf_ok (s := { s with did := l.notes s.mem.length ++ s.did }) (n := n) hW hc hD hx I hl h
          obtain ⟨h1, G', h2⟩ := this
          simp only [List.all_eq_true, List.contains_iff_mem] at hf
          refine ⟨fun e he => ?_, G', ?_⟩
          · rw [h1] at he
            rcases List.mem_append.1 he with he | he
            · right
              rcases List.mem_append.1 he with he | he
              · split at he <;> simp at he <;> subst he <;> trivial
              · obtain ⟨x, h, rfl⟩ := List.mem_map.1 he; exact hf x h
            · exact .inl he
          · revert h2
            cases (leaf P W θ n ρ { s with did := l.notes s.mem.length ++ s.did } l).1 with
            | ok v => intro h2; exact Inv.push (ts := [t]) (vs := [v]) hD h2 rfl
            | stop | out => intro _; trivial
            | _ => intro h; exact h.elim
        · simp at h
      | bind a b =>
        rw [infer] at h; rw [eval, hs]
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
        rw [infer] at h; rw [eval, hs]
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
        rw [infer] at h; rw [eval, hs]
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
        unfold infer at h; rw [eval, hs]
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
        rw [infer] at h; rw [eval, hs]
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
        rw [infer] at h; rw [eval, hs]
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
      | sw r kk i arms e t0 =>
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
            simp at hr; obtain ⟨rfl, rfl⟩ := hr
            rw [eval, hs]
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
                have ho := (arm_get (n := vs.length) h2 hu (by simpa using l)).trans ho
                simp only [a, ho]
                cases o <;> exact this
            · simp at h
        · next u a k rs Γ1 h1 =>
          split at h
          · next hr =>
            simp at hr; obtain ⟨rfl, rfl⟩ := hr
            rw [eval, hs]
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
                  have ho := (arm_get (n := vs.length) h2 hu (by simpa using l)).trans ho
                  simp only [a', St.at_look, h4, ho]
                  cases o <;> exact this
                · simp [T.sub] at e
            · simp at h
          · simp at h
        · simp at h
      | raise i u t0 =>
        rw [infer] at h; rw [eval, hs]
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
        rw [infer] at h; rw [eval, hs]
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
                  refine Good.cut (vs := [v]) hD (ev K x θ d (v :: ρ) s'.catch b keep _ L R F t1 Γ2 G1 h2 hx (by simp; omega) (by simp [hl]) hK g5) (fun e he => by
                    rcases List.mem_cons.1 he with rfl | he
                    · exact .inr trivial
                    · exact g1 e he) .refl ?_ (fun _ h => h)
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
      | halt t0 => rw [eval, hs]; exact .stop nothing
      | region b =>
        rw [infer] at h; rw [eval, hs]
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
              exact ⟨g1, _, g2.leave hK (fun i s e => (I.ty (.inr i) s e).2) hx.le I.dz ut w2 (w1.le s1.le).back (w1.le hide_le).back⟩
          · simp at h
        · simp at h
      | borrow u i b =>
        rw [infer] at h; rw [eval, hs]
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
                  have J := I.borrowed hD hx h0 hm hi' w1
                  obtain ⟨g1, G1, g2⟩ := ev K _ _ (d + 1) (ρ[i] :: ρ) s b keep _ L R F t1 Γ1 G h1 hx.deeper (by simp; omega) (by simp [hl])
                    (fun i s κ u a b => by have := hK i s κ u a b; omega) J
                  rw [List.getElem?_eq_getElem hi']
                  have g2 : Fit P (d + 1) (θ ++ [d + 1]) ρ K keep (Γ.set i (t0, m')) L R t1 (Γ1.drop 1) _ _ G1 := Fit.cut (vs := [ρ[i]]) hD g2 .refl (by
                    have := hide_drop (keep := keep) (Γ := Γ.set i (t0, m')) (A := [(.ref u (x.n + 1) t', .free)])
                    simp only [List.singleton_append, List.length_singleton] at this
                    rw [List.length_singleton, this]; exact .refl) (fun _ h => h)
                  refine ⟨g1, _, g2.leave hK (fun i s e => (I.ty (.inr i) s e).2) hx.le I.dz ut w2 ?_ ?_⟩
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
        rw [infer] at h; rw [eval, hs]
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
        rw [infer] at h; rw [eval, hs]
        split at h
        · next st =>
          rw [Bool.and_eq_true] at st
          have w0 := (stay_within st.1).1
          rw [← hx.len] at w0
          -- (one branch: what is the other's is kept, what both read is lent to it, and all is as it was after)
          have one : ∀ {js zs : List Nat} {e : E} {Γ1 Δ : Env} {s : St} {G : Gh}, infer P { x with n := x.n + 1 } keep (seen P.D x.n js zs Γ1) none [] F e = some (.unit, Δ) →
              Within θ.length Γ1 → Γ1.length = Γ.length → Inv P d (Fm θ Γ1 ρ K) s.mem G →
              Good P d θ ρ K keep Γ L R F .unit (after P.D js zs Γ1 Δ) s.did (match eval P W n (d + 1) (θ ++ [d + 1]) ρ s e with | (r, s) => (r, s.leave (d + 1))) := by
            intro js zs e Γ1 Δ s G h1 w1 e1 I
            have I2 := I.part w1 js zs
            rw [hx.len] at I2
            have l := infer_same e h1 (by rw [seen_len, e1]; exact hk)
            have hK1 : Marks (d + 1) (Aside P.D d js zs θ Γ1 ρ K) :=
              Marks.fm (fun i s κ u a b => by have := hK i s κ u a b; omega) hx.deeper.le
            obtain ⟨g1, G1, g2⟩ := ev (Aside P.D d js zs θ Γ1 ρ K) _ _ (d + 1) ρ s e keep _ none [] F .unit Δ G h1 hx.deeper (by rw [seen_len, e1]; exact hk)
              (by rw [seen_len, hl, e1]) hK1 I2
            revert g1 g2
            generalize eval P W n (d + 1) (θ ++ [d + 1]) ρ s e = r0
            obtain ⟨r, s2⟩ := r0
            intro g1 g2
            refine ⟨g1, G1.leave d, ?_⟩
            cases r with
            | ok v =>
              have hv := (g2.ty (.inl 0) ⟨v, .unit, none⟩ rfl).1
              have J0 : Inv P (d + 1) (Fm (θ ++ [d + 1]) Δ ρ (Aside P.D d js zs θ Γ1 ρ K)) s2.mem G1 :=
                Inv.cutv (A := []) (us := []) (vs := [v]) (Δ := fresh [.unit] ++ _) (ρ := ρ) hD g2 rfl .refl
              have J1 := Inv.join hD J0 I.dz w1 (by rw [hx.len]; exact l) hx.le hK (fun i s e => (I.ty (.inr i) s e).2)
              have hv' : Has P (G1.leave d) v .unit := by cases hv; constructor
              exact Inv.push (ts := [.unit]) (vs := [v]) hD (J1.ops.plain (flat_bare rfl) hv' rfl) rfl
            | err u v => have := g2.1; simp at this
            | again vs => obtain ⟨_, h, _⟩ := g2; simp at h
            | stop | out => trivial
            | gone | stuck => exact g2.elim
          split at h
          · next Δ h1 =>
            split at h
            · next Δ' h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have l1 := (infer_same a h1 (by rw [seen_len]; exact hk)).after
              obtain ⟨g1, G1, g2⟩ := one h1 w0 rfl I
              split
              · next v s' e =>
                rw [e] at g1 g2
                have J := Inv.cutv (A := []) (us := []) (vs := [v]) (ρ := ρ) (Δ := fresh [.unit] ++ _) hD g2 rfl .refl
                obtain ⟨g3, G2, g4⟩ := one h2 (w0.le l1.le) l1.1 J
                exact ⟨fun e he => (g3 e he).elim (g1 e) .inr, G2, g4⟩
              · next r s' hr e =>
                rw [e] at g1 g2
                refine ⟨g1, G1, ?_⟩
                revert g2
                cases r with
                | ok v => exact (hr v rfl).elim
                | err u v => intro g2; exact g2
                | again vs => intro g2; exact g2
                | stop | out => intro _; trivial
                | gone | stuck => intro g2; exact g2.elim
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
        rw [if_pos (g3.trans hv.symm)]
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
      rw [if_pos hv]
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

omit [Fz] in
/-- A program begins: numbers (and other values with no arrows in them), and an empty memory. -/
theorem Inv.start {ps : List T} {vs : List V} (hv : ∀ (i : Nat) t v, ps[i]? = some t → vs[i]? = some v → t.flat = true ∧ ∀ G, Has P G v t) :
    let _ : Fz := Fz.none
    Inv P 0 (Fr ((ps.map (T.sub [])).zip vs) (fun _ : Empty => none)) [] ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩ := by
  intro _
  let G : Gh := ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩
  let K : Empty → Option Sl := fun _ => none
  have fl : ∀ {t : T}, t.flat = true → t.sub [] = t := by intro t h; cases t <;> first | rfl | simp [T.flat] at h
  have get : ∀ {i : Nat} {x : T × V}, ((ps.map (T.sub [])).zip vs)[i]? = some x → x.1.flat = true ∧ Has P G x.2 x.1 := by
    intro i x e
    obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 e
    rw [List.getElem?_map, Option.map_eq_some_iff] at a
    obtain ⟨t, a, e⟩ := a
    obtain ⟨h1, h2⟩ := hv i t x.2 a b
    rw [fl h1] at e; subst e; exact ⟨h1, h2 G⟩
  have no : ∀ l p t k, ¬ Occ P (Fr ((ps.map (T.sub [])).zip vs) K) [] G l p t k := by
    intro l p t k o
    cases o with
    | @var i π _ _ _ s a b _ e _ =>
      cases i with
      | inl i => obtain ⟨x, hx, rfl⟩ := sl_some a; simp [flat_way (get hx).1 b] at e
      | inr i => cases i
    | cell a => exact a
  have I : Inv P 0 (Fr ((ps.map (T.sub [])).zip vs) K) [] G := {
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
    lk := fun _ _ _ _ _ o => (no _ _ _ _ o).elim
    dz := Nat.le_refl _
    fz := fun _ _ h => False.elim h
    away := fun _ _ _ _ _ _ o => (no _ _ _ _ o).elim }
  exact I

omit [Fz] in
/-- See the head of this file. The call is given numbers (and other values with no arrows in them) in an empty memory: so a program begins. -/
theorem checked_safe {W : World} (hP : P.check = true) (hW : W.Good P) (n : Nat) (f : Nat) (g : Fn) (vs : List V)
    (hf : P.fns[f]? = some g) (hr : g.sig.rn = 0) (hl : vs.length = g.sig.ps.length) (ho : ∀ a b, (a, b) ∈ g.sig.outl → a = b)
    (hv : ∀ (i : Nat) t v, g.sig.ps[i]? = some t → vs[i]? = some v → t.flat = true ∧ ∀ G, Has P G v t) :
    (run P W n 0 ⟨[], 0, []⟩ f [] vs).1 ≠ .stuck ∧ (run P W n 0 ⟨[], 0, []⟩ f [] vs).1 ≠ .gone ∧
    ∀ e, .eff e ∈ (run P W n 0 ⟨[], 0, []⟩ f [] vs).2.did → e ∈ g.sig.effs := by
  let _ : Fz := Fz.none
  have I := Inv.start (P := P) (ps := g.sig.ps) hv
  let G : Gh := ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩
  let K : Empty → Option Sl := fun _ => none
  obtain ⟨h1, _, h2⟩ := (all_ok hW (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h) hP n).2.2 K 0 ⟨[], 0, []⟩ f [] vs g G hf (by simp [hr]) (by simp) (fun a b e => by rw [ho a b e]; exact Nat.le_refl _) hl
    (fun i => i.elim) I
  refine ⟨fun e => by rw [e] at h2; exact h2, fun e => by rw [e] at h2; exact h2, fun e he => ?_⟩
  rcases h1 _ he with h | h
  · simp at h
  · exact h

omit [Fz] in
/-- There is a world that is good: one that always ends the program. So the theorem speaks of something. -/
theorem world_there : ∃ W : World, W.Good P := ⟨fun _ _ _ _ _ => none, by intro _ _ _ _ _ _ _ _ _ _ h; simp at h⟩
end Ki.Own
