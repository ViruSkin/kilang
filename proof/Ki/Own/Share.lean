import Ki.Own.Leaf
/-!
# Several pointers lent at once, to be read

What two branches of a `par` both read is lent to each. `Inv.share`: some of the variables (A) are had by the branch, others (B) are kept;
of one that is lent the branch has a reference, and what is kept is marked until region d + 1 ends.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {κ : Type} {S : Nat ⊕ κ → Option Sl} {A B : Nat → Option Sl} {m : Mem} {G : Gh} {d : Nat}
variable [Fz]

/-- Where it was before. -/
def was : Loc (Nat ⊕ (Nat ⊕ κ)) → Loc (Nat ⊕ κ)
  | .var (.inl i) π => .var (.inl i) π | .var (.inr (.inl i)) π => .var (.inl i) π | .var (.inr (.inr k)) π => .var (.inr k) π | .cell c π => .cell c π

theorem share_key (H : Nat → Prop)
    (ha : ∀ i s', A i = some s' → ∃ s, S (.inl i) = some s ∧ (¬ H i ∧ s' = s ∨ H i ∧ ∃ b r u, s.t.pt = some (b, r, u) ∧ (s.m = none ∨ ∃ κ, s.m = some (κ, false)) ∧
      s' = ⟨s.v, .ref false (d + 1) u, none⟩))
    (hb : ∀ i s', B i = some s' → ∃ s, S (.inl i) = some s ∧ H i ∧ (s' = s ∨ s.m = none ∧ s.t.uq = true ∧ s.t.pt.isSome = true ∧ s' = { s with m := some (d + 1, false) }))
    (hc : ∀ i s1 s2, A i = some s1 → B i = some s2 → s2.m ≠ none) {l : Loc (Nat ⊕ (Nat ⊕ κ))} {p : V} {t : T} {k : Option (Nat × Bool)}
    (o : Occ P (Sum.elim A (Sum.elim B (fun k => S (.inr k)))) m G l p t k) :
    (∃ (i : Nat) (t0 : T) (k0 : Option (Nat × Bool)) (b : Bool) (r : Nat) (u : T), H i ∧ l = .var (.inl i) [] ∧ k = none ∧ t = .ref false (d + 1) u ∧ t0.pt = some (b, r, u) ∧
        (k0 = none ∨ ∃ κ, k0 = some (κ, false)) ∧ Occ P S m G (.var (.inl i) []) p t0 k0) ∨
    (∃ i : Nat, H i ∧ l = .var (.inr (.inl i)) [] ∧ k = some (d + 1, false) ∧ t.uq = true ∧ Occ P S m G (.var (.inl i) []) p t none) ∨
    ((∀ (i : Nat) π, l = .var (.inl i) π → ¬ H i) ∧ (∀ (i : Nat) π, l = .var (.inr (.inl i)) π → H i ∧ (A i ≠ none → t.uq = true → k ≠ none)) ∧ Occ P S m G (was l) p t k) := by
  cases o with
  | @var i π _ _ _ s' a a1 c1 e z =>
    rcases i with i | i | i
    · obtain ⟨s, h1, ⟨h2, rfl⟩ | ⟨h2, b, r, u, h3, h4, rfl⟩⟩ := ha i s' a
      · exact .inr (.inr ⟨by intro j π' e; simp at e; exact e.1 ▸ h2, by simp, .var h1 a1 c1 e z⟩)
      · obtain ⟨rfl, rfl⟩ := atom (t := .ref false (d + 1) u) rfl a1; cases atom_at c1
        exact .inl ⟨i, s.t, s.m, b, r, u, h2, rfl, by simp [z], rfl, h3, h4, .var h1 rfl (by simp [V.at]) (by simp [h3]) (by simp)⟩
    · obtain ⟨s, h1, h2, rfl | ⟨h3, h4, h5, rfl⟩⟩ := hb i s' a
      · refine .inr (.inr ⟨by simp, ?_, .var h1 a1 c1 e z⟩)
        intro j π' e2; simp at e2; obtain ⟨rfl, rfl⟩ := e2
        refine ⟨h2, fun hA hu hk => ?_⟩
        cases hA' : A i with
        | none => exact hA hA'
        | some s1 =>
          obtain ⟨s0, h1', ⟨hn, _⟩ | ⟨_, b, r, u, h3, _, _⟩⟩ := ha i s1 hA'
          · exact hn h2
          · rw [h1] at h1'; cases h1'
            obtain ⟨rfl, _⟩ := atom (t := s'.t) (by simp [h3]) a1
            simp [hk] at z
            exact hc i s1 s' hA' a z.symm
      · obtain ⟨rfl, rfl⟩ := atom (t := s.t) h5 a1; cases atom_at c1
        exact .inr (.inl ⟨i, h2, rfl, by simp [z], h4, .var h1 rfl (by simp [V.at]) h5 (by simp [h3])⟩)
    · exact .inr (.inr ⟨by simp, by simp, .var (S := S) (i := .inr i) a a1 c1 e z⟩)
  | cell a a1 c1 e => exact .inr (.inr ⟨by simp, by simp, .cell a a1 c1 e⟩)

theorem was_ne {H : Nat → Prop} {l l' : Loc (Nat ⊕ (Nat ⊕ κ))} (a : ∀ (i : Nat) π, l = .var (.inl i) π → ¬ H i) (b : ∀ (i : Nat) π, l = .var (.inr (.inl i)) π → H i)
    (a' : ∀ (i : Nat) π, l' = .var (.inl i) π → ¬ H i) (b' : ∀ (i : Nat) π, l' = .var (.inr (.inl i)) π → H i) (n : l ≠ l') : was l ≠ was l' := by
  intro e
  rcases l with ⟨i | i | i, π⟩ | ⟨c, π⟩ <;> rcases l' with ⟨j | j | j, π'⟩ | ⟨c', π'⟩ <;> simp [was] at e <;> try (obtain ⟨rfl, rfl⟩ := e; first | exact n rfl | skip)
  · exact a _ _ rfl (b' _ _ rfl)
  · exact a' _ _ rfl (b _ _ rfl)

theorem Inv.share (I : Inv P d S m G) (H : Nat → Prop)
    (ha : ∀ i s', A i = some s' → ∃ s, S (.inl i) = some s ∧ (¬ H i ∧ s' = s ∨ H i ∧ ∃ b r u, s.t.pt = some (b, r, u) ∧ (s.m = none ∨ ∃ κ, s.m = some (κ, false)) ∧
      s' = ⟨s.v, .ref false (d + 1) u, none⟩))
    (hb : ∀ i s', B i = some s' → ∃ s, S (.inl i) = some s ∧ H i ∧ (s' = s ∨ s.m = none ∧ s.t.uq = true ∧ s.t.pt.isSome = true ∧ s' = { s with m := some (d + 1, false) }))
    (hc : ∀ i s1 s2, A i = some s1 → B i = some s2 → s2.m ≠ none) :
    Inv P (d + 1) (Sum.elim A (Sum.elim B (fun k => S (.inr k)))) m G := by
  have key := fun {l p t k} (o : Occ P (Sum.elim A (Sum.elim B (fun k => S (.inr k)))) m G l p t k) => share_key H ha hb hc o
  have J := I.enter
  -- what is read only meets nothing that can be written
  have rd : ∀ {k0 : Option (Nat × Bool)} {p p' : V} {t t0 : T}, (k0 = none ∨ ∃ κ, k0 = some (κ, false)) → t.uq = true → ¬ Lent k0 p t p' := by
    rintro k0 p p' t t0 (rfl | ⟨κ, rfl⟩) u ⟨_, _, e, _, _, h⟩
    · simp at e
    · simp at e; have := h u; simp [e.2] at this
  refine ⟨?_, J.cel, ?_, ?_, ?_, ?_, J.dz, J.fz, ?_⟩
  · rintro (i | i | i) s' a
    · obtain ⟨s, h1, ⟨h2, rfl⟩ | ⟨h2, b, r, u, h3, h4, rfl⟩⟩ := ha i s' a
      · exact J.ty _ _ h1
      · have := I.ty _ _ h1
        exact ⟨this.1.asref h3 this.2 (by omega), by simp [T.upto]; exact T.upto_mono (pt_upto h3 this.2) (by omega)⟩
    · obtain ⟨s, h1, h2, rfl | ⟨h3, h4, h5, rfl⟩⟩ := hb i s' a
      · exact J.ty _ _ h1
      · exact J.ty _ s h1
    · exact J.ty (.inr i) s' a
  · intro l p t k l' p' t' k' o o' n w M
    rcases key o with ⟨i, t0, k0, b, r, u, h2, rfl, rfl, rfl, h3, h4, o1⟩ | ⟨i, h2, rfl, rfl, hu, o1⟩ | ⟨n1, n1', o1⟩
    · simp [T.uq, T.pt] at w
    · rcases key o' with ⟨j, t0, k0, b, r, u, h2', rfl, rfl, rfl, h3, h4, o2⟩ | ⟨j, h2', rfl, rfl, hu', o2⟩ | ⟨n2, n2', o2⟩
      · by_cases e : i = j
        · subst e; obtain ⟨rfl, _⟩ := o1.same o2
          exact .inl ⟨d + 1, false, rfl, by simp [T.life], .refl, by simp [T.uq, T.pt]⟩
        · exact absurd (I.sole o1 w o2 (by simpa using e) M).2 (rd (t0 := t) h4 w)
      · exact absurd (I.sole o1 w o2 (by simpa using n) M).2 (rd (t0 := t) (.inl rfl) w)
      · by_cases e : (.var (.inl i) [] : Loc (Nat ⊕ κ)) = was l'
        · exfalso
          rcases l' with ⟨j | j | j, π'⟩ | ⟨c', π'⟩ <;> simp [was] at e
          · exact n2 _ _ rfl (e.1 ▸ h2)
          · exact n (by rw [e.1, e.2])
        · exact .inr (I.sole o1 w o2 e M)
    · rcases key o' with ⟨j, t0, k0, b, r, u, h2', rfl, rfl, rfl, h3, h4, o2⟩ | ⟨j, h2', rfl, rfl, hu', o2⟩ | ⟨n2, n2', o2⟩
      · have uf : ∀ {x}, (T.ref false (d + 1) u).uq = true → x := by intro x h; simp [T.uq, T.pt] at h
        by_cases e : was l = .var (.inl j) []
        · rw [e] at o1
          obtain ⟨rfl, rfl, rfl⟩ := o1.same o2
          rcases h4 with rfl | ⟨κ', rfl⟩
          · exfalso
            rcases l with ⟨i | i | i, π⟩ | ⟨c, π⟩ <;> simp [was] at e
            · exact n1 _ _ rfl (e.1 ▸ h2')
            · obtain ⟨rfl, rfl⟩ := e
              refine (n1' _ _ rfl).2 ?_ w rfl
              intro hA
              cases o' with
              | var a => simp [hA] at a
          · have := (I.lk _ _ _ _ _ o2).1
            exact .inl ⟨κ', false, rfl, by simp [T.life]; omega, .refl, uf⟩
        · rcases I.al _ _ _ _ _ _ _ _ o1 o2 e w M with ⟨κ', x, rfl, b1, b2, b3⟩ | ⟨_, h⟩
          · have := (I.lk _ _ _ _ _ o1).1
            exact .inl ⟨κ', x, rfl, by simp [T.life]; omega, b2, uf⟩
          · exact absurd h (rd (t0 := t) h4 w)
      · by_cases e : was l = .var (.inl j) []
        · exfalso
          rcases l with ⟨i | i | i, π⟩ | ⟨c, π⟩ <;> simp [was] at e
          · exact n1 _ _ rfl (e.1 ▸ h2')
          · exact n (by rw [e.1, e.2])
        · rcases I.al _ _ _ _ _ _ _ _ o1 o2 e w M with h | ⟨_, h⟩
          · exact .inl h
          · exact absurd h (rd (t0 := t) (.inl rfl) w)
      · exact I.al _ _ _ _ _ _ _ _ o1 o2 (was_ne n1 (fun i π e => (n1' i π e).1) n2 (fun i π e => (n2' i π e).1) n) w M
  · intro c π κ' w l p t k a1 a2 o a4
    rcases key o with ⟨i, t0, k0, b, r, u, h2, rfl, rfl, rfl, h3, h4, o1⟩ | ⟨i, h2, rfl, rfl, hu, o1⟩ | ⟨n1, n1', o1⟩
    · refine .inr ⟨by simp [T.uq, T.pt], ?_⟩
      rcases I.cov _ _ _ _ _ _ _ _ a1 a2 o1 a4 with ⟨_, κ2, u', e, _, f⟩ | ⟨_, y⟩
      · rcases h4 with rfl | ⟨_, rfl⟩
        · simp at e
        · simp at e; rw [e.2] at f; simpa using f
      · exact y
    · rw [I.unlent o1 hu a4] at a1; simp at a1
    · exact I.cov _ _ _ _ _ _ _ _ a1 a2 o1 a4
  · intro l p t k o
    rcases key o with ⟨i, t0, k0, b, r, u, h2, rfl, rfl, rfl, h3, h4, o1⟩ | ⟨i, h2, rfl, rfl, hu, o1⟩ | ⟨n1, n1', o1⟩ <;> exact I.here _ _ _ _ o1
  · intro l p t κ' w o
    rcases key o with ⟨i, t0, k0, b, r, u, h2, rfl, h, _⟩ | ⟨i, h2, rfl, h, hu, o1⟩ | ⟨n1, n1', o1⟩
    · simp at h
    · simp at h; exact ⟨by omega, hu⟩
    · have := I.lk _ _ _ _ _ o1; exact ⟨by omega, this.2⟩
  · intro l p t k c π o w a z
    rcases key o with ⟨i, t0, k0, b, r, u, h2, rfl, rfl, rfl, h3, h4, o1⟩ | ⟨i, h2, rfl, rfl, hu, o1⟩ | ⟨n1, n1', o1⟩
    · simp [T.uq, T.pt] at w
    · exact absurd z (I.clear o1 w a)
    · rcases I.away _ _ _ _ _ _ o1 w a z with ⟨c', π', e, z'⟩ | e
      · refine .inl ⟨c', π', ?_, z'⟩
        rcases l with ⟨i | i | i, π⟩ | ⟨c, π⟩ <;> simp [was] at e
        simp [e]
      · exact .inr e
end Ki.Own
