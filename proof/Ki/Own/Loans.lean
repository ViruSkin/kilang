import Ki.Own.Ops
/-!
# Regions that end, references made for a while, and the world
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {ι : Type} {R : ι → Option Sl} {S : ι → Option Sl} {m m' : Mem} {G G' : Gh} {d : Nat} {xs : List (T × V)}
variable [Fz]

theorem pt_upto {t : T} (h : t.pt = some (b, r, t')) (u : t.upto d = true) : t'.upto d = true := by
  cases t <;> simp [T.pt] at h <;> simp [T.upto] at u
  · obtain ⟨_, _, rfl⟩ := h; exact u.2
  · obtain ⟨_, _, rfl⟩ := h; exact u

/-! ### The end of a region -/

def Gh.leave (G : Gh) (d : Nat) : Gh := { G with
  lv := fun c => G.lv c ∧ G.H c ≤ d ∧ (G.M c).upto d = true
  hm := fun c π => (G.hm c π).filter fun x => decide (x.1 ≤ d) }

theorem Inv.leave {S' : ι → Option Sl} (I : Inv P (d + 1) S m G) (hz : Fz.d0 ≤ d)
    (h : ∀ i s', S' i = some s' → ∃ s, S i = some s ∧ s'.v = s.v ∧ s'.t = s.t ∧ s.t.upto d = true ∧
      (s'.m = s.m ∧ (∀ κ u, s.m = some (κ, u) → κ ≤ d) ∨ (∃ κ u, s.m = some (κ, u) ∧ d < κ) ∧ s'.m = none)) :
    Inv P d S' (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) := by
  have ln : ∀ c, G.lv c → G.H c ≤ d → (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k)[c]? = m[c]? := by
    intro c a b
    obtain ⟨v, e, _⟩ := I.cel c a
    rw [List.getElem?_map, e]; simp; omega
  have old : ∀ l q u k, Occ P S' (m.map fun k => if k.home ≥ d + 1 then { k with v := none } else k) (G.leave d) l q u k →
      ∃ k0, Occ P S m G l q u k0 ∧ u.upto d = true ∧ ((∀ κ w, k0 = some (κ, w) → κ ≤ d) → k = k0) ∧ (∀ x, k = some x → k0 = some x ∧ x.1 ≤ d) := by
    intro l q u k o
    cases o with
    | @var i π _ _ _ s' a b c e z =>
      obtain ⟨s, h1, h2, h3, h4, h5⟩ := h i s' a
      rw [h3] at b; rw [h2] at c
      refine ⟨_, .var h1 b c e rfl, way_upto b h4, ?_, ?_⟩
      · intro hk; subst z
        split
        · next hp =>
          simp only [hp, ite_true] at hk
          rcases h5 with ⟨h5, _⟩ | ⟨⟨κ, u, h6, h7⟩, _⟩
          · exact h5
          · have := hk κ u h6; omega
        · rfl
      · intro x hx; subst z
        split at hx
        · next hp =>
          simp only [hp, ite_true]
          rcases h5 with ⟨h5, h6⟩ | ⟨_, h5⟩
          · rw [h5] at hx; exact ⟨hx, h6 _ _ hx⟩
          · simp [h5] at hx
        · simp at hx
    | @cell c π _ _ a b c1 e =>
      simp only [look, ln c a.1 a.2.1] at c1
      refine ⟨_, .cell a.1 b c1 e, way_upto b a.2.2, ?_, ?_⟩
      · intro hk; simp only [Gh.leave]
        cases x : G.hm c π with
        | none => rfl
        | some y => have := hk y.1 y.2 x; simp [Option.filter, this]
      · intro x hx; simp only [Gh.leave, Option.filter_eq_some_iff] at hx; simpa using hx
  have keep : ∀ {v t}, Has P G v t → t.upto d = true → Has P (G.leave d) v t := by
    intro v t a b
    refine a.keep fun π u q c x y e to _ => ?_
    exact ⟨(at_has a x y).tgt e (way_upto x b) to, rfl, rfl⟩
  have lent : ∀ {k k0 q t' q'}, Lent k0 q t' q' → t'.upto d = true → ((∀ κ w, k0 = some (κ, w) → κ ≤ d) → k = k0) → Lent k q t' q' := by
    rintro k k0 q t' q' ⟨κ, w, rfl, a, b⟩ u e
    have := T.life_le u
    exact ⟨κ, w, e (by intro κ' w' h; simp at h; omega), a, b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hz, ?_, ?_⟩
  · intro i s' a
    obtain ⟨s, h1, h2, h3, h4, _⟩ := h i s' a
    rw [h2, h3]; exact ⟨keep (I.ty i s h1).1 h4, h4⟩
  · intro c a
    obtain ⟨v, e, f, g, x, _⟩ := I.cel c a.1
    exact ⟨v, by rw [ln c a.1 a.2.1]; exact e, keep f a.2.2, a.2.2, x, a.2.1⟩
  · intro l p t k l' p' t' k' o o' n u M
    obtain ⟨k0, o1, u1, e1, _⟩ := old _ _ _ _ o
    obtain ⟨k0', o2, u2, e2, _⟩ := old _ _ _ _ o'
    rcases I.al _ _ _ _ _ _ _ _ o1 o2 n u M with a | ⟨a, b⟩
    · exact .inl (lent a u2 e1)
    · exact .inr ⟨a, lent b u1 e2⟩
  · intro c π κ u l p t k h1 h2 o h4
    obtain ⟨k0, o1, u1, e1, _⟩ := old _ _ _ _ o
    simp only [Gh.leave, Option.filter_eq_some_iff, decide_eq_true_eq] at h1
    rcases I.cov _ _ _ _ _ _ _ _ h1.1 h2.1 o1 h4 with ⟨a, κ', u', rfl, b, c⟩ | a
    · have := h1.2
      exact .inl ⟨a, κ', u', e1 (by intro κ2 w h; simp at h this; omega), b, c⟩
    · exact .inr a
  · intro l p t k o
    obtain ⟨k0, o1, u1, _⟩ := old _ _ _ _ o
    have hh := I.here _ _ _ _ o1
    have to : ∀ c, p.to c → G.lv c ∧ G.H c ≤ d := fun c hc => by have := (o1.has I).tgt o1.pt u1 hc; exact ⟨this.1, this.2.1⟩
    cases p <;> simp only [Here] at hh ⊢
    · obtain ⟨a, b⟩ := to _ rfl; simp only [look, ln _ a b]; exact hh
    · intro hn; obtain ⟨a, b⟩ := to _ ⟨rfl, hn⟩; simp only [look, ln _ a b]; exact hh hn
  · intro l p t κ u o
    obtain ⟨k0, o1, _, _, e⟩ := old _ _ _ _ o
    obtain ⟨a, b⟩ := e _ rfl
    subst a; exact ⟨b, (I.lk _ _ _ _ _ o1).2⟩
  · intro c π z
    obtain ⟨a, b, c', e⟩ := I.fz c π z
    exact ⟨⟨a, by omega, T.upto_mono c' hz⟩, b, c', by simp only [look, ln c a (by omega)]; exact e⟩
  · intro l p t k c π o u h z
    obtain ⟨k0, o1, _, e1, _⟩ := old _ _ _ _ o
    rcases I.away _ _ _ _ _ _ o1 u h z with a | ⟨κ, w, rfl, a⟩
    · exact .inl a
    · exact .inr ⟨κ, w, e1 (by intro κ' w' h; simp at h; omega), a⟩

/-- A region begins: nothing changes. -/
theorem Inv.enter (I : Inv P d S m G) : Inv P (d + 1) S m G where
  ty i s h := ⟨(I.ty i s h).1, T.upto_mono (I.ty i s h).2 (by omega)⟩
  cel c h := by obtain ⟨v, a, b, c, e, f⟩ := I.cel c h; exact ⟨v, a, b, T.upto_mono c (by omega), e, by omega⟩
  al := I.al
  cov := I.cov
  here := I.here
  dz := by have := I.dz; omega
  fz := I.fz
  away := I.away
  lk l p t κ u o := by have := I.lk l p t κ u o; exact ⟨by omega, this.2⟩

/-! ### References for a while -/

theorem Has.asref {t : T} (h : Has P G v t) (e : t.pt = some (b, r0, t')) (u : t.upto d = true) (l : d ≤ r) : Has P G v (.ref b' r t') := by
  cases h <;> simp [T.pt] at e <;> simp [T.upto] at u
  case ref h1 h2 h3 h4 => obtain ⟨rfl, rfl, rfl⟩ := e; exact .ref h1 h2 (by omega) (T.upto_mono h4 (by omega))
  case cut h => obtain ⟨rfl, rfl, rfl⟩ := e; exact .cut fun n => by obtain ⟨h1, h2, h3, h4⟩ := h n; exact ⟨h1, h2, by omega, T.upto_mono h4 (by omega)⟩
  case own h1 h2 h3 => obtain ⟨rfl, rfl, rfl⟩ := e; exact .ref h1 (by simp [T.way, h2]) (by omega) (by rw [h2]; exact T.upto_mono u l)

theorem pt_uq {t : T} (h : t.pt = some (b, r, t')) : t.uq = b := by simp [T.uq, h]

theorem Inv.borrow {S' : Option ι → Option Sl} {s : Sl} {u : Bool} (I : Inv P d S m G) (hs : S i = some s) (hp : s.t.pt = some (b, r0, t'))
    (hm : b = true ∧ s.m = none ∧ m1 = some (d + 1, u) ∨ u = false ∧ m1 = s.m ∧ (s.m = none → b = false) ∧ ∀ κ w, s.m = some (κ, w) → w = false)
    (h0 : S' none = some ⟨s.v, .ref u (d + 1) t', none⟩) (h1 : S' (some i) = some { s with m := m1 }) (h2 : ∀ j, j ≠ i → S' (some j) = S j) :
    Inv P (d + 1) S' m G := by
  have o0 : Occ P S m G (.var i []) s.v s.t s.m := .var hs rfl (by simp [V.at]) (by simp [hp]) (by simp)
  have ut := (I.ty i s hs).2
  have lt := T.life_le ut
  have ub := pt_uq hp
  let D : Loc (Option ι) → Loc ι := fun | .var (some j) π => .var j π | .var none π => .var i π | .cell c π => .cell c π
  have key : ∀ l q w k, Occ P S' m G l q w k → (l = .var none [] ∧ q = s.v ∧ w = .ref u (d + 1) t' ∧ k = none) ∨
      (l = .var (some i) [] ∧ q = s.v ∧ w = s.t ∧ k = m1) ∨ (∃ l0, l0 ≠ .var i [] ∧ Occ P S m G l0 q w k ∧
        l = (match l0 with | .var j π => .var (some j) π | .cell c π => .cell c π)) := by
    intro l q w k o
    cases o with
    | @var j π _ _ _ s1 a a1 c e z =>
      cases j with
      | none =>
        rw [h0] at a; cases a
        obtain ⟨rfl, rfl⟩ := atom rfl a1; cases atom_at c
        exact .inl ⟨rfl, rfl, rfl, by simp [z]⟩
      | some j =>
        by_cases hj : j = i
        · subst hj; rw [h1] at a; cases a
          obtain ⟨rfl, rfl⟩ := atom (t := s.t) (by simp [hp]) a1; cases atom_at c
          exact .inr (.inl ⟨rfl, rfl, rfl, by simp [z]⟩)
        · rw [h2 j hj] at a
          exact .inr (.inr ⟨.var j π, by simp [hj], .var a a1 c e z, rfl⟩)
    | @cell c π _ _ a a1 c1 e => exact .inr (.inr ⟨.cell c π, by simp, .cell a a1 c1 e, rfl⟩)
  have J := I.enter
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, J.dz, I.fz, ?_⟩
  · intro j s1 a
    cases j with
    | none => rw [h0] at a; cases a; exact ⟨(I.ty i s hs).1.asref hp ut (by omega), by
        simp [T.upto]; exact T.upto_mono (pt_upto hp ut) (by omega)⟩
    | some j =>
      by_cases hj : j = i
      · subst hj; rw [h1] at a; cases a; exact ⟨(I.ty _ s hs).1, T.upto_mono ut (by omega)⟩
      · rw [h2 j hj] at a; exact ⟨(I.ty _ _ a).1, T.upto_mono (I.ty _ _ a).2 (by omega)⟩
  · intro c h; obtain ⟨v, a, b, c, e, f⟩ := I.cel c h; exact ⟨v, a, b, T.upto_mono c (by omega), e, by omega⟩
  · intro l p t k l' p' t2 k' o o' n w M
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨l0, n0, o1, rfl⟩ <;>
    rcases key _ _ _ _ o' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨l0', n0', o1', rfl⟩
    · exact absurd rfl n
    · simp [T.uq, T.pt] at w; subst w
      rcases hm with ⟨rfl, _, rfl⟩ | ⟨h, _⟩
      · exact .inr ⟨ub, d + 1, true, rfl, by simp [T.life], .refl, fun _ => rfl⟩
      · simp at h
    · simp [T.uq, T.pt] at w; subst w
      rcases hm with ⟨rfl, hn, rfl⟩ | ⟨h, _⟩
      · rw [hn] at o0
        obtain ⟨a, κ, w, rfl, b1, b2, b3⟩ := I.sole o0 ub o1' n0'.symm M
        exact .inr ⟨a, κ, w, rfl, by simp [T.life]; omega, b2, fun _ => b3 ub⟩
      · simp at h
    · rw [ub] at w; subst w
      rcases hm with ⟨_, _, rfl⟩ | ⟨rfl, rfl, a, b⟩
      · exact .inl ⟨d + 1, u, rfl, by simp [T.life], .refl, by simp [T.uq, T.pt]⟩
      · cases e : s.m with
        | none => simp [a e] at ub; simp at a; exact absurd (a e) (by simp)
        | some x => rw [e] at o0; have := (I.lk _ _ _ x.1 x.2 o0).1; exact .inl ⟨x.1, x.2, rfl, by simp [T.life]; omega, .refl, by simp [T.uq, T.pt]⟩
    · exact absurd rfl n
    · rcases hm with ⟨_, hn, _⟩ | ⟨_, rfl, _⟩
      · rw [hn] at o0; exact .inr (I.sole o0 w o1' n0'.symm M)
      · exact I.al _ _ _ _ _ _ _ _ o0 o1' n0'.symm w M
    · rcases I.al _ _ _ _ _ _ _ _ o1 o0 n0 w M with ⟨κ, x, rfl, b1, b2, b3⟩ | ⟨_, κ, x, b0, _, _, b3⟩
      · refine .inl ⟨κ, x, rfl, by simp [T.life]; omega, b2, fun h => b3 ?_⟩
        simp [T.uq, T.pt] at h; subst h
        rcases hm with ⟨rfl, _⟩ | ⟨h, _⟩
        · exact ub
        · simp at h
      · rcases hm with ⟨_, hn, _⟩ | ⟨_, _, _, h⟩
        · rw [hn] at b0; simp at b0
        · have := h _ _ b0; simp [this] at b3; simp [b3] at w
    · rcases I.al _ _ _ _ _ _ _ _ o1 o0 n0 w M with a | ⟨a, κ, x, b0, b⟩
      · exact .inl a
      · rcases hm with ⟨_, hn, _⟩ | ⟨_, rfl, _⟩
        · rw [hn] at b0; simp at b0
        · exact .inr ⟨a, κ, x, b0, b⟩
    · exact I.al _ _ _ _ _ _ _ _ o1 o1' (fun e => n (by rw [e])) w M
  · intro c π κ w l p t k a1 a2 o a4
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨l0, n0, o1, rfl⟩
    · right
      rcases I.cov _ _ _ _ _ _ _ _ a1 a2 o0 a4 with ⟨x, κ', u', e, _, f⟩ | ⟨x, y⟩
      · rcases hm with ⟨_, hn, _⟩ | ⟨rfl, _, _, h⟩
        · rw [hn] at e; simp at e
        · have := h _ _ e; subst this; exact ⟨rfl, by simpa using f⟩
      · rcases hm with ⟨h, _⟩ | ⟨rfl, _⟩
        · rw [ub, h] at x; simp at x
        · exact ⟨rfl, y⟩
    · rcases hm with ⟨h, hn, _⟩ | ⟨_, rfl, _⟩
      · rw [hn] at o0; rw [I.unlent o0 (by rw [ub, h]) a4] at a1; simp at a1
      · exact I.cov _ _ _ _ _ _ _ _ a1 a2 o0 a4
    · exact I.cov _ _ _ _ _ _ _ _ a1 a2 o1 a4
  · intro l p t k o
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨l0, n0, o1, rfl⟩
    · exact I.here _ _ _ _ o0
    · exact I.here _ _ _ _ o0
    · exact I.here _ _ _ _ o1
  · intro l p t κ w o
    rcases key _ _ _ _ o with ⟨_, _, _, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨l0, n0, o1, rfl⟩
    · simp at h
    · rcases hm with ⟨hb, _, rfl⟩ | ⟨_, rfl, _⟩
      · simp at h; exact ⟨by omega, by rw [ub, hb]⟩
      · rw [← h] at o0; have := I.lk _ _ _ _ _ o0; exact ⟨by omega, this.2⟩
    · have := I.lk _ _ _ _ _ o1; exact ⟨by omega, this.2⟩
  · intro l p t k c π o w a z
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨l0, n0, o1, rfl⟩
    · simp [T.uq, T.pt] at w; subst w
      rcases hm with ⟨rfl, hn, _⟩ | ⟨h, _⟩
      · rw [hn] at o0; exact absurd z (I.clear o0 ub a)
      · simp at h
    · rcases hm with ⟨_, hn, _⟩ | ⟨_, rfl, _⟩
      · rw [hn] at o0; exact absurd z (I.clear o0 w a)
      · rcases I.away _ _ _ _ _ _ o0 w a z with ⟨_, _, e, _⟩ | e
        · simp at e
        · exact .inr e
    · rcases I.away _ _ _ _ _ _ o1 w a z with ⟨c', π', rfl, e⟩ | e
      · exact .inl ⟨c', π', rfl, e⟩
      · exact .inr e

/-- A reference to a pointer becomes one to what that leads to; the pointer is lent for as long. -/
theorem Inv.through (I : Inv P d (Fr ((.ref b r t0, .ptr c p) :: xs) R) m G) (hp : t0.pt = some (true, r1, t)) :
    ∃ q G', look m c p = some q ∧ Ext G G' ∧ Inv P d (Fr [(.ref b r t, q)] R) m G' := by
  obtain ⟨w0, q, lv, _, hw, y, hq, way, hqt, ut⟩ := I.leads
  have o0 : Occ P (Fr ((.ref b r t0, .ptr c p) :: xs) R) m G (.var (.inl 0) []) (.ptr c p) (.ref b r t0) none :=
    .first (x := (.ref b r t0, .ptr c p)) (π := []) rfl rfl rfl
  have oc : Occ P (Fr ((.ref b r t0, .ptr c p) :: xs) R) m G (.cell c p) q t0 (G.hm c p) := .cell lv way (by rw [y, hq]) (by simp [hp])
  have u0 := pt_uq hp
  have t2 := I.ty (.inl 0) ⟨_, _, _⟩ rfl
  have hr : r ≤ d := by have := t2.2; simp [T.upto] at this; exact this.1
  have tr : t0.upto r = true := by
    rcases t2.1.refd with ⟨_, _, e, _, _, _, a⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
    exact way_upto way a
  have lf : t0.life ≤ r + 1 := T.life_le tr
  have f0 : ∀ κ w, G.hm c p = some (κ, w) → b = false ∧ w = false := by
    intro κ w h
    rcases I.cov _ _ _ _ _ _ _ _ h lv o0 ⟨rfl, List.prefix_rfl⟩ with ⟨_, _, _, a, _⟩ | ⟨a, e⟩
    · simp at a
    · exact ⟨by simpa [T.uq, T.pt] using a, e⟩
  obtain ⟨κ1, w1, kr, kb, old⟩ : ∃ κ1 w1, κ1 ≤ r ∧ (w1 = b) ∧
      (G.hm c p = none ∧ κ1 = r ∨ ∃ κ, G.hm c p = some (κ, false) ∧ b = false ∧ κ1 = min κ r) := by
    cases e : G.hm c p with
    | none => exact ⟨r, b, Nat.le_refl _, rfl, .inl ⟨rfl, rfl⟩⟩
    | some x => obtain ⟨a, a'⟩ := f0 x.1 x.2 e; exact ⟨min x.1 r, b, Nat.min_le_right _ _, rfl, .inr ⟨x.1, by rw [← a'], a, rfl⟩⟩
  subst kb
  let G' : Gh := { G with hm := fun c' π => if c' = c ∧ π = p then some (κ1, w1) else G.hm c' π }
  have hG : ∀ {c' π}, ¬ (c' = c ∧ π = p) → G'.hm c' π = G.hm c' π := by intro c' π h; simp [G', h]
  have ext : Ext G G' := fun _ h => ⟨h, rfl, rfl⟩
  refine ⟨q, G', by rw [y, hq], ext, ?_⟩
  have key : ∀ l q' u k, Occ P (Fr [(.ref w1 r t, q)] R) m G' l q' u k → (l = .var (.inl 0) [] ∧ q' = q ∧ u = .ref w1 r t ∧ k = none) ∨
      (l = .cell c p ∧ q' = q ∧ u = t0 ∧ k = some (κ1, w1)) ∨
      (l ≠ .cell c p ∧ .var (.inl 0) [] ≠ l ∧ Occ P (Fr ((.ref w1 r t0, .ptr c p) :: xs) R) m G l q' u k) := by
    intro l q' u k o
    cases o with
    | @var i π _ _ _ s a b c1 e z =>
      cases i with
      | inl i =>
        obtain ⟨x, hx, rfl⟩ := sl_some a
        cases i <;> simp at hx; subst hx
        obtain ⟨rfl, rfl⟩ := atom rfl b; cases atom_at c1
        exact .inl ⟨rfl, rfl, rfl, by simp [z]⟩
      | inr i => exact .inr (.inr ⟨by simp, by simp, .var (s := s) a b c1 e z⟩)
    | @cell c' π _ _ a b c1 e =>
      by_cases h : c' = c ∧ π = p
      · obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl, _⟩ := oc.same (.cell a b c1 e)
        exact .inr (.inl ⟨rfl, rfl, rfl, by simp [G']⟩)
      · rw [hG h]; exact .inr (.inr ⟨by simpa using h, by simp, .cell a b c1 e⟩)
  have uw : (T.ref w1 r t).uq = w1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, I.dz, fun c' π z => I.fz c' π z, ?_⟩
  · intro i s a
    cases i with
    | inl i =>
      obtain ⟨x, hx, rfl⟩ := sl_some a
      cases i <;> simp at hx; subst hx
      refine ⟨(hqt.asref hp tr (Nat.le_refl _)).ext ext, ?_⟩
      simp [T.upto, hr, pt_upto hp ut]
    | inr i => obtain ⟨a, b⟩ := I.ty (.inr i) s a; exact ⟨a.ext ext, b⟩
  · intro c' h; obtain ⟨v, a, b, x⟩ := I.cel c' h; exact ⟨v, a, b.ext ext, x⟩
  · intro l p1 t1 k l' p2 t2 k' o o' n w M
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨n1, n1', o1⟩ <;>
    rcases key _ _ _ _ o' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨n2, n2', o2⟩
    · exact absurd rfl n
    · exact .inr ⟨u0, κ1, w1, rfl, by simp [T.life]; omega, .refl, fun h => h⟩
    · rw [uw] at w; subst w
      rcases old with ⟨hn, _⟩ | ⟨_, _, h, _⟩
      · rw [hn] at oc
        obtain ⟨a, κ, w, rfl, b1, b2, b3⟩ := I.sole oc u0 o2 n2.symm M
        exact .inr ⟨a, κ, w, rfl, by simp [T.life]; omega, b2, fun _ => b3 u0⟩
      · simp at h
    · exact .inl ⟨κ1, w1, rfl, by simp [T.life]; omega, .refl, fun h => h⟩
    · exact absurd rfl n
    · rcases I.al _ _ _ _ _ _ _ _ oc o2 n2.symm w M with ⟨κ, x, a, b1, b2, b3⟩ | a
      · rcases old with ⟨hn, _⟩ | ⟨_, h, _, rfl⟩
        · rw [hn] at a; simp at a
        · rw [h] at a; simp at a; obtain ⟨rfl, rfl⟩ := a
          exact .inl ⟨_, w1, rfl, by omega, b2, fun h => by simp [h] at b3⟩
      · exact .inr a
    · rcases I.al _ _ _ _ _ _ _ _ o1 oc n1 w M with ⟨κ, x, rfl, b1, b2, b3⟩ | ⟨_, κ, x, a, b1, b2, b3⟩
      · exact .inl ⟨κ, x, rfl, by simp [T.life]; omega, b2, fun _ => b3 u0⟩
      · rcases old with ⟨hn, _⟩ | ⟨_, h, _, rfl⟩
        · rw [hn] at a; simp at a
        · rw [h] at a; simp at a; obtain ⟨rfl, rfl⟩ := a; simp [w] at b3
    · rcases I.al _ _ _ _ _ _ _ _ o1 oc n1 w M with a | ⟨_, κ, x, a, b1, b2, b3⟩
      · exact .inl a
      · rcases old with ⟨hn, _⟩ | ⟨_, h, _, rfl⟩
        · rw [hn] at a; simp at a
        · rw [h] at a; simp at a; obtain ⟨rfl, rfl⟩ := a; simp [w] at b3
    · exact I.al _ _ _ _ _ _ _ _ o1 o2 n w M
  · intro c' π κ w l p1 t1 k h1 h2 o h4
    by_cases h : c' = c ∧ π = p
    · obtain ⟨rfl, rfl⟩ := h
      simp [G'] at h1; obtain ⟨rfl, rfl⟩ := h1
      have M : Meet (.ptr c' π) p1 := ⟨c', π, ⟨rfl, List.prefix_rfl⟩, h4⟩
      rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨n1, n1', o1⟩
      · right
        cases hb : w1 with
        | false => simp [T.uq, T.pt]
        | true =>
          subst hb
          obtain ⟨_, κ, x, a, _⟩ := I.sole o0 rfl oc (by simp) M
          have := (f0 _ _ a).1; simp at this
      · exact .inl ⟨u0, κ1, w1, rfl, Nat.le_refl _, id⟩
      · cases ht : t1.uq with
        | false =>
          refine .inr ⟨rfl, ?_⟩
          cases hb : w1 with
          | false => rfl
          | true => subst hb; have := (I.sole o0 rfl o1 n1' M).1; simp [ht] at this
        | true =>
          rcases I.al _ _ _ _ _ _ _ _ o1 o0 n1'.symm ht M.symm with ⟨κ, x, rfl, b1, _, b3⟩ | ⟨_, _, _, a, _⟩
          · refine .inl ⟨rfl, κ, x, rfl, ?_, b3⟩
            simp [T.life] at b1
            rcases old with ⟨_, rfl⟩ | ⟨κ2, h, _, rfl⟩
            · omega
            · rcases I.cov _ _ _ _ _ _ _ _ h lv o1 h4 with ⟨_, _, _, a, b, _⟩ | ⟨a, _⟩
              · simp at a; omega
              · simp [ht] at a
          · simp at a
    · rw [hG h] at h1
      rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨n1, n1', o1⟩
      · rcases I.cov _ _ _ _ _ _ _ _ h1 h2 oc h4 with ⟨_, κ', x, a, _, e⟩ | ⟨a, _⟩
        · obtain ⟨rfl, rfl⟩ := f0 _ _ a; exact .inr ⟨rfl, by simpa using e⟩
        · simp [u0] at a
      · rcases I.cov _ _ _ _ _ _ _ _ h1 h2 oc h4 with ⟨_, κ', x, a, b1, e⟩ | ⟨a, _⟩
        · refine .inl ⟨u0, κ1, w1, rfl, ?_, ?_⟩
          · rcases old with ⟨h, _⟩ | ⟨_, h, _, rfl⟩ <;> rw [h] at a <;> simp at a; omega
          · obtain ⟨rfl, rfl⟩ := f0 _ _ a; exact e
        · simp [u0] at a
      · exact I.cov _ _ _ _ _ _ _ _ h1 h2 o1 h4
  · intro l p1 t1 k o
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨n1, n1', o1⟩
    · exact I.here _ _ _ _ oc
    · exact I.here _ _ _ _ oc
    · exact I.here _ _ _ _ o1
  · intro l p1 t1 κ x o
    rcases key _ _ _ _ o with ⟨_, _, _, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨n1, n1', o1⟩
    · simp at h
    · simp at h; exact ⟨by omega, u0⟩
    · exact I.lk _ _ _ _ _ o1
  · intro l p1 t1 k c' π o w a z
    rcases key _ _ _ _ o with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨n1, n1', o1⟩
    · rw [uw] at w; subst w
      rcases old with ⟨hn, _⟩ | ⟨_, _, h, _⟩
      · rcases I.away _ _ _ _ _ _ oc u0 a z with ⟨_, _, e, z'⟩ | ⟨_, _, e, _⟩
        · cases e; exact absurd z' (I.clear o0 rfl ⟨rfl, List.prefix_rfl⟩)
        · rw [hn] at e; simp at e
      · simp at h
    · rcases I.away _ _ _ _ _ _ oc u0 a z with e | ⟨κ, x, e, b1⟩
      · exact .inl e
      · refine .inr ⟨κ1, w1, rfl, ?_⟩
        rcases old with ⟨hn, _⟩ | ⟨_, h, _, rfl⟩
        · rw [hn] at e; simp at e
        · rw [h] at e; simp at e; omega
    · exact I.away _ _ _ _ _ _ o1 w a z

/-! ### The world -/

/-- What the world may leave in a cell: a value of the type the cell was made with, the arrows as they were, and nothing gone. -/
def Tame (P : Prog) (k : Cell) (v' : Option V) : Prop := match k.v, v' with
  | some v, some w => (∀ G, Has P G v k.ty → Has P G w k.ty) ∧ (∀ π q, q.isPtr = true → (w.at π = some q ↔ v.at π = some q)) ∧
    (∀ π, (v.at π).isSome → (w.at π).isSome) ∧ (∀ vs, v = .arr vs → ∃ ws, w = .arr ws ∧ ws.length = vs.length)
  | none, none => True
  | _, _ => False

theorem Inv.world {vs : List (Option V)} (I : Inv P d S m G) (hl : vs.length = m.length) (h : ∀ (c : Nat) k v, m[c]? = some k → vs[c]? = some v → Tame P k v)
    (hz : ∀ c π, Fz.Z c π → look (List.zipWith (fun (k : Cell) v => { k with v }) m vs) c π = look m c π) :
    Inv P d S (List.zipWith (fun k v => { k with v }) m vs) G := by
  have cell : ∀ c, G.lv c → ∃ v w, m[c]? = some ⟨some v, G.H c, G.M c⟩ ∧ (List.zipWith (fun (k : Cell) v => { k with v }) m vs)[c]? = some ⟨some w, G.H c, G.M c⟩ ∧
      Tame P ⟨some v, G.H c, G.M c⟩ (some w) := by
    intro c a
    obtain ⟨v, e, _⟩ := I.cel c a
    have hc : c < vs.length := by rw [hl]; exact I.lt a
    have t := h c _ vs[c] e (List.getElem?_eq_getElem hc)
    cases hv : vs[c] with
    | none => rw [hv] at t; simp [Tame] at t
    | some w => rw [hv] at t; exact ⟨v, w, e, by rw [List.getElem?_zipWith, e, List.getElem?_eq_getElem hc, hv], t⟩
  refine I.move id I.ty ?_ (Nat.le_refl _) ?_ (fun _ _ _ _ _ _ _ _ _ _ n _ _ => n) (fun _ _ _ a b => ⟨a, b⟩) ?_ (fun c π z hl => ⟨hl, rfl, rfl, hz c π z⟩) (fun _ _ _ _ _ _ _ _ e _ => e)
  · intro c a
    obtain ⟨v, w, e, e', t⟩ := cell c a
    obtain ⟨v', e2, b, x⟩ := I.cel c a
    rw [e] at e2; simp at e2; subst e2
    exact ⟨w, e', t.1 G b, x⟩
  · intro l p t k o
    refine ⟨p, t, ?_, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
    cases o with
    | var a b c e z => exact .var a b c e z
    | cell a b c1 e =>
      obtain ⟨v, w, e1, e', t⟩ := cell _ a
      simp [look, e'] at c1
      refine .cell a b ?_ e
      obtain ⟨v', e2, hh, _⟩ := I.cel _ a
      rw [e1] at e2; simp at e2; subst e2
      simp only [look, e1, Option.bind_some]
      exact (t.2.1 _ _ ((at_has (t.1 G hh) b c1).isPtr e)).1 c1
  · intro l p t k o
    have o1 : Occ P S m G l p t k := by
      cases o with
      | var a b c e z => exact .var a b c e z
      | cell a b c1 e =>
        obtain ⟨v, w, e1, e', t⟩ := cell _ a
        simp [look, e'] at c1
        refine .cell a b ?_ e
        obtain ⟨v', e2, hh, _⟩ := I.cel _ a
        rw [e1] at e2; simp at e2; subst e2
        simp only [look, e1, Option.bind_some]
        exact (t.2.1 _ _ ((at_has (t.1 G hh) b c1).isPtr e)).1 c1
    have hh := I.here _ _ _ _ o1
    have to : ∀ c, p.to c → G.lv c := fun c hc => ((o1.has I).tgt o1.pt (o1.upto I) hc).1
    cases p <;> simp only [Here] at hh ⊢
    · obtain ⟨v, w, e, e', t⟩ := cell _ (to _ rfl)
      simp only [look, e, e', Option.bind_some] at hh ⊢; exact t.2.2.1 _ hh
    · intro hn
      obtain ⟨v, w, e, e', t⟩ := cell _ (to _ ⟨rfl, hn⟩)
      obtain ⟨vs, a, b⟩ := hh hn
      simp only [look, e, e', Option.bind_some, V.at, Option.some.injEq] at a ⊢
      obtain ⟨ws, a', b'⟩ := t.2.2.2 vs a
      exact ⟨ws, a', by omega⟩
end Ki.Own
