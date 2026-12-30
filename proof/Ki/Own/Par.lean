import Ki.Own.Sound
/-!
# The branches of a `par` keep apart

`par_apart`: from any state a checked program can be in, either branch of a `par`, run to its end, leaves all that the other can reach as it was.
Where the branches run at the same time this is why the order of their steps does not show: `par_mix` in `Mix.lean`.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {κ : Type} {K : κ → Option Sl} {m : Mem} {G : Gh} {d : Nat} {θ : List Nat} {Γ : Env} {ρ : List V}

/-- What can be reached from the values r: what a pointer in one of them leads to, and what a pointer there leads to, and so on. -/
inductive Reach (m : Mem) (r : V → Prop) : Nat → List Step → Prop where
  | var : r v → v.at π0 = some p → Cov p c π → Reach m r c π
  | cell : Reach m r c' π' → look m c' π' = some p → Cov p c π → Reach m r c π

/-- The values a branch can use. -/
def Uses (Γ : Env) (ρ : List V) (v : V) : Prop := ∃ (i : Nat) (t : T) (m : Mark), Γ[i]? = some (t, m) ∧ (m = .free ∨ ∃ κ, m = .lent κ false) ∧ ρ[i]? = some v

theorem Cov.ext (h : Cov p c π) : Cov p c (π ++ π') := by
  cases p <;> simp only [Cov] at h ⊢
  · exact ⟨h.1, h.2.trans (List.prefix_append _ _)⟩
  · obtain ⟨a, i, b, c, e⟩ := h; exact ⟨a, i, b, c, e.trans (List.prefix_append _ _)⟩
theorem Reach.ext (h : Reach m r c π) : Reach m r c (π ++ π') := by
  cases h with
  | var a b e => exact .var a b e.ext
  | cell a b e => exact .cell a b e.ext

/-- What Z reaches is to stay as it is in m. -/
abbrev Fz.still (m : Mem) (r : V → Prop) (d : Nat) : Fz := ⟨Reach m r, look m, d, fun _ _ _ h => h.ext⟩

/-- The world writes only where what it is given can write: no value changes but where a unique pointer leads. -/
def World.Near (P : Prog) (W : World) : Prop := ∀ n k vs ts t m v m', primOk P k ts t = true → vs.length = ts.length → W n k vs t m = some (v, m') →
  ∀ c π, look (left m m') c π ≠ look m c π → ∃ π', Write P m ts vs c (π ++ π')

/-- A pointer in a value is one by its type. -/
theorem at_ptr : ∀ {π v t p}, Has P G v t → v.at π = some p → Cov p c π1 → ∃ t', t.way P.D π = some t' ∧ t'.pt.isSome
  | [], v, t, p, h, a, e => by
    simp only [V.at, Option.some.injEq] at a; subst a
    refine ⟨t, by simp [T.way], ?_⟩
    cases h <;> simp [Cov] at e <;> simp [T.pt]
  | s :: π, v, t, p, h, a, e => by
    cases h <;> cases s <;> simp only [V.at] at a <;> try (simp at a; done)
    · next h1 h2 h3 _ _ =>
      split at a
      · next h4 =>
        subst h4
        rw [nth_eq, Option.bind_eq_some_iff] at a
        obtain ⟨w, a1, a2⟩ := a
        have hl := (List.getElem?_eq_some_iff.1 a1).1
        obtain ⟨t', b1, b2⟩ := at_ptr (h3 _ _ _ a1 (List.getElem?_eq_getElem (by omega))) a2 e
        exact ⟨t', by simp only [T.way, h1, Option.bind_some, List.getElem?_eq_getElem (show _ < _ from h2 ▸ hl)]; exact b1, b2⟩
      · simp at a
    · next h1 _ =>
      rw [nth_eq, Option.bind_eq_some_iff] at a
      obtain ⟨w, a1, a2⟩ := a
      obtain ⟨t', b1, b2⟩ := at_ptr (h1 _ _ a1) a2 e
      exact ⟨t', by simp only [T.way]; exact b1, b2⟩

variable [Fz]

/-- Whatever the values r reach is reached by an arrow of the state that is not lent to be written. -/
theorem Reach.occ {ι : Type} (Q : ι → Prop) {S : ι → Option Sl} {r : V → Prop} (I : Inv P d S m G)
    (hr : ∀ v, r v → ∃ i s, S i = some s ∧ s.v = v ∧ (∀ κ, s.m ≠ some (κ, true)) ∧ Q i) (h : Reach m r c π) :
    ∃ l p t k, Occ P S m G l p t k ∧ Cov p c π ∧ (∀ κ, k ≠ some (κ, true)) ∧
      ((∃ c' π', l = .cell c' π' ∧ Reach m r c' π') ∨ ∃ i π0, l = .var i π0 ∧ Q i) := by
  induction h with
  | var a b e =>
    obtain ⟨i, s, h1, rfl, h2, hq⟩ := hr _ a
    obtain ⟨t, h3, h4⟩ := at_ptr (I.ty _ _ h1).1 b e
    refine ⟨_, _, _, _, .var h1 h3 b h4 rfl, e, ?_, .inr ⟨i, _, rfl, hq⟩⟩
    intro κ; split
    · exact h2 κ
    · simp
  | @cell c' π' p c π a b e ih =>
    obtain ⟨l, q, t, k, o, h1, h2, _⟩ := ih
    have lv : G.lv c' := ((o.has I).tgt o.pt (o.upto I) (Cov.to h1)).1
    obtain ⟨v, h3, h4, _⟩ := I.cel _ lv
    obtain ⟨t', h5, h6⟩ := at_ptr h4 (by simpa [look, h3] using b) e
    refine ⟨_, _, _, _, .cell lv h5 b h6, e, ?_, .inl ⟨_, _, rfl, a⟩⟩
    intro κ hk
    rcases I.cov _ _ _ _ _ _ _ _ hk lv o h1 with ⟨_, κ', u', rfl, _, h⟩ | ⟨_, h⟩
    · rw [h rfl] at h2; exact h2 κ' rfl
    · simp at h

/-- The state a branch starts in, with all that the other branch reaches asked to stay. -/
theorem Inv.apart (hD : P.D.Fine) (I : Inv P d (Fm θ Γ ρ K) m G) (w : Within θ.length Γ) {js ks zs : List Nat} (ha : apart P.D Γ js ks zs = true) :
    letI := Fz.still m (Uses (seen P.D θ.length js zs Γ) ρ) (d + 1)
    Inv P (d + 1) (Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (fun (_ : Empty) => none)) m G := by
  have J := I.part w ks zs
  -- what the other branch uses, where this one has it
  have hr : ∀ v, Uses (seen P.D θ.length js zs Γ) ρ v → ∃ (i : Nat ⊕ (Nat ⊕ κ)) (s : Sl), Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (Aside P.D d ks zs θ Γ ρ K) i = some s ∧ s.v = v ∧
      (∀ κ, s.m ≠ some (κ, true)) ∧ (∀ j, i = .inl j → ∃ t m, Γ[j]? = some (t, m) ∧ held P.D ks zs j t = false ∧ js.contains j = false ∧ (m = .free ∨ ∃ κ, m = .lent κ false)) := by
    rintro v ⟨i, t, mk, a, b, e⟩
    have hi : i < Γ.length := by have := (List.getElem?_eq_some_iff.1 a).1; rwa [seen_len] at this
    obtain ⟨⟨t0, m0⟩, h0⟩ : ∃ x, Γ[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    -- it was good to be used before
    have hm : js.contains i = false ∧ (m0 = .free ∨ ∃ κ, m0 = .lent κ false) := by
      cases hh : held P.D js zs i t0 with
      | false =>
        rw [seen_own h0 hh] at a; cases a
        exact ⟨by simp only [held, Bool.or_eq_false_iff] at hh; exact hh.1, b⟩
      | true =>
        rcases seen_held (n := θ.length) h0 hh with ⟨t', h1⟩ | ⟨_, _, _, h1, _, _, h2, _⟩
        · rw [h1] at a; cases a; simp at b
        · exact ⟨h1, h2⟩
    have mark : ∀ {t : T} {mk : Mark}, (mk = .free ∨ ∃ κ, mk = .lent κ false) → ∃ s, slot (θ ++ [d + 1]) t v mk = some s ∧ s.v = v ∧ ∀ κ, s.m ≠ some (κ, true) := by
      rintro t mk (rfl | ⟨κ, rfl⟩) <;> exact ⟨_, rfl, rfl, by simp⟩
    cases hh : held P.D ks zs i t0 with
    | false =>
      obtain ⟨s, h1, h2, h3⟩ := mark (t := t0) hm.2
      exact ⟨.inl i, s, by simp only [Sum.elim_inl]; rw [fr_get (seen_own h0 hh) e]; exact h1, h2, h3, fun j ej => by cases ej; exact ⟨t0, m0, h0, hh, hm⟩⟩
    | true =>
      obtain ⟨m', h1, h2, _⟩ := kept_get (D := P.D) (n := θ.length) (js := ks) (zs := zs) h0
      have hm' : m' = .free ∨ ∃ κ, m' = .lent κ false := by
        rcases h2 with ⟨_, rfl | ⟨_, _, _, _, rfl⟩⟩ | ⟨h2, _⟩
        · exact hm.2
        · exact .inr ⟨_, rfl⟩
        · rw [hh] at h2; simp at h2
      obtain ⟨s, h3, h4, h5⟩ := mark (t := t0) hm'
      exact ⟨.inr (.inl i), s, by simp only [Sum.elim_inr, Sum.elim_inl]; rw [fr_get h1 e]; exact h3, h4, h5, by simp⟩
  have R := fun {c π} (h : Reach m (Uses (seen P.D θ.length js zs Γ) ρ) c π) => h.occ _ J hr
  -- the state, as it is with only the variables of this branch
  have E : Inv P (d + 1) (Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (fun (_ : Empty) => none)) m G := by
    refine J.pull hD (fun | .inl i => .inl i | .inr k => k.elim) ?_ ?_
    · rintro (i | i) s e
      · exact e
      · exact i.elim
    · rintro (i | i) s (j | j) s' _ _ x
      · left; simpa using x
      · exact j.elim
      · exact i.elim
      · exact i.elim
  have up : ∀ {l p t k}, Occ P (Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (fun (_ : Empty) => none)) m G l p t k →
      ∃ l0, Occ P (Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (Aside P.D d ks zs θ Γ ρ K)) m G l0 p t k ∧
        ((∃ (i : Nat) (π : List Step), l = .var (.inl i) π ∧ l0 = .var (.inl i) π) ∨ ∃ c π, l = .cell c π ∧ l0 = .cell c π) := by
    intro l p t k o
    cases o with
    | @var i π _ _ _ s a b c e z => cases i with
      | inl i => exact ⟨.var (.inl i) π, .var (S := Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (Aside P.D d ks zs θ Γ ρ K)) (i := .inl i) (s := s) a b c e z, .inl ⟨i, π, rfl, rfl⟩⟩
      | inr i => exact i.elim
    | cell a b c e => exact ⟨_, .cell a b c e, .inr ⟨_, _, rfl, rfl⟩⟩
  have tg := fun {l p t k c} (o : Occ P (Fm (θ ++ [d + 1]) (seen P.D θ.length ks zs Γ) ρ (Aside P.D d ks zs θ Γ ρ K)) m G l p t k) (h : p.to c) => (o.has J).tgt o.pt (o.upto J) h
  have e1 := E.ty; have e2 := E.cel; have e3 := E.al; have e4 := E.cov; have e5 := E.here; have e6 := E.lk; have j1 := J.al
  clear E
  letI : Fz := Fz.still m (Uses (seen P.D θ.length js zs Γ) ρ) (d + 1)
  exact {
    ty := e1
    cel := e2
    al := e3
    cov := e4
    here := e5
    lk := e6
    dz := Nat.le_refl _
    fz := by
      intro c π z
      obtain ⟨l, p, t, k, o, h, _⟩ := R z
      obtain ⟨a, b, e⟩ := tg o h.to
      exact ⟨a, b, e, rfl⟩
    away := by
      intro l p t k c π o u h z
      cases k with
      | some x => exact .inr ⟨x.1, x.2, rfl, (e6 _ _ _ _ _ o).1⟩
      | none =>
        refine .inl ?_
        obtain ⟨l0, o0, hl⟩ := up o
        obtain ⟨l', p', t', k', o', h', hk, hq⟩ := R z
        by_cases n : l0 = l'
        · subst n
          rcases hq with ⟨c', π', rfl, z'⟩ | ⟨i, π0, rfl, hq⟩
          · rcases hl with ⟨_, _, _, e⟩ | ⟨_, _, rfl, e⟩
            · simp at e
            · cases e; exact ⟨_, _, rfl, z'⟩
          · exfalso
            rcases hl with ⟨j, π, rfl, e⟩ | ⟨_, _, _, e⟩
            · cases e
              obtain ⟨t0, m0, h0, hh, hj, hm⟩ := hq j rfl
              cases o0 with
              | var a b c1 e z1 =>
                obtain ⟨_, _, v, a1, a2, a3⟩ := fr_some a
                rw [seen_own h0 hh] at a1; cases a1
                have ht : t0.copy P.D = true ∨ (m0 ≠ .free ∧ t0.pt.isSome = true) := by
                  have := List.all_eq_true.1 ha ((t0, m0), j) (List.mem_zipIdx_iff_getElem?.2 (by simpa using h0))
                  simp only [held, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hh
                  obtain ⟨hh1, hh2⟩ := hh
                  simp only [hj, hh1, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
                  rcases this with ((h | h) | h) | h
                  · exact .inl h
                  · subst h; simp at hm
                  · exact .inr h
                  · rw [h] at hh2; exact .inl (by simpa using hh2)
                rcases ht with hc | ⟨hc, hp⟩
                · cases m0 <;> simp only [slot, Option.some.injEq, reduceCtorEq] at a3 <;> subst a3 <;>
                    · have := T.copy_uq (way_copy hD b (by simpa using hc)); rw [this] at u; simp at u
                · rcases hm with rfl | ⟨_, rfl⟩
                  · exact hc rfl
                  · simp only [slot, Option.some.injEq] at a3; subst a3
                    have hp' : (t0.sub (θ ++ [d + 1])).pt.isSome := by
                      obtain ⟨⟨_, _, _⟩, hp⟩ := Option.isSome_iff_exists.1 hp; simp [pt_sub hp]
                    obtain ⟨rfl, _⟩ := atom hp' b
                    simp at z1
            · simp at e
        · rcases j1 _ _ _ _ _ _ _ _ o0 o' n u ⟨c, π, h, h'⟩ with ⟨_, _, e, _⟩ | ⟨_, _, w, e, _, _, h2⟩
          · simp at e
          · rw [h2 u] at e; exact (hk _ e).elim }

/-- **The branches keep apart.** In a checked program, from a state that is all right (`Inv`: by `all_ok` every state a run comes to is), a branch e that has
the variables ks for its own, run to its end, leaves every place that the other branch (js) can reach as it was, and so it was in every state on the way. Said of either branch: js and ks may change places.
A branch that stops the program (`stop`) or that the steps n are too few for (`out`) is not spoken of. -/
theorem par_apart {W : World} (hW : W.Good P) (hP : P.check = true) (n : Nat) {x : At} {s : St} {e : E} {keep : Nat} {F : List String} {t : T} {Δ : Env} {js ks zs : List Nat}
    (hn : W.Near P) (hx : Rel x θ d) (hk : keep ≤ Γ.length) (hl : ρ.length = Γ.length)
    (I : Inv P d (Fm θ Γ ρ K) s.mem G) (hs : stay x.n Γ none = true) (ha : apart P.D Γ js ks zs = true)
    (he : infer P { x with n := x.n + 1 } keep (seen P.D x.n ks zs Γ) none [] F e = some (t, Δ))
    (hr : (eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).1 = .ok v) :
    ∀ c π, Reach s.mem (Uses (seen P.D x.n js zs Γ) ρ) c π → look (eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).2.mem c π = look s.mem c π ∧
      ∀ m, .was m ∈ (eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).2.did → .was m ∈ s.did ∨ look m c π = look s.mem c π := by
  have hD : P.D.Fine := by
    have h := hP
    simp only [Prog.check, Bool.and_eq_true] at h
    exact Decls.ok_fine h.1
  have w := (stay_within hs).1
  rw [← hx.len] at w ⊢
  have J := I.apart hD w ha
  letI : Fz := Fz.still s.mem (Uses (seen P.D θ.length js zs Γ) ρ) (d + 1)
  have hw : W.Calm P := by
    intro n k vs ts t m v m' h1 h2 h3 h4 c π z
    refine Classical.byContradiction fun h => ?_
    obtain ⟨π', h5⟩ := hn _ _ _ _ _ _ _ _ h1 h2 h3 c π h
    exact h4 _ _ h5 (Fz.ext _ _ π' z)
  obtain ⟨g0, G1, g⟩ := (all_ok hW hw hP n).1 (fun (_ : Empty) => none) _ _ (d + 1) ρ s e keep _ none [] F t Δ G (hx.len ▸ he) hx.deeper (by rw [seen_len]; exact hk)
    (by rw [seen_len]; exact hl) (fun i => i.elim) J
  rw [hr] at g
  intro c π z
  exact ⟨(g.fz c π z).2.2.2, fun m h => (g0 _ h).imp id fun h => h c π z⟩
end Ki.Own
