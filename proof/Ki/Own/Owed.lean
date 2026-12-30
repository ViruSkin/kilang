import Ki.Own.Keep
/-!
# What is done leaves nothing without an owner

Each step keeps `Keeps` (`leaf_keep`), and so does a whole run (`owe_ok`), for a program that `Kept.owe` accepts. `checked_kept` is what that comes to.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false

/-- Of both. -/
def por (A B : Pool) : Pool := fun t v => A t v ∨ B t v
/-- The variables that something is still to be used of. -/
def Root (o : Owed) (ρ : List V) : Pool := fun t v => ∃ i : Nat, o[i]? = some (some t) ∧ ρ[i]? = some v
def Zip (ts : List T) (vs : List V) : Pool := fun t v => ∃ i : Nat, ts[i]? = some t ∧ vs[i]? = some v
def One (b : Bool) (t : T) (v : V) : Pool := fun t' v' => b = false ∧ t' = t ∧ v' = v

variable {D : Decls} {S S' : Pool} {s : St} {P : Prog} {K : Kept} {m : Mem} {G : Gh} {d : Nat} {κ : Type} {R : κ → Option Sl} {Ks : κ → Option Sl} {θ : List Nat}
  {Γ Δ Γ' : Env} {ρ : List V} {o o' : Owed} {t : T}

/-! ### Variables that are used -/

theorem spend_get : ∀ {Γ Δ : Env} {o o' : Owed}, spend Γ Δ o = some o' → o'.length = o.length ∧
    ∀ (i : Nat) t, o[i]? = some (some t) → o'[i]? = some (some t) ∨ (Γ[i]? = some (t, .free) ∧ ∃ t', Δ[i]? = some (t', .moved))
  | [], _, _, _, h => by simp [spend] at h; subst h; exact ⟨rfl, fun _ _ h => .inl h⟩
  | _ :: _, [], _, _, h => by simp [spend] at h; subst h; exact ⟨rfl, fun _ _ h => .inl h⟩
  | _ :: _, _ :: _, [], _, h => by simp [spend] at h; subst h; exact ⟨rfl, fun _ _ h => .inl h⟩
  | (t, a) :: Γ, (t1, b) :: Δ, w :: o, o', h => by
    simp only [spend] at h
    split at h
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      split at h <;> simp at h
      next c =>
        obtain ⟨o1, h, rfl⟩ := h
        obtain ⟨l, g⟩ := spend_get h
        refine ⟨by simp [l], fun i t' e => ?_⟩
        cases i with
        | zero =>
          simp at e; subst e
          rcases c with c | c <;> simp at c
          subst c; exact .inr ⟨rfl, t1, rfl⟩
        | succ i => simpa using g i t' (by simpa using e)
    · simp at h
      obtain ⟨o1, h, rfl⟩ := h
      obtain ⟨l, g⟩ := spend_get h
      refine ⟨by simp [l], fun i t' e => ?_⟩
      cases i with
      | zero => exact .inl e
      | succ i => simpa using g i t' (by simpa using e)

theorem use_get (h : use D keep Γ i = some (t, Δ)) : Γ[i]? = some (t, .free) ∧ (Δ = Γ ∨ (t.copy D = false ∧ Δ = Γ.set i (t, .moved))) := by
  unfold use at h
  split at h
  · next t' e =>
    split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e, .inl rfl⟩
    · next c => split at h <;> simp at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨e, .inr ⟨by simpa using c, rfl⟩⟩
  · simp at h
theorem uses_one (h : use D keep Γ i = some (t, Δ)) : uses D keep Γ [i] = some ([t], Δ) := by simp [uses, h]
theorem uses_get : ∀ {js : List Nat} {Γ Δ : Env} {ts}, uses D keep Γ js = some (ts, Δ) → (∀ (k j : Nat) t, js[k]? = some j → ts[k]? = some t → Γ[j]? = some (t, .free)) ∧
    ∀ (i : Nat) t t', Γ[i]? = some (t, .free) → Δ[i]? = some (t', .moved) → ∃ k : Nat, js[k]? = some i ∧ ts[k]? = some t
  | [], Γ, Δ, ts, h => by simp [uses] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, fun i t t' a b => by rw [a] at b; simp at b⟩
  | j :: js, Γ, Δ, ts, h => by
    simp only [uses] at h
    split at h
    · next t1 Γ1 h1 =>
      split at h <;> simp at h
      next ts1 Γ2 h2 =>
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, g2⟩ := use_get h1
        obtain ⟨g3, g4⟩ := uses_get h2
        have back : ∀ {i : Nat} {t}, Γ1[i]? = some (t, .free) → Γ[i]? = some (t, .free) := by
          intro i t e
          rcases g2 with rfl | ⟨_, rfl⟩
          · exact e
          · by_cases hi : j = i
            · subst hi; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 g1).1] at e; simp at e
            · rwa [List.getElem?_set_ne hi] at e
        refine ⟨fun k i t a b => ?_, fun i t t' a b => ?_⟩
        · cases k with
          | zero => simp at a b; subst a b; exact g1
          | succ k => exact back (g3 k i t (by simpa using a) (by simpa using b))
        · by_cases hi : j = i
          · subst hi; rw [g1] at a; cases a; exact ⟨0, rfl, rfl⟩
          · have : Γ1[i]? = some (t, .free) := by
              rcases g2 with rfl | ⟨_, rfl⟩
              · exact a
              · rw [List.getElem?_set_ne hi]; exact a
            obtain ⟨k, x, y⟩ := g4 i t t' this b
            exact ⟨k + 1, by simpa using x, by simpa using y⟩
    · simp at h
theorem pick_get : ∀ {js : List Nat} {vs}, pick ρ js = some vs → vs.length = js.length ∧ ∀ (k j : Nat), js[k]? = some j → vs[k]? = ρ[j]?
  | [], vs, h => by simp [pick] at h; subst h; simp
  | j :: js, vs, h => by
    simp only [pick] at h
    split at h <;> simp at h
    next v us a b =>
      subst h
      obtain ⟨l, g⟩ := pick_get b
      refine ⟨by simp [l], fun k i e => ?_⟩
      cases k with
      | zero => simp at e; subst e; simp [a]
      | succ k => simpa using g k i (by simpa using e)

/-- What was to be used still is, or it was one of the operands. -/
theorem spent (h : uses D keep Γ js = some (ts, Δ)) (e : spend Γ Δ o = some o') {t v} (r : Root o ρ t v) :
    Root o' ρ t v ∨ ∃ k i : Nat, js[k]? = some i ∧ ts[k]? = some t ∧ ρ[i]? = some v := by
  obtain ⟨i, a, b⟩ := r
  rcases (spend_get e).2 i t a with a | ⟨a, t', a'⟩
  · exact .inl ⟨i, a, b⟩
  · obtain ⟨k, x, y⟩ := (uses_get h).2 i t t' a a'; exact .inr ⟨k, i, x, y, b⟩
theorem spent_zip (h : uses D keep Γ js = some (ts, Δ)) (e : spend Γ Δ o = some o') (p : pick ρ js = some vs) {t v} (r : Root o ρ t v) :
    Root o' ρ t v ∨ Zip ts vs t v := by
  refine (spent h e r).imp id fun ⟨k, i, x, y, z⟩ => ⟨k, y, by rw [(pick_get p).2 k i x]; exact z⟩

/-! ### All that values own is freed -/

theorem holds_own {t : T} (h : Holds D (.own t) (.ptr c q) a) : a = c := by
  obtain ⟨π, u, h, e⟩ := h
  cases π with
  | nil => simp [V.at] at e; exact e.1.symm
  | cons s π => cases s <;> simp [T.way] at h

theorem freeAll_keep [Fz] : ∀ {n xs} {s : St} {G r}, Inv P d (Fr xs R) s.mem G → freeAll P.D n xs s = some r → Keeps P.D (por (fun t v => (t, v) ∈ xs) S) s → Keeps P.D S r.2
  | 0, _, _, _, _, _, h, _ => by simp [freeAll] at h
  | n + 1, [], s, G, r, I, h, J => by simp [freeAll] at h; subst h; exact J.sub fun t v a _ => by simpa [por] using a
  | n + 1, (t, v) :: xs, s, G, r, I, h, J => by
    have hty := I.at_ty (i := 0) rfl
    have skip : Inv P d (Fr xs R) s.mem G := I.pieces [] .elem (by simp) (by simp)
    -- (what the first value owns, its parts do)
    have go : ∀ {ys : List (T × V)}, (∀ a, Holds P.D t v a → ∃ y ∈ ys, Holds P.D y.1 y.2 a) → Keeps P.D (por (fun t v => (t, v) ∈ ys ++ xs) S) s := by
      intro ys hy
      refine J.mono ?_
      rintro t' v' a (h | h) q
      · rcases List.mem_cons.1 h with h | h
        · cases h; obtain ⟨y, h, q⟩ := hy a q; exact ⟨y.1, y.2, .inl (List.mem_append_left _ h), q⟩
        · exact ⟨t', v', .inl (List.mem_append_right _ h), q⟩
      · exact ⟨t', v', .inr h, q⟩
    cases t with
    | own t =>
      obtain ⟨c, rfl, lv, e, _⟩ := hty.1.owned
      obtain ⟨w, z, I'⟩ := I.take
      simp only [freeAll, St.at_look, z] at h
      obtain ⟨w', hm, _, hw⟩ := look_cel I lv
      rw [hw] at z; simp [V.at] at z; subst z
      refine freeAll_keep (s := s.free c) I' h (J.free hm ?_ ?_)
      · rintro t' v' a (h | h) q
        · rcases List.mem_cons.1 h with h | h
          · cases h; exact .inr (holds_own q)
          · exact .inl ⟨t', v', .inl (List.mem_cons_of_mem _ h), q⟩
        · exact .inl ⟨t', v', .inr h, q⟩
      · intro a q; exact ⟨t, w', .inl (by simp), e ▸ q⟩
    | arr t =>
      obtain ⟨vs, rfl, he⟩ := hty.1.elems
      simp only [freeAll] at h
      refine freeAll_keep (I.pieces _ .elem (by simp) ?_) h (go ?_)
      · intro i y a
        simp only [List.getElem?_map, Option.map_eq_some_iff] at a
        obtain ⟨w, a, rfl⟩ := a
        exact ⟨he i w a, by simpa [T.upto] using hty.2, fun π u q b c => ⟨by simpa [T.way] using b, by simp [V.at, nth_eq, a, c]⟩⟩
      · rintro a ⟨π, u, x, y⟩
        cases π with
        | nil => simp [T.way] at x
        | cons s π =>
          cases s <;> simp [T.way] at x
          simp only [V.at, nth_eq] at y
          obtain ⟨w, y1, y2⟩ := Option.bind_eq_some_iff.1 y
          exact ⟨(t, w), List.mem_map.2 ⟨w, List.mem_of_getElem? y1, rfl⟩, π, u, x, y2⟩
    | data k rs =>
      obtain ⟨g, vs, ts, rfl, hp, hl, he⟩ := hty.1.made
      simp only [freeAll, hp] at h
      refine freeAll_keep (I.pieces _ (.part g) (by simp) ?_) h (go ?_)
      · intro i y a
        obtain ⟨a1, a2⟩ := List.getElem?_zip_eq_some.1 a
        have w : T.way P.D (.data k rs) [.part g i] = some y.1 := by simp [T.way, hp, a1]
        exact ⟨he i _ _ a2 a1, way_upto w hty.2, fun π u q b c => ⟨by simp [T.way, hp, a1, b], by simp [V.at, nth_eq, a2, c]⟩⟩
      · rintro a ⟨π, u, x, y⟩
        cases π with
        | nil => simp [T.way] at x
        | cons s π =>
          cases s with
          | elem => simp [T.way] at x
          | part g' i =>
            simp only [V.at, nth_eq] at y
            split at y
            · next e =>
              subst e
              simp only [T.way, hp, Option.bind_some] at x
              obtain ⟨w, y1, y2⟩ := Option.bind_eq_some_iff.1 y
              split at x
              · next t' x1 => exact ⟨(t', w), List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨x1, y1⟩), π, u, x, y2⟩
              · simp at x
            · simp at y
    | _ => simp only [freeAll] at h; exact freeAll_keep skip h (go (ys := []) fun a q => absurd q.owns (atom_owns rfl))

/-! ### A step -/

theorem simple_owns {t : T} (h : t.simple D = true) : ¬ t.owns D := by
  cases t with
  | data k rs =>
    rintro ⟨π, u, e⟩
    cases π with
    | nil => simp [T.way] at e
    | cons s π =>
      cases s <;> simp only [T.way] at e
      · split at e
        · next t' h1 =>
          obtain ⟨ts, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
          simp only [Decls.parts, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h2
          obtain ⟨us, ⟨vs, a, b⟩, rfl⟩ := h2
          simp only [List.getElem?_map, Option.map_eq_some_iff] at h3
          obtain ⟨w, c, rfl⟩ := h3
          simp only [T.simple] at h
          have e1 : D.datas.getD k #[] = vs := by simp [Array.getD_eq_getD_getElem?, a]
          rw [e1, Array.all_eq_true_iff_forall_mem] at h
          have := List.all_eq_true.1 (h us (Array.mem_of_getElem? b)) w (List.mem_of_getElem? c)
          exact atom_owns (t := w.sub rs) (by cases w <;> first | exact this | rfl) ⟨π, u, e⟩
        · simp at e
      · simp at e
  | _ => exact atom_owns h
theorem prim_fresh {k : Prim} {ts : List T} {r : Nat} {u : T} (h : primOk P k ts t = true) (e : t.fresh = some (r, u)) : ¬ u.owns P.D := by
  obtain ⟨b, rfl⟩ : ∃ b, t = .ref b r u := by cases t <;> simp [T.fresh] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨_, rfl⟩
  have arr : ∀ {t : T}, t.atom = true → ¬ (T.arr t).owns P.D := fun h g => atom_owns h (arr_owns g)
  unfold primOk at h
  split at h
  case h_8 => split at h <;> simp [T.fresh] at h
  case h_9 =>
    exfalso; simp only [dotOk] at h
    split at h
    · split at h <;> simp at h
    · split at h <;> simp at h
    · simp at h
    · simp at h
    · simp at h
  case h_15 =>
    rename_i q; cases q
    split at h
    all_goals first | exact atom_owns rfl | (simp at h; done) | skip
    next k rs =>
    cases e2 : P.D.datas[k]? with
    | none => rw [e2] at h; exact Bool.noConfusion h
    | some vs =>
      rw [e2] at h
      obtain ⟨vs⟩ := vs
      match vs with
      | [] => exact Bool.noConfusion h
      | _ :: _ :: _ => exact Bool.noConfusion h
      | [ts] =>
        have h : (ts.all T.isNum && decide (rs = [])) = true := h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        refine simple_owns ?_
        simp only [T.simple, Array.getD_eq_getD_getElem?, e2, Option.getD_some]
        simp only [List.all_toArray, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true]
        intro t ht; have := h.1 t ht; cases t <;> first | rfl | simp [T.isNum] at this
  all_goals first
    | (rename_i q; cases q; done)
    | (rename_i q; cases q; exact arr rfl)
    | (simp at h; done)
    | (simp at h; rename_i t _; obtain ⟨rfl, h⟩ := h; simp [T.isNum] at h)

theorem leaf_keep [Fz] {W : World} (hW : W.Good K.P) (hf : K.fine = true) (hD : K.P.D.Fine) {x : At} (hx : Rel x θ d)
    (I : Inv K.P d (Fm θ Γ ρ Ks) s.mem G) (hl : ρ.length = Γ.length) {l : Leaf} (h : inferLeaf K.P x keep Γ l = some (t, Γ')) (hov : K.over Γ l = false)
    (hs : spend Γ Γ' o = some o') (J : Keeps K.P.D (por (Root o ρ) S) s) {v : V} {s' : St}
    (e : leaf K.P W θ n ρ { s with did := l.notes s.mem.length ++ s.did } l = (.ok v, s')) : Keeps K.P.D (por (One (K.quiet (.leaf l)) t v) (por (Root o' ρ) S)) s' := by
  have I0 := I.ops
  have sub1 : ∀ {j t Δ}, use K.P.D keep Γ j = some (t, Δ) → ∃ v, ρ[j]? = some v ∧ Inv K.P d (Fr [(t.sub θ, v)] (Fm θ Δ ρ Ks)) s.mem G := fun h => use_ok hD I0 hl h
  have subs : ∀ {js ts Δ}, uses K.P.D keep Γ js = some (ts, Δ) → ∃ vs, pick ρ js = some vs ∧ vs.length = ts.length ∧
    Inv K.P d (Fr ((ts.map (T.sub θ)).zip vs) (Fm θ Δ ρ Ks)) s.mem G := fun h => by simpa using uses_ok hD I0 hl h
  have two : ∀ {i j a b Δ}, uses K.P.D keep Γ [i, j] = some ([a, b], Δ) → ∃ v w, ρ[i]? = some v ∧ ρ[j]? = some w ∧
      Inv K.P d (Fr [(a.sub θ, v), (b.sub θ, w)] (Fm θ Δ ρ Ks)) s.mem G := by
    intro i j a b Δ h
    obtain ⟨vs, p, _, J⟩ := subs h
    obtain ⟨v, w, h1, h2, rfl⟩ := pick2 p
    exact ⟨v, w, h1, h2, J⟩
  have J1 : (∀ n, l.notes n = l.effs.map .eff) → Keeps K.P.D (por (Root o ρ) S) { s with did := l.notes s.mem.length ++ s.did } := by
    intro hn; rw [hn]; exact J.did fun e he => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 he; simp
  -- operands that own nothing
  have dull : ∀ {js ts}, uses K.P.D keep Γ js = some (ts, Γ') → (∀ t ∈ ts, ¬ t.owns K.P.D) → ∀ {S1 : Pool} {t v}, por (Root o ρ) S t v → t.owns K.P.D → por S1 (por (Root o' ρ) S) t v := by
    rintro js ts h1 h2 S1 t v (r | r) q
    · rcases spent h1 hs r with r | ⟨k, _, _, a, _⟩
      · exact .inr (.inl r)
      · exact absurd q (h2 t (List.mem_of_getElem? a))
    · exact .inr (.inr r)
  have one : ∀ {i t1}, use K.P.D keep Γ i = some (t1, Γ') → ∀ {v1}, ρ[i]? = some v1 → ∀ {S1 : Pool} {t v}, por (Root o ρ) S t v → por S1 (por (Root o' ρ) S) t v ∨ (t = t1 ∧ v = v1) := by
    rintro i t1 h1 v1 hv S1 t v (r | r)
    · rcases spent (uses_one h1) hs r with r | ⟨k, j, a, b, c⟩
      · exact .inl (.inr (.inl r))
      · cases k <;> simp at a b
        subst a b; rw [hv] at c; cases c; exact .inr ⟨rfl, rfl⟩
    · exact .inl (.inr (.inr r))
  have nil : uses K.P.D keep Γ [] = some ([], Γ) := rfl
  -- nothing in memory changes
  have still : ∀ {js ts}, (∀ n, l.notes n = l.effs.map .eff) → uses K.P.D keep Γ js = some (ts, Γ') → (∀ t ∈ ts, ¬ t.owns K.P.D) → ∀ {q t v},
      Keeps K.P.D (por (One q t v) (por (Root o' ρ) S)) { s with did := l.notes s.mem.length ++ s.did } := fun {_ _} a b c {_ _ _} => (J1 a).sub fun _ _ => dull b c
  cases l with
  | var i =>
    obtain ⟨w, a, _⟩ := sub1 h
    simp only [leaf, a] at e; cases e
    exact (J1 fun _ => rfl).sub fun t' v' r _ => (one h a r).elim id fun ⟨h1, h2⟩ => .inl ⟨rfl, h1, h2⟩
  | lit w g n =>
    simp only [inferLeaf] at h; split at h <;> simp at h; obtain ⟨rfl, rfl⟩ := h
    cases e; exact still (fun _ => rfl) nil (by simp)
  | bit b => simp [inferLeaf] at h; obtain ⟨rfl, rfl⟩ := h; cases e; exact still (fun _ => rfl) nil (by simp)
  | unit => simp [inferLeaf] at h; obtain ⟨rfl, rfl⟩ := h; cases e; exact still (fun _ => rfl) nil (by simp)
  | fn f k =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    obtain ⟨_, rfl, rfl⟩ := h; cases e; exact still (fun _ => rfl) nil (by simp)
  | ar o w g i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) h1 (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | cmp o w g i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) h1 (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | eqb o i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) h1 (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | cast chk w g w' g' i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | b2n w g i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | prim k js t' =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ts Δ h1 =>
      obtain ⟨⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
      obtain ⟨vs, a, hl', _⟩ := subs h1
      have ho : ∀ t ∈ ts, ¬ t.owns K.P.D := by
        intro t ht
        obtain ⟨k, hk, e1⟩ := List.getElem_of_mem ht
        have hk' : k < js.length := by rw [← (pick_get a).1, hl']; exact hk
        have := (uses_get h1).1 k js[k] t (List.getElem?_eq_getElem hk') (by rw [List.getElem?_eq_getElem hk, e1])
        simp only [Kept.over, List.any_eq_false] at hov
        have := hov js[k] (List.getElem_mem hk')
        rw [‹Γ[js[k]]? = _›] at this
        simp at this
        cases hq : t.lin K.holds with
        | false => exact lin_owns hf hq
        | true => exact simple_owns (this hq)
      have J2 := J1 fun _ => rfl
      simp only [leaf, a] at e
      split at e
      · next w m' e1 =>
        obtain ⟨g1, g2, _⟩ := hW _ _ _ _ _ _ _ _ h2 hl' e1
        have J2 := (J2.world (q := s.asked + 1) g1 g2)
        split at e
        · next r u hf' =>
          simp only [St.new] at e; cases e
          have no : ¬ (u.sub θ).owns K.P.D := fun h => prim_fresh h2 hf' (owns_sub.1 h)
          exact J2.new (es := []) (by simp) (fun h => absurd h no) (fun t v a b c => .inl ⟨t, v, dull h1 ho b c.owns, c⟩) (fun h => h.elim (fun h => by simp at h) (fun h => absurd h no))
        · cases e; exact J2.sub fun t v => dull h1 ho
      · cases e
  | mk k rs g js =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ps ts Δ h0 h1 =>
      obtain ⟨⟨rfl, _⟩, rfl, rfl⟩ := h
      obtain ⟨vs, a, hl', _⟩ := subs h1
      simp only [leaf, a] at e; cases e
      refine (J1 fun _ => rfl).mono ?_
      rintro t v a' (r | r) q
      · rcases spent_zip h1 hs a r with r | ⟨i, r1, r2⟩
        · exact ⟨t, v, .inr (.inl r), q⟩
        · obtain ⟨π, u, q1, q2⟩ := q
          exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, .part g i :: π, u, by simp [T.way, h0, r1, q1], by simp [V.at, nth_eq, r2, q2]⟩
      · exact ⟨t, v, .inr (.inr r), q⟩
  | weak u r i =>
    simp only [inferLeaf] at h
    split at h
    · next h1 =>
      split at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
    · simp at h
  | new q r t' i =>
    simp only [inferLeaf] at h
    split at h
    · next u Δ h1 =>
      split at h
      · simp at h
      · next c =>
        simp at c; obtain ⟨_, rfl⟩ := c
        obtain ⟨w, a, _⟩ := sub1 h1
        simp only [leaf, a, St.new] at e; cases e
        have fromv : ∀ {Δ' : Env}, Δ = Γ' → ∀ {S1 : Pool} t1 v1 a1, por (Root o ρ) S t1 v1 → Holds K.P.D t1 v1 a1 →
            (∃ t2 v2, por S1 (por (Root o' ρ) S) t2 v2 ∧ Holds K.P.D t2 v2 a1) ∨ Holds K.P.D (t'.sub θ) w a1 := by
          rintro _ rfl S1 t1 v1 a1 r q
          rcases one h1 a r with r | ⟨rfl, rfl⟩
          · exact .inl ⟨_, _, r, q⟩
          · exact .inr (holds_sub.2 q)
        split at h
        · next r =>
          split at h <;> simp at h
          obtain ⟨rfl, rfl⟩ := h
          have no : ¬ (t'.sub θ).owns K.P.D := fun h => lin_owns hf (by cases q <;> exact hov) (owns_sub.1 h)
          refine J.new (es := Leaf.notes (.new q (some r) t' i) _) ?_ (fun h => absurd h no) (fromv (Δ' := Δ) rfl) ?_
          · cases q <;> simp [Leaf.notes, Leaf.effs]
          · rintro (h | h)
            · cases q <;> simp [Leaf.notes, Leaf.effs] at h
            · exact absurd h no
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          refine J.new (es := Leaf.notes (.new q none t' i) _) ?_ (fun _ => rfl) (fromv (Δ' := Δ) rfl) ?_
          · cases q <;> simp [Leaf.notes, Leaf.effs]
          · intro h
            refine ⟨_, _, .inl ⟨?_, rfl, rfl⟩, [], t', rfl, rfl⟩
            cases q with
            | false => rfl
            | true =>
              rcases h with h | h
              · simp [Leaf.notes, Leaf.effs] at h
              · cases hq : t'.lin K.holds with
                | false => exact absurd (owns_sub.1 h) (lin_owns hf hq)
                | true => simp [Kept.quiet, hq]
    · simp at h
  | newArr q r t' i y =>
    simp only [inferLeaf] at h
    split at h
    · next Δ u h1 =>
      split at h
      · simp at h
      · next c =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨⟨_, Δ1⟩, h1, _, h2, e1, e2, e3⟩ := h1
        simp only at e1 e2 h2
        subst e1 e2 e3
        obtain ⟨w, a, I'⟩ := sub1 h1
        obtain ⟨x, rfl, _⟩ := (I'.at_ty (i := 0) rfl).1.num
        simp only [leaf, a] at e
        split at e
        · next hn hv =>
          cases hn
          simp only [St.new] at e; cases e
          have fromv : Δ1 = Γ' → ∀ {S1 : Pool} {t2 v2} t1 v1 a1, por (Root o ρ) S t1 v1 → Holds K.P.D t1 v1 a1 →
              (∃ t2 v2, por S1 (por (Root o' ρ) S) t2 v2 ∧ Holds K.P.D t2 v2 a1) ∨ Holds K.P.D t2 v2 a1 := by
            rintro rfl S1 _ _ t1 v1 a1 r q
            exact .inl ⟨_, _, dull (uses_one h1) (by simp; exact atom_owns rfl) r q.owns, q⟩
          split at h
          · next r =>
            split at h <;> simp at h
            obtain ⟨rfl, rfl⟩ := h
            have no : ¬ (T.arr (t'.sub θ)).owns K.P.D := fun h => lin_owns hf (by cases q <;> exact hov) (owns_sub.1 (arr_owns h))
            refine J.new (es := Leaf.notes (.newArr q (some r) t' i y) _) ?_ (fun h => absurd h no) (fromv rfl) ?_
            · cases q <;> simp [Leaf.notes, Leaf.effs]
            · rintro (h | h)
              · cases q <;> simp [Leaf.notes, Leaf.effs] at h
              · exact absurd h no
          · simp at h; obtain ⟨rfl, rfl⟩ := h
            refine J.new (es := Leaf.notes (.newArr q none t' i y) _) ?_ (fun _ => rfl) (fromv rfl) ?_
            · cases q <;> simp [Leaf.notes, Leaf.effs]
            · intro h
              refine ⟨_, _, .inl ⟨?_, rfl, rfl⟩, [], .arr t', rfl, rfl⟩
              cases q with
              | false => rfl
              | true =>
                rcases h with h | h
                · simp [Leaf.notes, Leaf.effs] at h
                · cases hq : t'.lin K.holds with
                  | false => exact absurd (owns_sub.1 (arr_owns h)) (lin_owns hf hq)
                  | true => simp [Kept.quiet, hq]
        · cases e
    · simp at h
  | arrOf r t' js =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ts Δ h1 =>
      obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, rfl, rfl⟩ := h
      obtain ⟨vs, a, hl', _⟩ := subs h1
      simp only [leaf, a, St.new] at e; cases e
      have no : ¬ t'.owns K.P.D := lin_owns hf hov
      have no' : ¬ (T.arr (t'.sub θ)).owns K.P.D := fun h => no (owns_sub.1 (arr_owns h))
      refine J.new (es := Leaf.notes (.arrOf r t' js) _) (by simp [Leaf.notes, Leaf.effs]) (fun h => absurd h no')
        (fun t v a b c => .inl ⟨t, v, dull h1 (fun t ht => c2 t ht ▸ no) b c.owns, c⟩) ?_
      rintro (h | h)
      · simp [Leaf.notes, Leaf.effs] at h
      · exact absurd h no'
  | str bs =>
    simp [inferLeaf] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [leaf, St.new] at e; cases e
    have no : ¬ (T.arr (.num 8 false)).owns K.P.D := fun h => atom_owns rfl (arr_owns h)
    refine J.new (es := Leaf.notes (.str bs) _) (by simp [Leaf.notes, Leaf.effs]) (fun h => absurd h no) (fun t v a b c => .inl ⟨t, v, dull nil (by simp) b c.owns, c⟩) ?_
    rintro (h | h)
    · simp [Leaf.notes, Leaf.effs] at h
    · exact absurd h no
  | load i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨_, rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | store i j =>
    simp only [inferLeaf] at h
    split at h
    · next h1 =>
      split at h <;> simp at h
      next c =>
        simp at c; obtain ⟨rfl, c2⟩ := c; obtain ⟨rfl, rfl⟩ := h
        have g := (uses_get h1).1 0 i _ rfl rfl
        simp only [Kept.over, g] at hov
        have no := lin_owns hf hov
        obtain ⟨v, w, a, b, I'⟩ := two h1
        rcases (I'.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e', _⟩
        · obtain ⟨w0, v0, lv, hm, _, _, at0, way, _⟩ := I'.leads
          obtain ⟨_, w1, w', _, h2, h3, _⟩ := I'.swap
          rw [hm] at h2; cases h2
          have pe := St.put_eq (s := { s with did := Leaf.notes (.store i j) s.mem.length ++ s.did }) hm h3
          simp only [leaf, a, b] at e; rw [pe] at e; cases e
          refine (J1 fun _ => rfl).write hm h3 at0 way (fun t v a b c => .inl ⟨t, v, dull h1 ?_ b c.owns, c⟩) (fun a h => absurd (owns_sub.1 h.owns) no) (fun a h => absurd (owns_sub.1 h.owns) no)
          simp; exact ⟨atom_owns rfl, no⟩
        · rw [← T.sized_sub (θ := θ), e'] at c2; simp [T.sized] at c2
    · simp at h
  | swap i j =>
    simp only [inferLeaf] at h
    split at h
    · next h1 =>
      split at h <;> simp at h
      next c =>
        simp at c; obtain ⟨rfl, c2⟩ := c; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, w, a, b, I'⟩ := two h1
        rcases (I'.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e', _⟩
        · obtain ⟨w0, v0, lv, hm, _, lk, at0, way, _⟩ := I'.leads
          obtain ⟨_, w1, w', _, h2, h3, _⟩ := I'.swap
          rw [hm] at h2; cases h2
          have pe := St.put_eq (s := { s with did := Leaf.notes (.swap i j) s.mem.length ++ s.did }) hm h3
          simp only [leaf, a, b, St.at_look, lk, at0] at e; rw [pe] at e; cases e
          refine (J1 fun _ => rfl).write hm h3 at0 way ?_ (fun a h => ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, holds_sub.1 h⟩) (fun a h q => I'.no_knot h q)
          rintro t v a' (r | r) q
          · rcases spent h1 hs r with r | ⟨k, n, r1, r2, r3⟩
            · exact .inl ⟨t, v, .inr (.inl r), q⟩
            · match k with
              | 0 => simp at r2; subst r2; exact absurd q.owns (atom_owns rfl)
              | 1 => simp at r1 r2; subst r1 r2; rw [b] at r3; cases r3; exact .inr (holds_sub.2 q)
              | k + 2 => simp at r1
          · exact .inl ⟨t, v, .inr (.inr r), q⟩
        · rw [← T.sized_sub (θ := θ), e'] at c2; simp [T.sized] at c2
    · simp at h
  | field i f =>
    simp only [inferLeaf] at h
    split at h
    · next h1 =>
      split at h
      · split at h
        · split at h <;> simp at h
          obtain ⟨rfl, rfl⟩ := h
          have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
          simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
        · simp at h
      · simp at h
    · simp at h
  | «at» i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) h1 (by simp; exact ⟨atom_owns rfl, atom_owns rfl⟩)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | len i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | slice i j k =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl⟩ := h
      have := @still _ _ (fun _ => rfl) h1 (by simp; exact ⟨atom_owns rfl, atom_owns rfl⟩)
      simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | grow i j y =>
    simp only [inferLeaf] at h
    split at h
    · next r t1 Δ u h1 =>
      split at h <;> simp at h
      next c =>
        subst c; obtain ⟨rfl, rfl⟩ := h
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨⟨_, _⟩, h1, _, h2, rfl, rfl, rfl⟩ := h1
        obtain ⟨v, w, a, b, I'⟩ := two h1
        obtain ⟨x, rfl, _⟩ := (I'.at_ty (i := 1) rfl).1.num
        rcases (I'.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, lv, way, _⟩ | ⟨_, _, _, _, rfl, _⟩
        · obtain ⟨w0, v0, _, hm, _, lk, at0, way, _⟩ := I'.leads
          simp only [leaf, a, b] at e
          split at e <;> try (cases e; done)
          next c' n' x' e1 e2 e3 =>
            cases e1; cases e2
            simp only [St.at_look, lk, V.at] at e
            split at e <;> try (cases e; done)
            next vs e4 =>
              simp at e4; subst e4
              rw [St.put_eq (s := { s with did := Leaf.notes (.grow i j y) s.mem.length ++ s.did }) (p := []) hm rfl] at e; cases e
              refine ((J1 fun _ => rfl).more hm (w1 := .arr _) ?_).sub fun t v => dull h1 (by simp; exact ⟨atom_owns rfl, atom_owns rfl⟩)
              rintro a ⟨π, u, q1, q2⟩
              refine ⟨π, u, q1, ?_⟩
              cases π with
              | nil => simp [V.at] at q2
              | cons s π =>
                cases s <;> simp only [V.at, nth_eq] at q2 ⊢
                · simp at q2
                · obtain ⟨z, z1, z2⟩ := Option.bind_eq_some_iff.1 q2
                  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 z1).1, z1]; exact z2
        · simp only [leaf, a, b] at e; split at e <;> first | (cases e; done) | (rename_i q _ _; cases q)
    · simp at h
  | through i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    all_goals
      next h1 =>
        obtain ⟨rfl, rfl⟩ := h
        have := @still _ _ (fun _ => rfl) (uses_one h1) (by simp; exact atom_owns rfl)
        simp only [leaf] at e; (repeat' split at e) <;> cases e <;> exact this
  | unbox i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨_, rfl, rfl⟩ := h
      obtain ⟨w, a, I'⟩ := sub1 h1
      obtain ⟨c, rfl, lv, e1, _⟩ := (I'.at_ty (i := 0) rfl).1.owned
      obtain ⟨w', hm, _, hw⟩ := look_cel I' lv
      simp only [leaf, a, St.at_look, hw, V.at] at e; cases e
      refine (J1 fun _ => rfl).free hm ?_ (fun a q => ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, holds_sub.1 (e1 ▸ q)⟩)
      intro t v a' r q
      rcases one h1 a r with r | ⟨rfl, rfl⟩
      · exact .inl ⟨t, v, r, q⟩
      · exact .inr (holds_own q)
  | renew t' i j y =>
    simp only [inferLeaf] at h
    split at h
    · next t1 Δ u h1 =>
      split at h <;> simp at h
      next c =>
        obtain ⟨e1, e2⟩ := c
        obtain ⟨e3, e4⟩ := h
        subst e1 e2 e3 e4
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨⟨_, Δ1⟩, h1, t', h2, e1, e2, e3⟩ := h1
        simp only at e1 e2 h2
        subst e1 e2 e3
        obtain ⟨v0, w0, a, b, I'⟩ := two h1
        obtain ⟨x, rfl, _⟩ := (I'.at_ty (i := 1) rfl).1.num
        obtain ⟨c, rfl, lv, tM, _⟩ := (I'.at_ty (i := 0) rfl).1.owned
        obtain ⟨w', hm, _, hw⟩ := look_cel I' lv
        simp only [leaf, a, b, St.at_look, hw, V.at] at e
        split at e <;> try (cases e; done)
        next c' n' z e1 e2 e3 =>
          cases e1; cases e2
          simp only [hw, V.at] at e
          split at e <;> try (cases e; done)
          next vs e4 =>
            cases e4
            simp only [St.new] at e; cases e
            have grown : ∀ {a}, Holds K.P.D (.arr (t'.sub θ)) (.arr vs) a → Holds K.P.D (.arr (t'.sub θ)) (.arr (vs ++ List.replicate (x.toNat - vs.length) z)) a := by
              rintro a ⟨π, u, q1, q2⟩
              refine ⟨π, u, q1, ?_⟩
              cases π with
              | nil => simp [V.at] at q2
              | cons s π =>
                cases s <;> simp only [V.at, nth_eq] at q2 ⊢
                · simp at q2
                · obtain ⟨z, z1, z2⟩ := Option.bind_eq_some_iff.1 q2
                  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 z1).1, z1]; exact z2
            have F : Keeps K.P.D (por (One false (.arr (t'.sub θ)) (.arr vs)) (por (Root o' ρ) S)) (s.free c) := by
              refine J.free hm ?_ (fun a q => ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, by have := tM ▸ q; simpa [T.sub] using this⟩)
              rintro t v a' (r | r) q
              · rcases spent h1 hs r with r | ⟨k, j', a1, b1, c1⟩
                · exact .inl ⟨t, v, .inr (.inl r), q⟩
                · match k with
                  | 0 =>
                    simp at a1 b1; subst a1 b1; rw [a] at c1; cases c1
                    exact .inr (holds_own q)
                  | 1 =>
                    have b1 : T.num 64 false = t := by simpa using b1
                    exact absurd (b1 ▸ q.owns) (atom_owns (t := .num 64 false) rfl)
                  | k + 2 => simp at a1
              · exact .inl ⟨t, v, .inr (.inr r), q⟩
            have len : (s.free c).mem.length = s.mem.length := by simp [St.free]
            have N := F.new (S' := por (One false (.own (.arr t')) (.ptr s.mem.length [])) (por (Root o' ρ) S)) (w := .arr (vs ++ List.replicate (x.toNat - vs.length) z)) (ty := .arr (t'.sub θ)) (r := 0)
              (es := Leaf.notes (.renew t' i j y) s.mem.length) (q := s.asked) (by simp [Leaf.notes, Leaf.effs, len]) (fun _ => rfl)
              (by
                rintro t v a' (⟨_, rfl, rfl⟩ | r) q
                · exact .inr (grown q)
                · exact .inl ⟨t, v, .inr r, q⟩)
              (fun _ => ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, [], .arr t', rfl, by simp [len, V.at]⟩)
            simpa [St.free, len, Kept.quiet] using N
    · simp at h
  | drop t' i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨w, a, I'⟩ := sub1 h1
      simp only [leaf, a] at e
      cases e1 : freeAll K.P.D n [(t'.sub θ, w)] { s with did := _ } with
      | none => rw [e1] at e; cases e
      | some r =>
        rw [e1] at e; simp only [Option.getD_some] at e; subst e
        refine (freeAll_keep (S := por (Root o' ρ) S) (r := (_, _)) I' e1 ?_).sub fun t v a _ => .inr a
        refine (J1 fun _ => rfl).mono ?_
        intro t v a' r q
        rcases one h1 a (S1 := fun _ _ => False) r with (r | r) | ⟨rfl, rfl⟩
        · exact r.elim
        · exact ⟨t, v, .inr r, q⟩
        · exact ⟨_, _, .inl (List.mem_singleton.2 rfl), holds_sub.2 q⟩
end Ki.Own
