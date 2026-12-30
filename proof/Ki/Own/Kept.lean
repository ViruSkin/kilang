import Ki.Own.Owed
/-!
# What a program makes on the heap is freed, or belongs to its result: the theorem

`checked_kept` and, for a function whose result holds no pointer, `checked_free`. See the head of `Keep.lean`.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false

variable {D : Decls} {S S' : Pool} {s : St} {P : Prog} {K : Kept} {m : Mem} {G : Gh} {d : Nat} {κ : Type} {Ks : κ → Option Sl} {θ : List Nat}
  {Γ Δ Γ' : Env} {ρ ρ0 ρ1 vs : List V} {o o' back : Owed} {t : T} {L : Option (List T)} {l l' : Option Owed} {q : Bool} {r : Res × St}

/-- What a part of a program comes to: everything has an owner, that is the result, a variable something is still to be used of, or one from outside (S). -/
def Aft (D : Decls) (q : Bool) (t : T) (ρ : List V) (L : Option (List T)) (back : Owed) (ρ0 : List V) (l : Option Owed) (S : Pool) (r : Res × St) : Prop := match r with
  | (.ok v, s') => ∃ o', l = some o' ∧ o'.length = ρ.length ∧ Keeps D (por (One q t v) (por (Root o' ρ) S)) s'
  | (.again vs, s') => ∃ ts, L = some ts ∧ Keeps D (por (Zip ts vs) (por (Root back ρ0) S)) s'
  | (.err _ _, s') => Heap D s'
  | _ => True

theorem Aft.weak (h : Aft D q t ρ L back ρ0 l S r) : Aft D false t ρ L back ρ0 l S r := by
  obtain ⟨r, s'⟩ := r
  cases r <;> simp only [Aft] at h ⊢ <;> try exact h
  obtain ⟨o', a, b, h⟩ := h
  exact ⟨o', a, b, h.sub fun t v h _ => h.imp (fun h => ⟨rfl, h.2⟩) id⟩
theorem Aft.imp (h : Aft D q t ρ L back ρ0 l S r) (g : ∀ o, l = some o → l' = some o) : Aft D q t ρ L back ρ0 l' S r := by
  obtain ⟨r, s'⟩ := r
  cases r <;> simp only [Aft] at h ⊢ <;> try exact h
  obtain ⟨o', a, b, h⟩ := h
  exact ⟨o', g _ a, b, h⟩
theorem pop_root {n : Nat} (h : pop n (some o) = some l) (hv : vs.length = n) : l = some (o.drop n) ∧ ∀ t v, Root o (vs ++ ρ) t v → Root (o.drop n) ρ t v := by
  simp only [pop] at h
  split at h <;> simp at h
  next c =>
    refine ⟨h.symm, ?_⟩
    rintro t v ⟨i, a, b⟩
    by_cases hi : i < n
    · have := List.all_eq_true.1 c (some t) (List.mem_of_getElem? (i := i) (by rw [List.getElem?_take_of_lt hi]; exact a))
      simp at this
    · refine ⟨i - n, by rw [List.getElem?_drop, show n + (i - n) = i by omega]; exact a, ?_⟩
      rw [List.getElem?_append_right (by omega), hv] at b; exact b
/-- Names end. -/
theorem Aft.pop {n : Nat} (h : Aft D q t (vs ++ ρ) L back ρ0 l S r) (p : Ki.Own.pop n l = some l') (hv : vs.length = n) : Aft D q t ρ L back ρ0 l' S r := by
  obtain ⟨r, s'⟩ := r
  cases r <;> simp only [Aft] at h ⊢ <;> try exact h
  obtain ⟨o', rfl, b, h⟩ := h
  obtain ⟨rfl, g⟩ := pop_root (ρ := ρ) p hv
  exact ⟨_, rfl, by simp at b ⊢; omega, h.sub fun t v h _ => h.imp id fun h => h.imp (g t v) id⟩
theorem Aft.leave {s' : St} {r : Res} (h : Aft D q t ρ L back ρ0 l S (r, s')) (hd : 0 < d) : Aft D q t ρ L back ρ0 l S (r, s'.leave d) := by
  cases r <;> simp only [Aft] at h ⊢ <;> try exact h
  · obtain ⟨o', a, b, h⟩ := h; exact ⟨o', a, b, h.leave hd⟩
  · exact Heap.leave h hd
  · obtain ⟨ts, a, h⟩ := h; exact ⟨ts, a, h.leave hd⟩
theorem both_left {a b : Option Owed} (h : both a b = some l) (o : Owed) (e : a = some o) : l = some o := by
  subst e; cases b with
  | none => simp [both] at h; exact h.symm
  | some b => simp only [both] at h; split at h <;> simp at h; exact h.symm
theorem both_right {a b : Option Owed} (h : both a b = some l) (o : Owed) (e : b = some o) : l = some o := by
  subst e; cases a with
  | none => simp [both] at h; exact h.symm
  | some a => simp only [both] at h; split at h <;> simp at h
              next c => subst c; exact h.symm

/-- New variables: what is to be used of them. -/
theorem push_root {ts : List T} (hf : K.fine = true) (hv : vs.length = ts.length) {t v} (h : por (Zip ts vs) (por (Root o ρ) S) t v) (w : t.owns K.P.D) :
    por (Root (ts.map K.heed ++ o) (vs ++ ρ)) S t v := by
  rcases h with ⟨i, a, b⟩ | ⟨i, a, b⟩ | h
  · have hi := (List.getElem?_eq_some_iff.1 a).1
    exact .inl ⟨i, by rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, a, Option.map_some, heed_owns hf w], by rw [List.getElem?_append_left (by omega)]; exact b⟩
  · exact .inl ⟨ts.length + i, by rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left]; exact a,
      by rw [List.getElem?_append_right (by omega), hv, Nat.add_sub_cancel_left]; exact b⟩
  · exact .inr h
theorem root_none {w : V} {t v} (h : por (Root o ρ) S t v) : por (Root (none :: o) (w :: ρ)) S t v := h.imp (fun ⟨i, a, b⟩ => ⟨i + 1, by simpa using a, by simpa using b⟩) id
theorem back_root (h : o = List.replicate (o.length - back.length) none ++ back) (e : o.length = (ρ1 ++ ρ0).length) (eb : back.length = ρ0.length) {t v}
    (r : Root o (ρ1 ++ ρ0) t v) : Root back ρ0 t v := by
  obtain ⟨i, a, b⟩ := r
  have hn : o.length - back.length = ρ1.length := by simp at e; omega
  rw [h, hn] at a
  by_cases hi : i < ρ1.length
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_replicate] at a; split at a <;> simp at a
  · rw [List.getElem?_append_right (by simpa using hi), List.length_replicate] at a
    rw [List.getElem?_append_right (by omega)] at b
    exact ⟨_, a, b⟩

/-- Of a value made of parts, the parts own what it owns. -/
theorem holds_parts {k g : Nat} {rs : List Nat} {ts : List T} (hp : D.parts k rs g = some ts) (h : Holds D (.data k rs) (.data g vs) a) :
    ∃ (i : Nat) (t : T) (v : V), ts[i]? = some t ∧ vs[i]? = some v ∧ Holds D t v a := by
  obtain ⟨π, u, x, y⟩ := h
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
        · next t' x1 => exact ⟨i, t', w, x1, y1, π, u, x, y2⟩
        · simp at x
      · simp at y

/-- What was found of the arm for variant g. -/
theorem owe_arm {x : At} {keep : Nat} {R : List T} {F : List String} {w : T → T} {dd : Option (Option Owed)} : ∀ {vs0 : List (List T)} {arms : Arms} {g : Nat} {us : List T} {a : Option E} {l : Option Owed},
    K.oweArms x keep Γ L R F back o w dd vs0 arms = some l → vs0[g]? = some us → arms.get g = some a → match a with
      | some b => ∃ l1 l2, K.owe x keep (fresh (us.map w) ++ Γ) L R F back ((us.map w).map K.heed ++ o) b = some l1 ∧ pop us.length l1 = some l2 ∧ ∀ o', l2 = some o' → l = some o'
      | none => ∃ l1, dd = some l1 ∧ (∀ o', l1 = some o' → l = some o') ∧ (K.skips vs0 arms = false → ∀ t ∈ us, t.lin K.holds = false)
  | [], _, g, us, _, _, _, h, _ => by simp at h
  | _ :: _, .nil, g, us, _, _, _, _, h => by simp [Arms.get] at h
  | ts :: vs0, .arm b r, g, us, a, l, h, hu, ha => by
    rw [Kept.oweArms] at h
    split at h
    · next l1 m e1 e2 =>
      obtain ⟨l2, p1, p2⟩ := Option.bind_eq_some_iff.1 h
      cases g with
      | zero => simp [Arms.get] at hu ha; subst hu ha; exact ⟨l1, l2, e1, p1, both_left p2⟩
      | succ g =>
        have := owe_arm e2 (by simpa using hu) (by simpa [Arms.get] using ha)
        cases a with
        | some b => obtain ⟨x1, x2, a1, a2, a3⟩ := this; exact ⟨x1, x2, a1, a2, fun o e => both_right p2 o (a3 o e)⟩
        | none => obtain ⟨x1, a1, a2, a3⟩ := this; exact ⟨x1, a1, fun o e => both_right p2 o (a2 o e), by simpa [Kept.skips] using a3⟩
    · simp at h
  | ts :: vs0, .skip r, g, us, a, l, h, hu, ha => by
    unfold Kept.oweArms at h
    split at h
    · next l1 m e2 =>
      cases g with
      | zero =>
        simp [Arms.get] at hu ha; subst hu ha
        exact ⟨l1, rfl, both_left h, fun h t ht => by simp [Kept.skips] at h; exact h.1 t ht⟩
      | succ g =>
        have := owe_arm e2 (by simpa using hu) (by simpa [Arms.get] using ha)
        cases a with
        | some b => obtain ⟨x1, x2, a1, a2, a3⟩ := this; exact ⟨x1, x2, a1, a2, fun o e => both_right h o (a3 o e)⟩
        | none => obtain ⟨x1, a1, a2, a3⟩ := this; exact ⟨x1, a1, fun o e => both_right h o (a2 o e), fun h => a3 (by simp [Kept.skips] at h; exact h.2)⟩
    · simp at h

set_option maxHeartbeats 3200000 in
theorem owe_ok [Fz] {W : World} (hW : W.Good K.P) (hc : W.Calm K.P) (hP : K.P.check = true) (hK : K.check = true) : ∀ n,
    (∀ {κ : Type} (Ks : κ → Option Sl) x θ d ρ s e keep Γ L R F t Γ' G back o l ρ1 ρ0 (S : Pool), infer K.P x keep Γ L R F e = some (t, Γ') → Rel x θ d → keep ≤ Γ.length →
      ρ.length = Γ.length → Marks d Ks → Inv K.P d (Fm θ Γ ρ Ks) s.mem G → K.owe x keep Γ L R F back o e = some l → o.length = ρ.length → ρ = ρ1 ++ ρ0 → back.length = ρ0.length →
      Keeps K.P.D (por (Root o ρ) S) s → Aft K.P.D (K.quiet e) t ρ L back ρ0 l S (eval K.P W n d θ ρ s e)) ∧
    (∀ {κ : Type} (Ks : κ → Option Sl) x θ d ρ s b Γ ts vs R F t Γ' G o l l' (S : Pool), infer K.P x Γ.length (fresh ts ++ Γ) (some ts) R F b = some (t, Γ') → Rel x θ d →
      ρ.length = Γ.length → vs.length = ts.length → Marks d Ks → Inv K.P d (Fm θ (fresh ts ++ Γ) (vs ++ ρ) Ks) s.mem G →
      K.owe x Γ.length (fresh ts ++ Γ) (some ts) R F o (ts.map K.heed ++ o) b = some l → pop ts.length l = some l' → o.length = ρ.length →
      Keeps K.P.D (por (Zip ts vs) (por (Root o ρ) S)) s → Aft K.P.D false t ρ none [] [] l' S (rounds K.P W n d θ ρ s vs b)) ∧
    (∀ {κ : Type} (Ks : κ → Option Sl) d s f rs vs g G (S : Pool), K.P.fns[f]? = some g → rs.length = g.sig.rn → (∀ r ∈ rs, r ≤ d) → (∀ a b, (a, b) ∈ g.sig.outl → rg rs a ≤ rg rs b) →
      vs.length = g.sig.ps.length → Marks d Ks → Inv K.P d (Fr ((g.sig.ps.map (T.sub rs)).zip vs) Ks) s.mem G → Keeps K.P.D (por (Zip g.sig.ps vs) S) s →
      Aft K.P.D false g.sig.out [] none [] [] (some []) S (run K.P W n d s f rs vs)) := by
  have hP' := hP
  simp only [Prog.check, Bool.and_eq_true] at hP'
  have hD : K.P.D.Fine := Decls.ok_fine hP'.1
  have hK' := hK
  simp only [Kept.check, Bool.and_eq_true] at hK'
  have hf := hK'.1
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intros; rw [eval]; trivial
    · intros; rw [rounds]; trivial
    · intros; rw [run]; trivial
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    obtain ⟨gev, gro, gru⟩ := all_ok hW hc hP n
    refine ⟨?_, ?_, ?_⟩
    · intro κ Ks x θ d ρ s0 e keep Γ L R F t Γ' G back o l ρ1 ρ0 S h hx hk hl hKs I0 ho lo hρ hb J0
      obtain ⟨s, hs, I, J⟩ : ∃ s, s0.note = s ∧ Inv K.P d (Fm θ Γ ρ Ks) s.mem G ∧ Keeps K.P.D (por (Root o ρ) S) s := ⟨_, rfl, I0, J0.note⟩
      clear I0 J0
      have uses1 : ∀ {js ts Δ}, uses K.P.D keep Γ js = some (ts, Δ) → ∃ vs, pick ρ js = some vs ∧ vs.length = ts.length ∧
          Inv K.P d (Fr ((ts.map (T.sub θ)).zip vs) (Fm θ Δ ρ Ks)) s.mem G := fun h => by simpa using uses_ok hD I.ops hl h
      -- (operands: what is still to be used of the variables, and what the operands own)
      have ops : ∀ {js ts Δ o1 vs}, uses K.P.D keep Γ js = some (ts, Δ) → spend Γ Δ o = some o1 → pick ρ js = some vs → Keeps K.P.D (por (Zip ts vs) (por (Root o1 ρ) S)) s :=
        fun a b c => J.sub fun t v h _ => h.elim (fun h => (spent_zip a b c h).elim (fun h => .inr (.inl h)) .inl) (fun h => .inr (.inr h))
      cases e with
      | leaf l0 =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · rw [h] at ho
          simp only at ho
          split at ho <;> simp at ho
          next hov =>
            obtain ⟨o1, h1, rfl⟩ := ho
            obtain ⟨_, _, g2⟩ := leaf_ok (s := { s with did := l0.notes s.mem.length ++ s.did }) (n := n) hW hc hD hx I hl h
            cases e : leaf K.P W θ n ρ { s with did := l0.notes s.mem.length ++ s.did } l0 with
            | mk r s' =>
              rw [e] at g2
              cases r with
              | ok v => exact ⟨o1, rfl, by rw [(spend_get h1).1, lo], leaf_keep hW hf hD hx I hl h (by simpa using hov) h1 J e⟩
              | err | again => exact g2.elim
              | _ => trivial
        · simp at h
      | bind a b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next t1 Γ1 h1 =>
          split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          next t2 Γ2 h2 =>
            obtain ⟨rfl, rfl⟩ := h
            have s1 := infer_same a h1 hk
            simp only [h1] at ho
            cases e1 : K.owe x keep Γ none R F [] o a with
            | none => simp [e1] at ho
            | some l1 =>
              have A := ev Ks x θ d ρ s a keep Γ none R F t1 Γ1 G [] o l1 ρ [] S h1 hx hk hl hKs I e1 lo (by simp) rfl J
              obtain ⟨g1, G1, g2⟩ := gev Ks x θ d ρ s a keep Γ none R F t1 Γ1 G h1 hx hk hl hKs I
              split
              · next v s' e =>
                rw [e] at g2 A
                obtain ⟨o1, rfl, lo1, A⟩ := A
                simp only [e1] at ho
                obtain ⟨l2, h3, h4⟩ := Option.bind_eq_some_iff.1 ho
                have B := ev Ks x θ d (v :: ρ) s' b keep _ L R F t2 Γ2 G1 back _ l2 (v :: ρ1) ρ0 S h2 hx (by simp [s1.1]; omega) (by simp [s1.1, hl]) hKs g2 h3 (by simp [lo1]) (by simp [hρ]) hb
                  (A.sub fun t v' h w => by
                    rcases h with ⟨a1, rfl, rfl⟩ | h
                    · exact .inl ⟨0, by simp [a1, heed_owns hf w], rfl⟩
                    · exact h.imp (fun ⟨i, a, b⟩ => ⟨i + 1, by simpa using a, by simpa using b⟩) id)
                exact (Aft.pop (vs := [v]) B h4 rfl).weak
              · next r hr =>
                revert A g2 hr
                generalize eval K.P W n d θ ρ s a = r
                obtain ⟨r, s'⟩ := r
                cases r with
                | ok v => intro _ _ hr; exact absurd rfl (hr v s')
                | err u v => intro A _ _; exact A
                | again vs => rintro ⟨_, h, _⟩; simp at h
                | _ => intros; trivial
        · simp at h
      | ite i a b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next h0 =>
          split at h
          · next t1 Γ1 t2 Γ2 h1 h2 =>
            split at h <;> simp at h
            next e =>
              obtain ⟨rfl, rfl⟩ := h; subst e
              split at ho
              · next l1 l2 e1 e2 =>
                have hi : i < ρ.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h0).1
                have h3 := I.ty (.inl i) ⟨ρ[i], .bool, none⟩ (by simp only [Sum.elim_inl]; rw [fr_get h0 (List.getElem?_eq_getElem hi)]; rfl)
                obtain ⟨v, hv⟩ := h3.1.bool
                simp only at hv
                rw [List.getElem?_eq_getElem hi, hv]
                cases v
                · exact ((ev Ks x θ d ρ s b keep Γ L R F t1 Γ2 G back o l2 ρ1 ρ0 S h2 hx hk hl hKs I e2 lo hρ hb J).imp (both_right ho)).weak
                · exact ((ev Ks x θ d ρ s a keep Γ L R F t1 Γ1 G back o l1 ρ1 ρ0 S h1 hx hk hl hKs I e1 lo hρ hb J).imp (both_left ho)).weak
              · simp at ho
          · simp at h
        · simp at h
      | loop js b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next ts Γ1 h1 =>
          split at h
          · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
            next t1 Γ2 h2 =>
              obtain ⟨rfl, rfl⟩ := h
              have s1 := uses_same h1
              obtain ⟨vs, p, l', I'⟩ := uses1 h1
              simp only [h1] at ho
              split at ho
              · next o1 h3 =>
                obtain ⟨l1, h4, h5⟩ := Option.bind_eq_some_iff.1 ho
                simp only [p]
                have := ro Ks x θ d ρ s b Γ1 ts vs R F t1 Γ2 G o1 l1 l S h2 hx (by rw [hl, s1.1]) l' hKs (I'.push hD l') h4 h5 (by rw [(spend_get h3).1, lo]) (ops h1 h3 p)
                revert this
                generalize rounds K.P W n d θ ρ s vs b = r
                obtain ⟨r, s'⟩ := r
                cases r with
                | again vs => rintro ⟨_, h, _⟩; simp at h
                | _ => intro h; exact h
              · simp at ho
          · simp at h
        · simp at h
      | recur js t0 =>
        unfold infer at h; rw [eval, hs]
        rw [Kept.owe] at ho
        cases L with
        | none => simp at h
        | some ts =>
          cases h1 : uses K.P.D keep Γ js with
          | none => simp [h1] at h
          | some p =>
            obtain ⟨us, Γ1⟩ := p
            simp only [h1] at h ho
            split at h <;> simp at h
            next e =>
              subst e
              obtain ⟨vs, p, l', _⟩ := uses1 h1
              split at ho
              · next o1 h3 =>
                split at ho <;> simp at ho
                next c =>
                  simp only [p]
                  refine ⟨ts, rfl, (ops h1 h3 p).sub fun t v h _ => h.imp id fun h => h.imp (fun h => ?_) id⟩
                  rw [hρ] at h
                  exact back_root c (by rw [(spend_get h3).1, lo, hρ]) hb h
              · simp at ho
      | call f rs js =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next g ts Γ1 h0 h1 =>
          split at h <;> simp at h
          next c =>
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨vs, p, l', I'⟩ := uses1 h1
            simp only [callOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
            obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, _⟩, c4⟩ := c
            simp only [h1, Option.map_eq_some_iff] at ho
            obtain ⟨o1, h3, rfl⟩ := ho
            simp only [p]
            have := ru (Fm θ Γ1 ρ Ks) d s f (rs.map (rg θ)) vs g G (por (Root o1 ρ) S) h0 (by simp [c1]) (by intro r hr; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr; exact rg_le hx.le r)
              (by intro a b e; rw [← rg_rg, ← rg_rg]; exact hx.over (c4 _ e)) (by rw [l', ← c3]; simp) (hKs.fm hx.le) (by rw [← subs_sub, c3]; exact I')
              ((ops h1 h3 p).mono fun t v a h w => by
                rcases h with ⟨i, a1, a2⟩ | h
                · rw [← c3, List.getElem?_map, Option.map_eq_some_iff] at a1
                  obtain ⟨t', a1, rfl⟩ := a1
                  exact ⟨t', v, .inl ⟨i, a1, a2⟩, holds_sub.1 w⟩
                · exact ⟨t, v, .inr h, w⟩)
            revert this
            generalize run K.P W n d s f (rs.map (rg θ)) vs = r
            obtain ⟨r, s'⟩ := r
            cases r with
            | again vs => rintro ⟨_, h, _⟩; simp at h
            | ok v =>
              rintro ⟨_, e, _, h⟩
              cases e
              refine ⟨o1, rfl, by rw [(spend_get h3).1, lo], h.mono fun t v' a h w => ?_⟩
              rcases h with ⟨_, rfl, rfl⟩ | ⟨i, a1, _⟩ | h
              · exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, holds_sub.2 w⟩
              · simp at a1
              · exact ⟨_, _, .inr h, w⟩
            | err => intro h; exact h
            | _ => intro _; trivial
        · simp at h
      | callv i rs js =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next k ts Γ1 h0 h1 =>
          split at h
          · next g h3 =>
            split at h <;> simp at h
            next c =>
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨vs, p, l', I'⟩ := uses1 h1
              simp only [callOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
              obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, _⟩, c4⟩ := c
              have hi : i < ρ.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h0).1
              have h4 := I.ty (.inl i) ⟨ρ[i], .fn k, none⟩ (by simp only [Sum.elim_inl]; rw [fr_get h0 (List.getElem?_eq_getElem hi)]; rfl)
              obtain ⟨f, g', hv, h5, h6⟩ := h4.1.func
              simp only at hv
              rw [h3] at h6; cases h6
              simp only [h1, Option.map_eq_some_iff] at ho
              obtain ⟨o1, h3, rfl⟩ := ho
              rw [List.getElem?_eq_getElem hi, hv]
              simp only [p]
              have := ru (Fm θ Γ1 ρ Ks) d s f (rs.map (rg θ)) vs g' G (por (Root o1 ρ) S) h5 (by simp [c1]) (by intro r hr; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr; exact rg_le hx.le r)
                (by intro a b e; rw [← rg_rg, ← rg_rg]; exact hx.over (c4 _ e)) (by rw [l', ← c3]; simp) (hKs.fm hx.le) (by rw [← subs_sub, c3]; exact I')
                ((ops h1 h3 p).mono fun t v a h w => by
                  rcases h with ⟨i, a1, a2⟩ | h
                  · rw [← c3, List.getElem?_map, Option.map_eq_some_iff] at a1
                    obtain ⟨t', a1, rfl⟩ := a1
                    exact ⟨t', v, .inl ⟨i, a1, a2⟩, holds_sub.1 w⟩
                  · exact ⟨t, v, .inr h, w⟩)
              revert this
              generalize run K.P W n d s f (rs.map (rg θ)) vs = r
              obtain ⟨r, s'⟩ := r
              cases r with
              | again vs => rintro ⟨_, h, _⟩; simp at h
              | ok v =>
                rintro ⟨_, e, _, h⟩
                cases e
                refine ⟨o1, rfl, by rw [(spend_get h3).1, lo], h.mono fun t v' a h w => ?_⟩
                rcases h with ⟨_, rfl, rfl⟩ | ⟨i, a1, _⟩ | h
                · exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, holds_sub.2 w⟩
                · simp at a1
                · exact ⟨_, _, .inr h, w⟩
              | err => intro h; exact h
              | _ => intro _; trivial
          · simp at h
        · simp at h
      | sw r kk i arms e t0 =>
        have arm : ∀ {Γ1 : Env} {w : T → T} {vs0 : List (List T)} {g : Nat} {us : List T} {vs : List V} {a : Option E} {o1 od : Owed}, Same K.P.D keep Γ Γ1 → o1.length = ρ.length → od.length = ρ.length →
            inferArms K.P x keep Γ1 L R F w t0 (infer K.P x keep Γ1 L R F e) vs0 arms = some Γ' → vs0[g]? = some us → vs.length = us.length →
            K.oweArms x keep Γ1 L R F back o1 w (K.owe x keep Γ1 L R F back od e) vs0 arms = some l →
            Inv K.P d (Fr (((us.map w).map (T.sub θ)).zip vs) (Fm θ Γ1 ρ Ks)) s.mem G → arms.get g = some a →
            (a.isSome → Keeps K.P.D (por (Zip (us.map w) vs) (por (Root o1 ρ) S)) s) →
            (a = none → ((K.skips vs0 arms = false → ∀ t ∈ us, t.lin K.holds = false) → Keeps K.P.D (por (Root od ρ) S) s)) →
            Aft K.P.D false t0 ρ L back ρ0 l S (match a with | some b => eval K.P W n d θ (vs ++ ρ) s b | none => eval K.P W n d θ ρ s e) := by
          intro Γ1 w vs0 g us vs a o1 od s1 lo1 lod h1 h2 l' ho I' ha j1 j2
          have hk1 : keep ≤ Γ1.length := s1.1 ▸ hk
          obtain ⟨o', a1, a2⟩ := (inferArms_same arms h1 hk1 (fun u Δ hd => infer_same e hd hk1)).2 g us h2
          rw [ha] at a1; cases a1
          have a3 := owe_arm ho h2 ha
          cases a with
          | some b =>
            obtain ⟨Δ, b1, _, _⟩ := a2
            obtain ⟨l1, l2, c1, c2, c3⟩ := a3
            have B := ev Ks x θ d (vs ++ ρ) s b keep _ L R F t0 Δ G back _ l1 (vs ++ ρ1) ρ0 S b1 hx (by simp; omega) (by simp [fresh_len, l', s1.1, hl]) hKs (I'.push hD (by simp [l'])) c1
              (by simp [l', lo1]) (by simp [hρ]) hb ((j1 rfl).sub fun t v h w => push_root hf (by simp [l']) h w)
            exact ((B.pop c2 l').imp c3).weak
          | none =>
            obtain ⟨Δ, b1, _⟩ := a2
            obtain ⟨l1, c1, c2, c3⟩ := a3
            exact ((ev Ks x θ d ρ s e keep Γ1 L R F t0 Δ G back od l1 ρ1 ρ0 S b1 hx hk1 (by rw [hl, s1.1]) hKs (Inv.push (ts := []) (vs := []) hD I'.drop rfl) c1 lod hρ hb (j2 rfl c3)).imp c2).weak
        have find : ∀ {k rs g ts vs0}, K.P.D.datas[k]? = some vs0 → K.P.D.parts k rs g = some ts → ∃ us, vs0.toList[g]? = some us ∧ ts = us.map (T.sub rs) := by
          intro k rs g ts vs0 a b
          simp only [Decls.parts, a, Option.bind_some, Option.map_eq_some_iff] at b
          obtain ⟨us, b1, b2⟩ := b
          exact ⟨us, by simpa using b1, b2.symm⟩
        have got : ∀ {Γ1 : Env} {w : T → T} {vs0 : List (List T)} {g : Nat} {us : List T}, keep ≤ Γ1.length →
            inferArms K.P x keep Γ1 L R F w t0 (infer K.P x keep Γ1 L R F e) vs0 arms = some Γ' → vs0[g]? = some us → ∃ o, arms.get g = some o := by
          intro Γ1 w vs0 g us hk1 h1 h2
          obtain ⟨o, a, _⟩ := (inferArms_same arms h1 hk1 (fun u Δ hd => infer_same e hd hk1)).2 g us h2
          exact ⟨o, a⟩
        rw [infer] at h
        rw [Kept.owe] at ho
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
                simp only [h1] at ho
                split at ho
                · next o1 h4 =>
                  simp only [show K.P.D.datas.getD k #[] = vs0 by simp [Array.getD_eq_getD_getElem?, h2]] at ho
                  have s1 := use_same h1
                  have lo1 : o1.length = ρ.length := by rw [(spend_get h4).1, lo]
                  obtain ⟨v, a, I'⟩ := use_ok hD I.ops hl h1
                  simp only [List.nil_append] at I'
                  obtain ⟨g, vs, ts, rfl, hp, l', _⟩ := (I'.at_ty (i := 0) rfl).1.made
                  obtain ⟨us, hu, rfl⟩ := find h2 hp
                  obtain ⟨a', ha⟩ := got (s1.1 ▸ hk) h3 hu
                  have hp' : K.P.D.parts k rs g = some (us.map (T.sub rs)) := by
                    simp only [Decls.parts, h2, Option.bind_some, Option.map_eq_some_iff]; exact ⟨us, by simpa using hu, rfl⟩
                  -- (what the value owned its parts do)
                  have parts : ∀ {t v a}, por (Root o ρ) S t v → Holds K.P.D t v a → (∃ t' v', por (Root o1 ρ) S t' v' ∧ Holds K.P.D t' v' a) ∨
                      ∃ (i : Nat) (u : T) (w : V), us[i]? = some u ∧ vs[i]? = some w ∧ Holds K.P.D (u.sub rs) w a := by
                    rintro t v a' (r | r) q
                    · rcases spent (uses_one h1) h4 r with r | ⟨k', j, r1, r2, r3⟩
                      · exact .inl ⟨t, v, .inl r, q⟩
                      · cases k' <;> simp at r1 r2
                        subst r1 r2; rw [a] at r3; cases r3
                        obtain ⟨i, t', w, q1, q2, q3⟩ := holds_parts hp' q
                        rw [List.getElem?_map, Option.map_eq_some_iff] at q1
                        obtain ⟨u, q1, rfl⟩ := q1
                        exact .inr ⟨i, u, w, q1, q2, q3⟩
                    · exact .inl ⟨t, v, .inr r, q⟩
                  have := arm (vs := vs) (a := a') s1 lo1 (by split <;> assumption) h3 hu (by simpa using l') ho (by rw [subs_sub]; exact I'.parts hp l') ha
                    (fun _ => J.mono fun t v a h q => by
                      rcases parts h q with ⟨t', v', x, y⟩ | ⟨i, u, w, x, y, z⟩
                      · exact ⟨t', v', .inr x, y⟩
                      · exact ⟨_, w, .inl ⟨i, by rw [List.getElem?_map, x]; rfl, y⟩, z⟩)
                    (fun _ nl => by
                      split
                      · exact J
                      · next c =>
                        refine J.mono fun t v a h q => ?_
                        rcases parts h q with h | ⟨i, u, w, x, y, z⟩
                        · exact h
                        · exact absurd (owns_sub.1 z.owns) (lin_owns hf (nl (by simpa using c) u (List.mem_of_getElem? x))))
                  have ha := (arm_get (n := vs.length) h2 hu (by simpa using l')).trans ha
                  simp only [a, ha]
                  cases a' <;> exact this
                · simp at ho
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
                simp only [h1] at ho
                split at ho
                · next o1 h4 =>
                  simp only [show K.P.D.datas.getD k #[] = vs0 by simp [Array.getD_eq_getD_getElem?, h2]] at ho
                  have s1 := use_same h1
                  have lo1 : o1.length = ρ.length := by rw [(spend_get h4).1, lo]
                  obtain ⟨v, a', I'⟩ := use_ok hD I.ops hl h1
                  simp only [List.nil_append] at I'
                  have J1 : Keeps K.P.D (por (Root o1 ρ) S) s := J.sub fun t v h w => h.imp (fun r => by
                    rcases spent (uses_one h1) h4 r with r | ⟨k', j, r1, r2, r3⟩
                    · exact r
                    · cases k' <;> simp at r1 r2
                      subst r2; exact absurd w (atom_owns rfl)) id
                  rcases (I'.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
                  · obtain ⟨g, vs, ts, h5, hp, l', I'⟩ := I'.split
                    obtain ⟨us, hu, rfl⟩ := find h2 hp
                    obtain ⟨a1, ha⟩ := got (s1.1 ▸ hk) h3 hu
                    have := arm (vs := (List.range vs.length).map fun i => .ptr c (p ++ [.part g i])) (a := a1) s1 lo1 lo1 h3 hu (by simpa using l') ho (by
                      simpa [List.map_map, Function.comp_def, T.sub, T.sub_sub] using I') ha (fun _ => J1.sub fun _ _ h _ => .inr h) (fun _ _ => J1)
                    have ha := (arm_get (n := vs.length) h2 hu (by simpa using l')).trans ha
                    simp only [a', St.at_look, h5, ha]
                    cases a1 <;> exact this
                  · simp [T.sub] at e
                · simp at ho
            · simp at h
          · simp at h
        · simp at h
      | raise i u t0 =>
        rw [eval, hs]
        split
        · exact J.heap
        · trivial
      | «try» u a b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next t1 Γ1 h1 =>
          split at h
          · next t2 Γ2 h2 =>
            split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
            next e =>
              obtain ⟨rfl, rfl⟩ := h; subst e
              split at ho
              · next l1 l2 e1 e2 =>
                obtain ⟨l3, h3, h4⟩ := Option.bind_eq_some_iff.1 ho
                have A := ev Ks x θ d ρ s a Γ.length Γ none (u :: R) F t1 Γ1 G [] o l1 ρ [] S h1 hx (Nat.le_refl _) hl hKs I e1 lo (by simp) rfl J
                obtain ⟨g1, G1, g2⟩ := gev Ks x θ d ρ s a Γ.length Γ none (u :: R) F t1 Γ1 G h1 hx (Nat.le_refl _) hl hKs I
                split
                · next u' v s' e =>
                  rw [e] at g2 A
                  obtain ⟨g3, g4, g5⟩ := g2
                  rw [hide_full] at g5
                  split
                  · next e =>
                    subst e
                    have B := ev Ks x θ d (v :: ρ) s'.catch b keep _ L R F t1 Γ2 G1 back _ l2 (v :: ρ1) ρ0 S h2 hx (by simp; omega) (by simp [hl]) hKs g5 e2 (by simp [lo]) (by simp [hρ]) hb (Heap.catch A)
                    exact ((Aft.pop (vs := [v]) B h3 rfl).imp (both_right h4)).weak
                  · exact A
                · next r hr =>
                  revert A hr
                  generalize eval K.P W n d θ ρ s a = r
                  obtain ⟨r, s'⟩ := r
                  cases r with
                  | ok v => intro A _; exact (A.imp (both_left h4)).weak
                  | err u v => intro _ hr; exact absurd rfl (hr u v s')
                  | again vs => rintro ⟨_, h, _⟩; simp at h
                  | _ => intros; trivial
              · simp at ho
          · simp at h
        · simp at h
      | halt t0 => rw [eval, hs]; trivial
      | region b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next st =>
          obtain ⟨w1, w2⟩ := stay_within st
          split at h
          · next t1 Γ1 h1 =>
            split at h <;> simp at h
            next ut =>
              obtain ⟨rfl, rfl⟩ := h
              rw [← hx.len] at w1
              have I' : Inv K.P (d + 1) (Fm (θ ++ [d + 1]) Γ ρ Ks) s.mem G := by simp only [Fm, fr_app w1]; exact I.enter
              have := ev Ks _ _ (d + 1) ρ s b keep Γ L R F t1 Γ1 G back o l ρ1 ρ0 S h1 hx.deeper hk hl (fun i s κ u a b => by have := hKs i s κ u a b; omega) I' ho lo hρ hb J
              exact this.weak.leave (Nat.succ_pos _)
          · simp at h
        · simp at h
      | borrow u i b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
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
                  simp only [h0, hm] at ho
                  obtain ⟨l1, h3, h4⟩ := Option.bind_eq_some_iff.1 ho
                  rw [← hx.len] at w1 hm
                  have hi' : i < ρ.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h0).1
                  have I' := I.borrowed hD hx h0 hm hi' w1
                  have B := ev Ks _ _ (d + 1) (ρ[i] :: ρ) s b keep _ L R F t1 Γ1 G back _ l1 (ρ[i] :: ρ1) ρ0 S h1 hx.deeper (by simp; omega) (by simp [hl])
                    (fun i s κ u a b => by have := hKs i s κ u a b; omega) I' h3 (by simp [lo]) (by simp [hρ]) hb (J.sub fun t v h _ => root_none h)
                  rw [List.getElem?_eq_getElem hi']
                  exact (Aft.pop (vs := [ρ[i]]) B h4 rfl).weak.leave (Nat.succ_pos _)
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      | split i j b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next u r t0 Γ1 h1 =>
          split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
          next t1 Γ2 h2 =>
            obtain ⟨rfl, rfl⟩ := h
            have s1 := uses_same h1
            have hk1 : keep ≤ Γ1.length := s1.1 ▸ hk
            obtain ⟨vs, p, _, I'⟩ := uses1 h1
            obtain ⟨a, w, a1, a2, rfl⟩ := pick2 p
            obtain ⟨y, rfl, _⟩ := (I'.at_ty (i := 1) rfl).1.num
            obtain ⟨c, o0, m, e, hh⟩ := Inv.halves hD (by simpa [T.sub] using I')
            simp only [h1] at ho
            split at ho
            · next o1 h3 =>
              obtain ⟨l1, h4, h5⟩ := Option.bind_eq_some_iff.1 ho
              simp only [a1, a2, e]
              split
              · next hm =>
                have J1 : Keeps K.P.D (por (Root o1 ρ) S) s := (ops h1 h3 p).sub fun t v h w => by
                  rcases h with ⟨k, x1, _⟩ | h
                  · match k with
                    | 0 => simp at x1; subst x1; exact absurd w (atom_owns rfl)
                    | 1 => simp at x1; subst x1; exact absurd w (atom_owns rfl)
                    | k + 2 => simp at x1
                  · exact h
                have B := ev Ks x θ d ([.cut c o0 y.toNat, .cut c (o0 + y.toNat) (m - y.toNat)] ++ ρ) s b keep _ L R F t1 Γ2 G back _ l1 ([.cut c o0 y.toNat, .cut c (o0 + y.toNat) (m - y.toNat)] ++ ρ1) ρ0 S
                  h2 hx (by simp; omega) (by simp [fresh, s1.1, hl]) hKs
                  (Inv.push (ts := [.ref u r (.arr t0), .ref u r (.arr t0)]) hD (by simpa [T.sub] using hh _ hm) rfl) h4 (by simp [(spend_get h3).1, lo]) (by simp [hρ]) hb
                  (J1.sub fun t v h _ => root_none (root_none h))
                exact (Aft.pop B h5 rfl).weak
              · trivial
            · simp at ho
        · simp at h
      | par js ks us a b =>
        rw [infer] at h; rw [eval, hs]
        rw [Kept.owe] at ho
        split at h
        · next st =>
          rw [Bool.and_eq_true] at st
          have w0 := (stay_within st.1).1
          rw [← hx.len] at w0
          have one : ∀ {js zs : List Nat} {e : E} {Γ1 Δ : Env} {s : St} {G : Gh} {o : Owed} {l : Option Owed}, infer K.P { x with n := x.n + 1 } keep (seen K.P.D x.n js zs Γ1) none [] F e = some (.unit, Δ) →
              Within θ.length Γ1 → Γ1.length = Γ.length → Inv K.P d (Fm θ Γ1 ρ Ks) s.mem G →
              K.owe { x with n := x.n + 1 } keep (seen K.P.D x.n js zs Γ1) none [] F [] o e = some l → o.length = ρ.length → Keeps K.P.D (por (Root o ρ) S) s →
              Good K.P d θ ρ Ks keep Γ L R F .unit (after K.P.D js zs Γ1 Δ) s.did (match eval K.P W n (d + 1) (θ ++ [d + 1]) ρ s e with | (r, s) => (r, s.leave (d + 1))) ∧
              Aft K.P.D false .unit ρ none [] [] l S (match eval K.P W n (d + 1) (θ ++ [d + 1]) ρ s e with | (r, s) => (r, s.leave (d + 1))) := by
            intro js zs e Γ1 Δ s G o l h1 w1 e1 I ho lo J
            have I2 := I.part w1 js zs
            rw [hx.len] at I2
            have l' := infer_same e h1 (by rw [seen_len, e1]; exact hk)
            have hK1 : Marks (d + 1) (Aside K.P.D d js zs θ Γ1 ρ Ks) :=
              Marks.fm (fun i s κ u a b => by have := hKs i s κ u a b; omega) hx.deeper.le
            have A := ev (Aside K.P.D d js zs θ Γ1 ρ Ks) _ _ (d + 1) ρ s e keep _ none [] F .unit Δ G [] o l ρ [] S h1 hx.deeper (by rw [seen_len, e1]; exact hk)
              (by rw [seen_len, hl, e1]) hK1 I2 ho lo (by simp) rfl J
            obtain ⟨g1, G1, g2⟩ := gev (Aside K.P.D d js zs θ Γ1 ρ Ks) _ _ (d + 1) ρ s e keep _ none [] F .unit Δ G h1 hx.deeper (by rw [seen_len, e1]; exact hk)
              (by rw [seen_len, hl, e1]) hK1 I2
            revert g1 g2 A
            generalize eval K.P W n (d + 1) (θ ++ [d + 1]) ρ s e = r0
            obtain ⟨r, s2⟩ := r0
            intro A g1 g2
            refine ⟨⟨g1, G1.leave d, ?_⟩, A.weak.leave (Nat.succ_pos _)⟩
            cases r with
            | ok v =>
              have hv := (g2.ty (.inl 0) ⟨v, .unit, none⟩ rfl).1
              have J0 : Inv K.P (d + 1) (Fm (θ ++ [d + 1]) Δ ρ (Aside K.P.D d js zs θ Γ1 ρ Ks)) s2.mem G1 :=
                Inv.cutv (A := []) (us := []) (vs := [v]) (Δ := fresh [.unit] ++ _) (ρ := ρ) hD g2 rfl .refl
              have J1 := Inv.join hD J0 I.dz w1 (by rw [hx.len]; exact l') hx.le hKs (fun i s e => (I.ty (.inr i) s e).2)
              have hv' : Has K.P (G1.leave d) v .unit := by cases hv; constructor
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
              simp only [h1] at ho
              cases e1 : K.owe { x with n := x.n + 1 } keep (seen K.P.D x.n ks us Γ) none [] F [] o a with
              | none => simp [e1] at ho
              | some la =>
                obtain ⟨⟨_, G1, g2⟩, A⟩ := one h1 w0 rfl I e1 lo J
                split
                · next v s' e =>
                  rw [e] at g2 A
                  obtain ⟨o1, rfl, lo1, A⟩ := A
                  simp only [e1] at ho
                  have I' := Inv.cutv (A := []) (us := []) (vs := [v]) (ρ := ρ) (Δ := fresh [.unit] ++ _) hD g2 rfl .refl
                  have B := (one h2 (w0.le l1.le) l1.1 I' ho lo1 (A.sub fun t v h w => by
                    rcases h with ⟨_, rfl, _⟩ | h
                    · exact absurd w (atom_owns rfl)
                    · exact h)).2
                  revert B
                  generalize eval K.P W n (d + 1) (θ ++ [d + 1]) ρ (s'.leave (d + 1)) b = r
                  obtain ⟨r, s'⟩ := r
                  cases r with
                  | again vs => rintro ⟨_, h, _⟩; simp at h
                  | _ => intro h; exact h
                · next r s' hr e =>
                  rw [e] at A
                  cases r with
                  | ok v => exact (hr v rfl).elim
                  | again vs => obtain ⟨_, h, _⟩ := A; simp at h
                  | _ => exact A
            · simp at h
          · simp at h
        · simp at h
    · intro κ Ks x θ d ρ s b Γ ts vs R F t Γ' G o l l' S h hx hl hv hKs I ho hp lo J
      rw [rounds]
      have hd : (hide Γ.length (fresh ts ++ Γ)).drop vs.length = Γ := by rw [hv, ← fresh_len (ts := ts), hide_drop, hide_full]
      have A := ev Ks x θ d (vs ++ ρ) s b Γ.length _ (some ts) R F t Γ' G o _ l vs ρ S h hx (by simp) (by simp [fresh_len, hv, hl]) hKs I ho (by simp [hv, lo]) rfl lo
        (J.sub fun t v h w => push_root hf hv h w)
      obtain ⟨g1, G1, g2⟩ := gev Ks x θ d (vs ++ ρ) s b Γ.length _ (some ts) R F t Γ' G h hx (by simp) (by simp [fresh_len, hv, hl]) hKs I
      split
      · next us s' e =>
        rw [e] at g2 A
        obtain ⟨ts', e1, g3, g4⟩ := g2
        cases e1
        obtain ⟨_, e1, A⟩ := A
        cases e1
        rw [ite_eq_left (g3.trans hv.symm)]
        exact ro Ks x θ d ρ s' b Γ ts us R F t Γ' G1 o l l' S h hx hl g3 hKs (Inv.cutv hD g4 g3 (by rw [hd]; exact .refl)) ho hp lo A
      · next r hr =>
        revert A hr
        generalize eval K.P W n d θ (vs ++ ρ) s b = r
        obtain ⟨r, s'⟩ := r
        cases r with
        | again us => intro _ hr; exact absurd rfl (hr us s')
        | ok v => intro A _; exact (Aft.pop A hp hv).weak
        | err u v => intro A _; exact A
        | _ => intros; trivial
    · intro κ Ks d s f rs vs g G S hf' hr hle hout hv hKs I J
      rw [run]
      simp only [hf']
      rw [ite_eq_left hv]
      have hg := hP'.2
      rw [Array.all_eq_true_iff_forall_mem] at hg
      have hg := hg g (Array.mem_of_getElem? hf')
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      have hk := hK'.2
      rw [Array.all_eq_true_iff_forall_mem] at hk
      have hk := hk g (Array.mem_of_getElem? hf')
      simp only [Kept.fn] at hk
      split at h3
      · next t Γ1 h4 =>
        simp at h3; obtain ⟨rfl, _⟩ := h3
        have hx : Rel ⟨g.sig.rn, g.sig.rn, g.sig.outl⟩ rs d := ⟨hr, Nat.le_refl _, hle, fun a b h1 h2 _ => by simp at h1 h2; omega, fun a b e => by
          have := List.all_eq_true.1 h2 _ e; simp at this; exact ⟨this.1, this.2, hout a b e⟩⟩
        have I' := (I.empty hD).push hD hv
        simp only [List.append_nil] at I'
        have key : ∀ l, K.owe ⟨g.sig.rn, g.sig.rn, g.sig.outl⟩ 0 (fresh g.sig.ps) none g.sig.errs g.sig.effs [] (g.sig.ps.map K.heed) g.body = some l →
            Aft K.P.D (K.quiet g.body) g.sig.out vs none [] [] l S (eval K.P W n d rs vs s g.body) := fun l ho =>
          ev Ks _ rs d vs s g.body 0 _ none g.sig.errs g.sig.effs _ Γ1 G [] _ l vs [] S h4 hx (Nat.zero_le _) (by simp [fresh_len, hv]) hKs I' ho (by simp [hv]) (by simp) rfl
            (J.sub fun t v h w => by
              have := push_root (o := []) (ρ := []) hf hv (h.imp id fun h => .inr h) w
              simpa using this)
        cases ho : K.owe ⟨g.sig.rn, g.sig.rn, g.sig.outl⟩ 0 (fresh g.sig.ps) none g.sig.errs g.sig.effs [] (g.sig.ps.map K.heed) g.body with
        | none => simp [ho] at hk
        | some l =>
          have A := key l ho
          split
          · trivial
          · next r hr =>
            revert A hr
            generalize eval K.P W n d rs vs s g.body = r
            obtain ⟨r, s'⟩ := r
            cases r with
            | again us => intro _ hr; exact absurd rfl (hr us s')
            | ok v =>
              rintro ⟨o', rfl, _, A⟩ _
              simp only [ho, List.all_eq_true] at hk
              refine ⟨[], rfl, rfl, A.sub fun t v h _ => ?_⟩
              rcases h with h | ⟨i, a, _⟩ | h
              · exact .inl ⟨rfl, h.2⟩
              · have := hk _ (List.mem_of_getElem? a); simp at this
              · exact .inr (.inr h)
            | err u v => intro A _; exact A
            | _ => intros; trivial
      · simp at h3

/-- A function that is accepted, given numbers (and other values with no arrows in them) in an empty memory, has come to the result v. Then each cell that was made for an owner is freed;
or it was there when an error was caught last (what was alive when it was raised, code that `kic` writes there frees); or a way through owners leads to it from the result,
or from a cell that was there when that error was caught. -/
theorem checked_kept {W : World} (hP : K.P.check = true) (hK : K.check = true) (hW : W.Good K.P) (n : Nat) (f : Nat) (g : Fn) (vs : List V)
    (hf : K.P.fns[f]? = some g) (hr : g.sig.rn = 0) (hl : vs.length = g.sig.ps.length) (ho : ∀ a b, (a, b) ∈ g.sig.outl → a = b)
    (hv : ∀ (i : Nat) t v, g.sig.ps[i]? = some t → vs[i]? = some v → t.flat = true ∧ ∀ G, Has K.P G v t) {v : V} {s : St}
    (e : run K.P W n 0 ⟨[], 0, []⟩ f [] vs = (.ok v, s)) (c : Nat) (h : .own c ∈ s.did) :
    (∃ k, s.mem[c]? = some k ∧ k.v = none) ∨ c < old s.did ∨ ∃ a, (a < old s.did ∨ Holds K.P.D g.sig.out v a) ∧ Path (Edge K.P.D s.mem) a c := by
  let _ : Fz := Fz.none
  have I := Inv.start (P := K.P) (ps := g.sig.ps) hv
  have J : Keeps K.P.D (por (Zip g.sig.ps vs) fun _ _ => False) ⟨[], 0, []⟩ := ⟨⟨by simp, by simp⟩, fun c ⟨k, a, _⟩ => by simp at a⟩
  have A := (owe_ok hW (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h) hP hK n).2.2 (fun _ : Empty => none) 0 ⟨[], 0, []⟩ f [] vs g _ (fun _ _ => False) hf (by simp [hr]) (by simp)
    (fun a b e => by rw [ho a b e]; exact Nat.le_refl _) hl (fun i => i.elim) I J
  rw [e] at A
  obtain ⟨_, e1, _, A⟩ := A
  cases e1
  obtain ⟨k, a, _⟩ := A.heap.own c h
  cases hk : k.v with
  | none => exact .inl ⟨k, a, hk⟩
  | some w =>
    by_cases hc : c < old s.did
    · exact .inr (.inl hc)
    · obtain ⟨a', x, y⟩ := A.held c ⟨k, a, by simp [hk], by omega, .inl h⟩
      refine .inr (.inr ⟨a', x.imp id ?_, y⟩)
      rintro ⟨t', v', (⟨_, rfl, rfl⟩ | ⟨i, z, _⟩ | z), w⟩
      · exact w
      · simp at z
      · exact z.elim

/-- So when no error was caught and the result holds no pointer, all that was made for an owner is freed. -/
theorem checked_free {W : World} (hP : K.P.check = true) (hK : K.check = true) (hW : W.Good K.P) (n : Nat) (f : Nat) (g : Fn) (vs : List V)
    (hf : K.P.fns[f]? = some g) (hr : g.sig.rn = 0) (hl : vs.length = g.sig.ps.length) (ho : ∀ a b, (a, b) ∈ g.sig.outl → a = b)
    (hv : ∀ (i : Nat) t v, g.sig.ps[i]? = some t → vs[i]? = some v → t.flat = true ∧ ∀ G, Has K.P G v t) {v : V} {s : St}
    (e : run K.P W n 0 ⟨[], 0, []⟩ f [] vs = (.ok v, s)) (hn : ∀ n, .caught n ∉ s.did) (hg : g.sig.out.flat = true) (c : Nat) (h : .own c ∈ s.did) :
    ∃ k, s.mem[c]? = some k ∧ k.v = none := by
  have z : old s.did = 0 := by have := old_app (es := s.did) (did := []) fun e he n hh => hn n (hh ▸ he); simpa [old] using this
  rcases checked_kept hP hK hW n f g vs hf hr hl ho hv e c h with h | h | ⟨a, h | ⟨π, u, h, _⟩, _⟩
  · exact h
  · omega
  · omega
  · let _ : Fz := Fz.none
    have := flat_way hg h; simp [T.pt] at this
end Ki.Own
