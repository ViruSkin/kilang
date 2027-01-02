import Ki.Code.Checked
/-!
`step` asks the world for what it does not say: what the system answers, what a piece gives, what it leaves behind in its registers. A run of the machine in which these answers are
whatever they are, each time others, is a run in one world: for what went on before (`Io.did`) is never the same twice (`one_world`). So what `code_right` says for every world
holds for it.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code

/-- What the world answers. -/
structure World where
  os : List Event → W × (Nat → BitVec 8)
  left : List Event → W → W

def Mem.in (m : Mem) (w : World) : Mem := { m with io := { m.io with os := w.os, left := w.left } }
def State.in (s : State) (w : World) : State := { s with mem := s.mem.in w }
def Out.in (w : World) : Out → Out
  | .next s => .next (s.in w)
  | o => o

/-- The two worlds answer alike after d. -/
def Agree1 (w w' : World) (d : List Event) : Prop := w'.os d = w.os d ∧ w'.left d = w.left d

theorem in_r (s : State) (w : World) : (s.in w).r = s.r := rfl
theorem in_mem (s : State) (w : World) : (s.in w).mem = s.mem.in w := rfl
theorem in_byte (m : Mem) (w : World) : (m.in w).byte = m.byte := rfl
theorem in_in (s : State) (w w' : World) : (s.in w).in w' = s.in w' := rfl
theorem ite_in {c : Prop} [Decidable c] (w : World) (a b : Out) : (if c then a else b).in w = if c then a.in w else b.in w := by split <;> rfl

theorem ite_in' {c : Prop} {i : Decidable c} (w : World) (a b : Out) : (@ite _ c i a b).in w = @ite _ c i (a.in w) (b.in w) := ite_in w a b
theorem ite_then {c : Prop} {i1 i2 : Decidable c} {a a' b b' : Out} (h : a = a') (g : ¬ c → b = b') : @ite _ c i1 a b = @ite _ c i2 a' b' := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc, h]
  · rw [ite_eq_right hc, ite_eq_right hc, g hc]

theorem ld_in (m : Mem) (w : World) (a : W) (n : Nat) : ld (m.in w) a n = ld m a n := ld_congr fun _ _ => rfl
theorem move_in' (w : World) (n : Nat) : ∀ (m : Mem) (d s : W), (m.in w).move n d s = (m.move n d s).in w := by
  induction n with
  | zero => intro m d s; rfl
  | succ n ih => intro m d s; simp only [Mem.move, ld_in]; exact ih (st m d 1 (ld m s 1)) _ _

theorem bytes_in (m : Mem) (w : World) (a : W) (n : Nat) : (m.in w).bytes a n = m.bytes a n := rfl
theorem text_in (m : Mem) (w : World) (a : W) : (m.in w).text a = m.text a := rfl

theorem move_io' (n : Nat) : ∀ (m : Mem) (d s : W), (m.move n d s).io = m.io := by
  induction n with
  | zero => intro m d s; rfl
  | succ n ih => intro m d s; exact ih _ _ _

theorem cons_ne (e : Event) (l : List Event) : e :: l ≠ l := fun h => by have := congrArg List.length h; simp at this

/-- A call of the system in another world that answers it alike. -/
theorem sys_world (m : Mem) (w w' : World) (nr a b c d : W) (h : ∀ v M, (m.in w).sys nr a b c d = some (v, M) → Agree1 w w' M.io.did) :
    (m.in w').sys nr a b c d = ((m.in w).sys nr a b c d).map fun p => (p.1, p.2.in w') := by
  have key : ∀ (e : Event) (v : W) (M : Mem), (m.in w).sys nr a b c d = some (v, M) → M.io.did = e :: m.io.did → ((m.in w').told e).answer = ((m.in w).told e).answer := fun e v M g hd => by
    have := (h v M g).1; rw [hd] at this; exact this
  clear h
  unfold Mem.sys at key ⊢
  simp only [bytes_in, text_in] at key ⊢
  by_cases h1 : nr = 1
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 0
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 3
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 231
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 217
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 257
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 263
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 5
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 521
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl (by split <;> rfl)]; split <;> rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 9
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl (by split <;> rfl)]; split <;> rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 25
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl (by split <;> rfl)]; split <;> rfl
  simp only [ite_eq_right h1] at key ⊢
  by_cases h1 : nr = 28 ∧ c = 16
  · simp only [ite_eq_left h1] at key ⊢; rw [key _ _ _ rfl rfl]; rfl
  simp only [ite_eq_right h1]; rfl
theorem sys_did (m : Mem) (nr a b c d : W) {v : W} {M : Mem} (h : m.sys nr a b c d = some (v, M)) : ∃ e, M.io = (m.told e).io := by
  unfold Mem.sys at h
  dsimp only at h
  by_cases h1 : nr = 1
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 0
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 3
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 231
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 217
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 257
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 263
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 5
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 521
  · rw [ite_eq_left h1] at h; cases h; split <;> exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 9
  · rw [ite_eq_left h1] at h; cases h; split <;> exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 25
  · rw [ite_eq_left h1] at h; cases h; split <;> exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  by_cases h1 : nr = 28 ∧ c = 16
  · rw [ite_eq_left h1] at h; cases h; exact ⟨_, rfl⟩
  rw [ite_eq_right h1] at h; clear h1
  cases h

/-- A step in another world that answers alike what is asked in it, if anything is. -/
theorem step_world (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) (w w' : World)
    (h : ∀ t, step code k (s.in w) = .next t → t.mem.io.did ≠ s.mem.io.did → Agree1 w w' t.mem.io.did) : step code k (s.in w') = (step code k (s.in w)).in w' := by
  unfold step at h ⊢
  simp only [show ∀ w, (s.in w).pc = s.pc from fun _ => rfl] at h ⊢
  cases hc : code s.pc with
  | none => rfl
  | some i =>
    obtain ⟨i, nx⟩ := i
    rw [hc] at h
    dsimp only at h ⊢
    cases i with
    | sys =>
      simp only [in_r, in_mem] at h ⊢
      cases hw : words s.r with
      | none => rfl
      | some q =>
        obtain ⟨nr, a, b, c, d⟩ := q
        rw [hw] at h
        simp only at h ⊢
        have g : ∀ v M, ((s.mem.in w).sys nr a b c d) = some (v, M) → Agree1 w w' M.io.did := fun v M e => by
          have := h _ (by rw [e])
          obtain ⟨ev, he⟩ := sys_did _ _ _ _ _ _ e
          refine this ?_
          simp only [he]; exact cons_ne _ _
        rw [sys_world _ _ _ _ _ _ _ _ g]
        cases e : (s.mem.in w).sys nr a b c d with
        | none => rfl
        | some p =>
          obtain ⟨v, M⟩ := p
          have ww : M.io.left = w.left := by obtain ⟨ev, he⟩ := sys_did _ _ _ _ _ _ e; rw [he]; rfl
          simp only [Option.map_some, Out.in, State.in, Mem.in, (g v M e).2, ww]
    | svc =>
      simp only [in_r, in_mem] at h ⊢
      cases hw : words (view true s.r) with
      | none => rfl
      | some q =>
        obtain ⟨nr, a, b, c, d⟩ := q
        rw [hw] at h
        simp only at h ⊢
        have g : ∀ v M, ((s.mem.in w).sys nr a b c d) = some (v, M) → Agree1 w w' M.io.did := fun v M e => by
          have := h _ (by rw [e])
          obtain ⟨ev, he⟩ := sys_did _ _ _ _ _ _ e
          refine this ?_
          simp only [he]; exact cons_ne _ _
        rw [sys_world _ _ _ _ _ _ _ _ g]
        cases e : (s.mem.in w).sys nr a b c d with
        | none => rfl
        | some p => rfl
    | piece i =>
      simp only [in_r, in_mem, in_byte] at h ⊢
      refine Eq.trans ?_ (ite_in' w' _ _).symm; refine ite_then rfl fun h1 => ?_
      refine Eq.trans ?_ (ite_in' w' _ _).symm; refine ite_then rfl fun h2 => ?_
      have g : Agree1 w w' ((s.mem.in w).asked i ((pieceRegs i).map s.r)).io.did := h _ ((ite_eq_right h1).trans (ite_eq_right h2)) (cons_ne _ _)
      clear h
      generalize (pieceRegs i).map s.r = ws at g ⊢
      have ea : ((s.mem.in w').asked i ws).answer = ((s.mem.in w).asked i ws).answer := g.1
      have eg : ((s.mem.in w').asked i ws).gives i ws = ((s.mem.in w).asked i ws).gives i ws := by
        unfold Mem.gives; rw [ea]; rfl
      have el : ((s.mem.in w').asked i ws).io.left = w'.left := rfl
      have el' : ((s.mem.in w).asked i ws).io.left = w.left := rfl
      have ed : ((s.mem.in w').asked i ws).io.did = ((s.mem.in w).asked i ws).io.did := rfl
      have g2 : w'.left ((s.mem.in w).asked i ws).io.did = w.left ((s.mem.in w).asked i ws).io.did := g.2
      simp only [Out.in, State.in, in_mem, eg, el, el', ed, g2]
      refine congrArg Out.next (congrArg (State.mk _ _ _) (Mem.ext' (fun x => ?_) rfl))
      show (if _ then _ else _) = (if _ then _ else _)
      split
      · rfl
      · unfold Mem.after; split
        · show (if _ then _ else _) = (if _ then _ else _); rw [ea]; rfl
        · rfl
    | movs =>
      dsimp only
      rw [ite_in]
      refine ite_then rfl fun _ => ?_
      simp only [Out.in, State.in, move_in']; rfl
    | jcc | jca | set | cset | carry => cases hf : s.fl <;> simp only [State.in, hf] <;> rfl
    | slot n c =>
      dsimp only
      rw [ite_in]
      refine ite_then rfl fun _ => ?_
      have e : ∀ w : World, (if n = 0 then (s.in w).mem else st (s.in w).mem ((s.in w).r 4 - BitVec.ofNat 64 n) 8 ((s.in w).r 22)) = (if n = 0 then s.mem else st s.mem (s.r 4 - BitVec.ofNat 64 n) 8 (s.r 22)).in w := fun w => by
        split <;> rfl
      simp only [e, ld_in]; rfl
    | load | pop | ret | absload | fsload => dsimp only; rw [ite_in]; simp only [Out.in, State.in, ld_in]; rfl
    | store | push | call | callr => dsimp only; rw [ite_in]; rfl
    | _ => first | rfl | (dsimp only; rw [ite_in]; rfl)

/-- After a step the program knows no more than before of what the world is, and at most one thing more went on. -/
theorem step_did {code : Nat → Option (Ins × Nat)} {k : Stack} {s t : State} (h : step code k s = .next t) : t.mem.io = s.mem.io ∨ ∃ e, t.mem.io = (s.mem.told e).io := by
  unfold step at h
  cases hc : code s.pc with
  | none => rw [hc] at h; cases h
  | some i =>
    obtain ⟨i, nx⟩ := i
    rw [hc] at h
    dsimp only at h
    cases i with
    | sys | svc =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hs
          cases h
          exact .inr (sys_did _ _ _ _ _ _ hs)
    | piece i =>
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      · cases h; exact .inr ⟨_, rfl⟩
    | movs => dsimp only at h; split at h <;> cases h; exact .inl (move_io' _ _ _ _)
    | slot n c => dsimp only at h; split at h <;> cases h; dsimp only; split <;> exact .inl rfl
    | jcc | jca | set | cset | carry => dsimp only at h; split at h <;> cases h; exact .inl rfl
    | _ => dsimp only at h; first | (cases h; done) | (cases h; exact .inl rfl) | (split at h <;> cases h; exact .inl rfl)

/-- From s the machine may come to t: in some world its step leads there, or it leads nowhere in any. -/
def Goes (code : Nat → Option (Ins × Nat)) (k : Stack) (s t : State) : Prop := ∃ w, step code k (s.in w) = .next (t.in w)
def Ends (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) : Prop := ∀ w t, step code k (s.in w) ≠ .next t
def Follows (code : Nat → Option (Ins × Nat)) (k : Stack) (s t : State) : Prop := Goes code k s t ∨ Ends code k s

section
variable {code : Nat → Option (Ins × Nat)} {k : Stack} {σ : Nat → State}

theorem goes_did {s t : State} (h : Goes code k s t) : t.mem.io.did = s.mem.io.did ∨ ∃ e, t.mem.io.did = e :: s.mem.io.did := by
  obtain ⟨w, h⟩ := h
  rcases step_did h with h | ⟨e, h⟩
  · exact .inl (show (t.in w).mem.io.did = _ by rw [h]; rfl)
  · exact .inr ⟨e, show (t.in w).mem.io.did = _ by rw [h]; rfl⟩

theorem grows {i : Nat} : ∀ n, (∀ j, i ≤ j → j < i + n → Goes code k (σ j) (σ (j + 1))) → (σ i).mem.io.did.length ≤ (σ (i + n)).mem.io.did.length := by
  intro n
  induction n with
  | zero => intro _; exact Nat.le_refl _
  | succ n ih =>
    intro h
    refine Nat.le_trans (ih fun j h1 h2 => h j h1 (by omega)) ?_
    rcases goes_did (h (i + n) (by omega) (by omega)) with g | ⟨e, g⟩ <;> rw [show i + (n + 1) = i + n + 1 by omega, g]
    · exact Nat.le_refl _
    · exact Nat.le_succ _

/-- The answer is given in the step from σ n. -/
def Asks (code : Nat → Option (Ins × Nat)) (k : Stack) (σ : Nat → State) (d : List Event) (n : Nat) : Prop :=
  (∀ i ≤ n, Goes code k (σ i) (σ (i + 1))) ∧ (σ (n + 1)).mem.io.did = d ∧ (σ (n + 1)).mem.io.did ≠ (σ n).mem.io.did

theorem asks_lt {d : List Event} {a b : Nat} (ha : Asks code k σ d a) (hb : Asks code k σ d b) : ¬ a < b := by
  intro h
  have g := grows (code := code) (k := k) (σ := σ) (i := a + 1) (b - (a + 1)) fun j _ h2 => hb.1 j (by omega)
  rw [show a + 1 + (b - (a + 1)) = b by omega, ha.2.1] at g
  rcases goes_did (hb.1 b (Nat.le_refl _)) with h1 | ⟨e, h1⟩
  · exact hb.2.2 h1
  · rw [hb.2.1] at h1; rw [h1, List.length_cons] at g; omega
theorem asks_one {d : List Event} {a b : Nat} (ha : Asks code k σ d a) (hb : Asks code k σ d b) : a = b := by
  have := asks_lt ha hb; have := asks_lt hb ha; omega

open Classical in
/-- The world of the whole run. -/
noncomputable def oneWorld (code : Nat → Option (Ins × Nat)) (k : Stack) (σ : Nat → State) : World where
  os d := if h : ∃ n, Asks code k σ d n then ((h.choose_spec.1 _ (Nat.le_refl _)).choose).os d else (0, fun _ => 0)
  left d := if h : ∃ n, Asks code k σ d n then ((h.choose_spec.1 _ (Nat.le_refl _)).choose).left d else fun _ => 0

theorem one_agrees {n : Nat} (h : ∀ i ≤ n, Goes code k (σ i) (σ (i + 1))) (hd : (σ (n + 1)).mem.io.did ≠ (σ n).mem.io.did) :
    Agree1 (h n (Nat.le_refl _)).choose (oneWorld code k σ) (σ (n + 1)).mem.io.did := by
  have hx : ∃ m, Asks code k σ (σ (n + 1)).mem.io.did m := ⟨n, h, rfl, hd⟩
  have e : hx.choose = n := asks_one hx.choose_spec ⟨h, rfl, hd⟩
  have : ∀ (m : Nat) (g : Goes code k (σ m) (σ (m + 1))), m = n → g.choose = (h n (Nat.le_refl _)).choose := by intro m g e; subst e; rfl
  have q := this _ (hx.choose_spec.1 _ (Nat.le_refl _)) e
  exact ⟨by simp only [oneWorld, dite_eq_left hx, q], by simp only [oneWorld, dite_eq_left hx, q]⟩

/-- Every step of the run is a step in that world, up to where it ends. -/
theorem one_world {n : Nat} (h : ∀ i ≤ n, Goes code k (σ i) (σ (i + 1))) : step code k ((σ n).in (oneWorld code k σ)) = .next ((σ (n + 1)).in (oneWorld code k σ)) := by
  have g := (h n (Nat.le_refl _)).choose_spec
  rw [step_world code k (σ n) (h n (Nat.le_refl _)).choose (oneWorld code k σ) fun t ht hd => ?_, g]
  · rfl
  · rw [g] at ht; cases ht
    exact one_agrees h hd

/-- Where the machine comes in that world, there the run comes. -/
theorem run_passes {Q : State → Prop} (h : ∀ n, Follows code k (σ n) (σ (n + 1)) ∨ Q (σ n)) {t : State} (g : Go code k ((σ 0).in (oneWorld code k σ)) t) :
    (∃ n, t = (σ n).in (oneWorld code k σ)) ∨ ∃ n, Q (σ n) := by
  suffices H : ∀ s, Go code k s t → ∀ n, (∀ i < n, Goes code k (σ i) (σ (i + 1))) → s = (σ n).in (oneWorld code k σ) → (∃ n, t = (σ n).in (oneWorld code k σ)) ∨ ∃ n, Q (σ n) from
    H _ g 0 (fun _ h => absurd h (by omega)) rfl
  clear g
  intro s g
  induction g with
  | refl s => intro n _ e; exact .inl ⟨n, e⟩
  | step hs _ ih =>
    intro n hn e
    subst e
    rcases h n with (g | g) | g
    · have hn' : ∀ i ≤ n, Goes code k (σ i) (σ (i + 1)) := fun i hi => by
        by_cases e : i = n
        · subst e; exact g
        · exact hn i (by omega)
      have := one_world hn'
      rw [hs] at this; cases this
      exact ih (n + 1) (fun i hi => hn' i (by omega)) rfl
    · exact absurd hs (g _ _)
    · exact .inr ⟨n, g⟩
end

/-- `code_right` for a run of the machine as it is: σ 0 is at the entry of a function, and each state follows from the one before, whatever the system answers and whatever a piece leaves
behind; or it is one where the program stays or stops for good (Q). Then there is a world in which the source, run with it, comes to what the run comes to: `Returned` speaks of the states of the run, and of no others. -/
theorem run_right {C : Ctx} (hC : checkCode C = true) {g : Nat} {d : Fun} (hd : C.prog[g]? = some d) {k : Stack} {vs : List W} {σ : Nat → State} {m : Mem}
    (h : Entry C.link k (C.entry g) d vs (σ 0) m) {Q : State → Prop} (run : ∀ n, Follows C.code k (σ n) (σ (n + 1)) ∨ Q (σ n)) :
    ∃ w : World, (∀ f, Returned C.code C.link k d ((σ 0).in w) (evalFun k C.prog f d vs (m.in w))) ∧ ∀ t, Go C.code k ((σ 0).in w) t → (∃ n, t = (σ n).in w) ∨ ∃ n, Q (σ n) :=
  ⟨oneWorld C.code k σ, fun f => code_right hC hd (s := (σ 0).in (oneWorld C.code k σ)) (m := m.in (oneWorld C.code k σ)) ⟨h.pc, h.len, h.canon, h.low, h.room, h.top, fun i w hw => by
    have := h.args i w hw
    split <;> rename_i e <;> rw [e] at this
    · exact this
    · exact ⟨this.1, (ld_in _ _ _ _).trans this.2⟩, h.out, by simp only [in_mem, Mem.in, h.io]⟩ f, fun t g => run_passes run g⟩

end Ki.Code
