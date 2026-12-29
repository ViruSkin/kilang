import Ki.Code.Steps
/-! Many steps; two ways that meet. -/
namespace Ki.Code
open Ki

/-- The machine gets from one state to another. -/
inductive Go (code : Nat → Option (Ins × Nat)) (k : Stack) : State → State → Prop
  | refl (s : State) : Go code k s s
  | step {s t u : State} : step code k s = .next t → Go code k t u → Go code k s u

theorem Go.trans {code : Nat → Option (Ins × Nat)} {k : Stack} {s t u : State} (h : Go code k s t) (g : Go code k t u) : Go code k s u := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

theorem Go.one {code : Nat → Option (Ins × Nat)} {k : Stack} {s t : State} (h : Code.step code k s = .next t) : Go code k s t := .step h (.refl _)

/-- The stack is used up, or the memory for values of structs and enums (a trap with 60 in rcx; on AArch64 with 93 in x8). -/
def Faults (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) : Prop := ∃ t, Go code k s t ∧ (step code k t = .fault ∨ step code k t = .trap ∧ (t.r 1 = 60 ∨ t.r 11 = 93))
/-- The program ends, with the exit code 3 (in rax), and says so: a trap with 231 in rcx; on AArch64 with 94 in x8 (93 for want of memory). -/
def Traps (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) : Prop :=
  ∃ t, Go code k s t ∧ step code k t = .trap ∧ (t.r 1 = 231 ∧ t.r 0 = 3 ∨ t.r 0 = 231 ∨ t.r 0 = 60 ∨ t.r 11 = 94 ∨ t.r 11 = 93)

variable {code : Nat → Option (Ins × Nat)} {k : Stack} {B : Base} {ρ : Names} {σ : Sym} {s : State} {m : Mem}

theorem Faults.from {t : State} (h : Go code k s t) (g : Faults code k t) : Faults code k s := by obtain ⟨u, h1, h2⟩ := g; exact ⟨u, h.trans h1, h2⟩
theorem Traps.from {t : State} (h : Go code k s t) (g : Traps code k t) : Traps code k s := by obtain ⟨u, h1, h2⟩ := g; exact ⟨u, h.trans h1, h2⟩

/-- The stack is used up on the way, or the machine comes to a state with P. -/
def To (code : Nat → Option (Ins × Nat)) (k : Stack) (s : State) (P : State → Prop) : Prop := Faults code k s ∨ ∃ t, Go code k s t ∧ P t

theorem To.now {P : State → Prop} (h : P s) : To code k s P := .inr ⟨s, .refl _, h⟩
theorem To.bind {P Q : State → Prop} (h : To code k s P) (g : ∀ t, P t → To code k t Q) : To code k s Q := by
  rcases h with h | ⟨t, h1, h2⟩
  · exact .inl h
  · rcases g t h2 with h | ⟨u, h3, h4⟩
    · exact .inl (h.from h1)
    · exact .inr ⟨u, h1.trans h3, h4⟩
theorem To.mono {P Q : State → Prop} (h : To code k s P) (g : ∀ t, P t → Q t) : To code k s Q := h.bind fun t ht => .now (g t ht)
theorem To.next {P : State → Prop} {t : State} (h : step code k s = .next t) (g : To code k t P) : To code k s P := by
  rcases g with g | ⟨u, h1, h2⟩
  · exact .inl (g.from (.one h))
  · exact .inr ⟨u, .step h h1, h2⟩

theorem runEv_ok : ∀ (f : Nat) {σ : Sym} {s : State} {ev : Ev}, Rep B ρ σ s m → runEv code f σ = some ev → To code B.k s fun t => EvOk B ρ code t m ev
  | 0, _, _, _, _, e => absurd e (by simp [runEv])
  | f + 1, σ, s, ev, h, e => by
    unfold runEv at e
    split at e
    · rename_i τ hτ
      rcases step_ok h hτ with g | ⟨t, g1, g2⟩
      · exact .inl ⟨s, .refl _, .inl g⟩
      · exact .next g1 (runEv_ok f g2 e)
    · exact .now (step_ok h e)

/-- `runEv` ends at no plain step. -/
theorem runEv_not_go : ∀ (f : Nat) {σ τ : Sym}, runEv code f σ ≠ some (.go τ)
  | 0, _, _ => by simp [runEv]
  | f + 1, σ, τ => by
    unfold runEv; split
    · exact runEv_not_go f
    · rename_i h; exact h τ

theorem runTo_ok (at' : Nat → Bool) : ∀ (f : Nat) {σ τ : Sym} {s : State}, Rep B ρ σ s m → runTo code at' f σ = some τ →
    at' τ.pc = true ∧ To code B.k s fun t => Rep B ρ τ t m
  | 0, _, _, _, _, e => absurd e (by simp [runTo])
  | f + 1, σ, τ, s, h, e => by
    unfold runTo at e
    split at e
    · rename_i hp; cases e; exact ⟨hp, .now h⟩
    · split at e
      · rename_i υ hυ
        rcases step_ok h hυ with g | ⟨t, g1, g2⟩
        · refine ⟨?_, .inl ⟨s, .refl _, .inl g⟩⟩
          clear h hυ g
          exact runTo_at at' f e
        · have ⟨h1, h2⟩ := runTo_ok at' f g2 e
          exact ⟨h1, .next g1 h2⟩
      · exact absurd e (by simp)
where
  runTo_at (at' : Nat → Bool) : ∀ (f : Nat) {σ τ : Sym}, runTo code at' f σ = some τ → at' τ.pc = true
    | 0, _, _, e => absurd e (by simp [runTo])
    | f + 1, σ, τ, e => by
      unfold runTo at e
      split at e
      · rename_i hp; cases e; exact hp
      · split at e
        · exact runTo_at at' f e
        · exact absurd e (by simp)

theorem trace_ok : ∀ (f : Nat) {σ τ : Sym} {s : State}, Rep B ρ σ s m → τ ∈ trace code f σ → To code B.k s fun t => Rep B ρ τ t m
  | 0, _, _, _, _, e => absurd e (by simp [trace])
  | f + 1, σ, τ, s, h, e => by
    unfold trace at e
    rcases List.mem_cons.1 e with e | e
    · subst e; exact .now h
    · split at e
      · rename_i υ hυ
        rcases step_ok h hυ with g | ⟨t, g1, g2⟩
        · exact .inl ⟨s, .refl _, .inl g⟩
        · exact .next g1 (trace_ok f g2 e)
      · exact absurd e (by simp)

/-- All the states of the event have N free names on. -/
def Ev.names (N : Nat) : Ev → Prop
  | .go τ | .ret _ τ | .call _ _ _ τ | .callr _ _ _ τ | .sys _ _ τ | .args _ _ τ | .movs _ τ | .fsload _ _ _ τ | .piece _ _ τ | .load _ _ _ _ τ | .store _ _ _ τ => τ.n = N
  | .br _ y n => y.n = N ∧ n.n = N
  | .trap τ => τ.n = N

theorem poke_n {a b : Sym} {o : Int} {v : Option Tm} (e : a.poke o v = some b) : b.n = a.n := by
  unfold Sym.poke at e; split at e
  · cases e; rfl
  · exact absurd e (by simp)

theorem step_names {ev : Ev} (h : σ.step code = some ev) : ev.names σ.n := by
  unfold Sym.step at h
  split at h
  · exact absurd h (by simp)
  · rename_i i nx _
    cases i <;> simp only at h
    case alu o d a => simp only [Option.some.injEq] at h; subst h; simp only [Ev.names]; split <;> rfl
    case alui o d a => simp only [Option.some.injEq] at h; subst h; simp only [Ev.names]; split <;> rfl
    case load =>
      repeat' split at h
      all_goals first | (cases h; done) | (simp only [Option.some.injEq] at h; subst h; rfl)
    case store =>
      repeat' split at h
      all_goals first | (cases h; done) | (simp only [Option.some.injEq] at h; subst h; rfl) | skip
      rw [Option.map_eq_some_iff] at h; obtain ⟨a, h1, h2⟩ := h; subst h2; have := poke_n h1; exact this
    case callr => rw [Option.map_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; subst h2; rfl
    case gor => rw [Option.map_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; subst h2; rfl
    case jz => rw [Option.map_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; subst h2; exact ⟨rfl, rfl⟩
    case ext =>
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · rw [Option.map_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; subst h2; rfl
    case cset =>
      split at h
      · exact absurd h (by simp)
      · rw [Option.map_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; subst h2; rfl
    case jca =>
      split at h
      · exact absurd h (by simp)
      · rw [Option.map_eq_some_iff] at h; obtain ⟨a, _, h2⟩ := h; subst h2; exact ⟨rfl, rfl⟩
    case push =>
      split at h
      · rw [Option.map_eq_some_iff] at h; obtain ⟨a, h1, h2⟩ := h; subst h2; have := poke_n h1; exact this
      · exact absurd h (by simp)
    all_goals
      repeat' split at h
      all_goals first | (cases h; done) | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact ⟨rfl, rfl⟩ | trivial)

theorem step_n {τ : Sym} (h : σ.step code = some (.go τ)) : τ.n = σ.n := step_names h

theorem trace_n : ∀ (f : Nat) {σ τ : Sym}, τ ∈ trace code f σ → τ.n = σ.n
  | 0, _, _, e => absurd e (by simp [trace])
  | f + 1, σ, τ, e => by
    unfold trace at e
    rcases List.mem_cons.1 e with e | e
    · subst e; rfl
    · split at e
      · rename_i υ hυ; rw [trace_n f e, step_n hυ]
      · exact absurd e (by simp)

theorem runTo_n (at' : Nat → Bool) : ∀ (f : Nat) {σ τ : Sym}, runTo code at' f σ = some τ → τ.n = σ.n
  | 0, _, _, e => absurd e (by simp [runTo])
  | f + 1, σ, τ, e => by
    unfold runTo at e
    split at e
    · cases e; rfl
    · split at e
      · rename_i υ hυ; rw [runTo_n at' f e, step_n hυ]
      · exact absurd e (by simp)

/-- What `runEv` keeps: n. -/
theorem runEv_n : ∀ (f : Nat) {σ : Sym} {ev : Ev}, runEv code f σ = some ev → ev.names σ.n
  | 0, _, _, e => absurd e (by simp [runEv])
  | f + 1, σ, ev, e => by
    unfold runEv at e
    split at e
    · rename_i υ hυ; rw [← step_n hυ]; exact runEv_n f e
    · exact step_names e

theorem told_ok {c : Tm} {b b' : Bool} (h : c.told = some b) (hc : Is ρ n c (bit b')) : b' = b := by
  unfold Tm.told at h
  split at h
  · cases h
    rename_i c k x y
    have e : bit (c.holds (k.flags x y)) = bit b' := hc.2
    revert e
    cases c.holds (k.flags x y) <;> cases b' <;> simp [bit]
  · exact absurd h (by simp)

theorem runOn_ok : ∀ (f : Nat) {σ : Sym} {s : State} {ev : Ev}, Rep B ρ σ s m → runOn code f σ = some ev → To code B.k s fun t => EvOk B ρ code t m ev
  | 0, _, _, _, h, e => runEv_ok far h e
  | f + 1, σ, s, ev, h, e => by
    unfold runOn at e
    split at e
    · rename_i c yes no hev
      have hr := runEv_ok far h hev
      split at e
      · rename_i ht
        refine hr.bind ?_
        rintro t ⟨b, s', h1, h2, h3⟩
        have hb := told_ok ht h1; subst hb
        exact .next h2 (runOn_ok f h3 e)
      · rename_i ht
        refine hr.bind ?_
        rintro t ⟨b, s', h1, h2, h3⟩
        have hb := told_ok ht h1; subst hb
        exact .next h2 (runOn_ok f h3 e)
      · cases e; exact hr
    · exact runEv_ok far h e

theorem runOn_n : ∀ (f : Nat) {σ : Sym} {ev : Ev}, runOn code f σ = some ev → ev.names σ.n
  | 0, _, _, e => runEv_n far e
  | f + 1, σ, ev, e => by
    unfold runOn at e
    split at e
    · rename_i c yes no hev
      have hn := runEv_n far hev
      split at e
      · rw [← hn.1]; exact runOn_n f e
      · rw [← hn.2]; exact runOn_n f e
      · cases e; exact hn
    · exact runEv_n far e

/-! ### What is known at a jump over a trap -/

theorem ite_some {α : Type} {c : Prop} [Decidable c] {a : Option α} {r : α} (h : (if c then a else none) = some r) : c ∧ a = some r := by
  split at h
  · rename_i hc; exact ⟨hc, h⟩
  · exact absurd h (by simp)

theorem stops_ok {τ : Sym} {t : State} (e : τ.stops = true) (h : step code B.k t = .trap ∧ Rep B ρ τ t m) : step code B.k t = .trap ∧ (t.r 1 = 231 ∧ t.r 0 = 3 ∨ t.r 0 = 231 ∨ t.r 0 = 60 ∨ t.r 11 = 94 ∨ t.r 11 = 93) := by
  simp only [Sym.stops, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  refine ⟨h.1, ?_⟩
  rcases e with (((e | e) | e) | e) | e
  · exact .inr (.inr (.inr (.inl (h.2.regs 11 _ e).2.symm)))
  · exact .inr (.inr (.inr (.inr (h.2.regs 11 _ e).2.symm)))
  · exact .inl ⟨(h.2.regs 1 _ e.2).2.symm, (h.2.regs 0 _ e.1).2.symm⟩
  · exact .inr (.inl (h.2.regs 0 _ e).2.symm)
  · exact .inr (.inr (.inl (h.2.regs 0 _ e).2.symm))

/-- After `guardAt`: the condition that was taken for `ok`, and where the machine is, if it holds; if it does not, it stops. -/
theorem guardAt_ok {C : Ctx} {ok : Tm → Bool} {τ : Sym} (h : Rep B ρ σ s m) (e : guardAt C ok σ = some τ) :
    Faults C.code B.k s ∨ ∃ c b, ok c = true ∧ Is ρ τ.n c (bit b) ∧
      (if b then ∃ t, Go C.code B.k s t ∧ Rep B ρ τ t m else Faults C.code B.k s ∨ Traps C.code B.k s) := by
  unfold guardAt at e
  split at e
  · rename_i c yes no hev
    split at e
    · rename_i hok
      split at e
      · rename_i htr
        obtain ⟨hs, e⟩ := ite_some e
        cases e
        rcases runEv_ok far h hev with g | ⟨t, g1, b, t', g2, g3, g4⟩
        · exact .inl g
        · refine .inr ⟨c, b, hok, ?_⟩
          refine ⟨g2, ?_⟩
          cases b with
          | true => simp only [ite_true] at g4 ⊢; exact ⟨t', g1.trans (.one g3), g4⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at g4 ⊢
            rcases runEv_ok far g4 htr with g | ⟨u, g5, g6⟩
            · exact .inl (g.from (g1.trans (.one g3)))
            · exact .inr ⟨u, g1.trans (.step g3 g5), stops_ok hs g6⟩
      · exact absurd e (by simp)
    · exact absurd e (by simp)
  · exact absurd e (by simp)
theorem guardAt_n {C : Ctx} {ok : Tm → Bool} {τ : Sym} (e : guardAt C ok σ = some τ) : τ.n = σ.n := by
  unfold guardAt at e
  repeat' split at e
  all_goals first | (cases e; done) | skip
  rename_i hev _ _ _ _ _
  cases e; exact (runEv_n far hev).1

/-! ### Two ways meet -/

theorem someTy_ok (Fa Fb : List Fact) (p : Tm × Tm) :
    (someTy Fa Fb p).good ∧ (someTy Fa Fb p = tu64 ∨ (canonT Fa (someTy Fa Fb p) p.1 = true ∧ canonT Fb (someTy Fa Fb p) p.2 = true)) := by
  unfold someTy
  cases h : List.find? _ _ with
  | none => simp [IntTy.good, tu64]
  | some t =>
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [Bool.and_eq_true] at h1
    simp only [Option.getD_some]
    refine ⟨?_, .inr h1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h | h | h | h | h | h | h <;> subst h <;> simp [IntTy.good]

/-- The names after the ways met: those of before, then the value of each pair on the way that was taken. -/
def joined (ρ : Names) (N : Nat) (ps : List (Tm × Tm)) (pick : Tm × Tm → Tm) : Names :=
  fun i => if i < N then ρ i else match ps[i - N]? with | some p => (pick p).eval ρ | none => ρ i

/-- `pick` is one of the two sides. -/
def Side (pick : Tm × Tm → Tm) (Fa Fb F : List Fact) : Prop := (pick = Prod.fst ∧ F = Fa) ∨ (pick = Prod.snd ∧ F = Fb)

theorem joint_is {ps : List (Tm × Tm)} {N n : Nat} {Fa Fb F : List Fact} {pick : Tm × Tm → Tm} (hs : Side pick Fa Fb F) (hn : n ≤ N)
    (hF : FactsOk ρ n F) {p : Tm × Tm} {t : Tm} (e : joint ps N Fa Fb p = some t) {w : W} (hp : Is ρ n (pick p) w) :
    Is (joined ρ N ps pick) (N + ps.length) t w := by
  have ag : Agree n ρ (joined ρ N ps pick) := by intro i hi; simp only [joined, show i < N by omega, ite_true]
  unfold joint at e
  split at e
  · rename_i h; cases e
    have : pick p = p.1 := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> subst h1 <;> simp [h]
    rw [this] at hp; exact ag.is (by omega) hp
  · rw [Option.map_eq_some_iff] at e
    obtain ⟨i, h1, h2⟩ := e; subst h2
    rw [List.findIdx?_eq_some_iff_getElem] at h1
    obtain ⟨hi, h1, _⟩ := h1
    simp only [beq_iff_eq] at h1
    have ev : joined ρ N ps pick (N + i) = w := by
      simp only [joined, show ¬ N + i < N by omega, ite_false, show N + i - N = i by omega, List.getElem?_eq_getElem hi, h1]
      exact hp.2
    have ⟨g1, g2⟩ := someTy_ok Fa Fb p
    refine ⟨⟨by omega, g1, ?_⟩, ev⟩
    rw [ev]
    rcases g2 with g2 | ⟨g2, g3⟩
    · rw [g2]; exact canon64 _ _
    · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.canon hF g1 g2
      · exact hp.canon hF g1 g3

theorem alsoSigned_ok {ps : List (Tm × Tm)} {N n : Nat} {Fa Fb F : List Fact} {pick : Tm × Tm → Tm} (hs : Side pick Fa Fb F) (hF : FactsOk ρ n F)
    (hp : ∀ p ∈ ps, (pick p).ok ρ n) : FactsOk (joined ρ N ps pick) (N + ps.length) (ps.zipIdx.filterMap (alsoSigned N Fa Fb)) := by
  intro f hf
  rw [List.mem_filterMap] at hf
  obtain ⟨⟨p, i⟩, h1, h2⟩ := hf
  have h1 := List.mk_mem_zipIdx_iff_getElem?.1 h1
  have hi : i < ps.length := (List.getElem?_eq_some_iff.1 h1).1
  have ho := hp p (List.mem_of_getElem? h1)
  unfold alsoSigned at h2
  simp only at h2
  split at h2
  · rename_i c
    simp only [Bool.and_eq_true] at c
    obtain ⟨⟨_, c1⟩, c2⟩ := c
    simp only [Option.some.injEq] at h2; subst h2
    have ⟨g1, g2⟩ := someTy_ok Fa Fb p
    have ev : joined ρ N ps pick (N + i) = (pick p).eval ρ := by
      simp only [joined, show ¬ N + i < N by omega, ite_false, show N + i - N = i by omega, h1]
    generalize someTy Fa Fb p = u at *
    have g3 : (IntTy.mk u.top true).good := g1
    refine ⟨g3, ⟨by omega, g1, ?_⟩, ?_⟩
    · rw [ev]
      rcases g2 with g2 | ⟨g2, g4⟩
      · rw [g2]; exact canon64 _ _
      · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact canonT_sound hF g1 ho g2
        · exact canonT_sound hF g1 ho g4
    · show IntTy.canon _ (joined ρ N ps pick (N + i)) = joined ρ N ps pick (N + i)
      rw [ev]; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact canonT_sound hF g3 ho c1
      · exact canonT_sound hF g3 ho c2
  · simp at h2

/-- The terms stand for the words. -/
inductive Are (ρ : Names) (n : Nat) : List Tm → List W → Prop
  | nil : Are ρ n [] []
  | cons {t : Tm} {w : W} {ts : List Tm} {ws : List W} : Is ρ n t w → Are ρ n ts ws → Are ρ n (t :: ts) (w :: ws)

theorem Agree.are {ρ' : Names} {n n' : Nat} (h : Agree n ρ ρ') (hn : n ≤ n') {ts : List Tm} {ws : List W} (g : Are ρ n ts ws) : Are ρ' n' ts ws := by
  induction g with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h.is hn h1) ih

theorem are_ok {ρ : Names} {n : Nat} {ts : List Tm} {ws : List W} (h : Are ρ n ts ws) : ∀ t ∈ ts, t.ok ρ n := by
  induction h with
  | nil => intro t h; simp at h
  | cons h1 _ ih => intro t h; rcases List.mem_cons.1 h with rfl | h; exact h1.1; exact ih t h

theorem joints_are {ps : List (Tm × Tm)} {N n : Nat} {Fa Fb F : List Fact} {pick : Tm × Tm → Tm} (hs : Side pick Fa Fb F) (hn : n ≤ N)
    (hF : FactsOk ρ n F) : ∀ {qs : List (Tm × Tm)} {ts : List Tm} {ws : List W}, qs.mapM (joint ps N Fa Fb) = some ts → Are ρ n (qs.map pick) ws →
      Are (joined ρ N ps pick) (N + ps.length) ts ws
  | [], ts, ws, e, g => by
    simp at e; subst e; cases g; exact .nil
  | q :: qs, ts, ws, e, g => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨t, h1, us, h2, h3⟩ := e; subst h3
    cases g with
    | cons g1 g2 => exact .cons (joint_is hs hn hF h1 g1) (joints_are hs hn hF h2 g2)

/-- One of the ways, up to the place where they meet. -/
def Meets (B : Base) (a τ : Sym) (va vs : List Tm) : Prop :=
  ∀ {ρ s m ws}, Rep B ρ a s m → Are ρ a.n va ws → a.n ≤ τ.n ∧ ∃ ρ', Agree a.n ρ ρ' ∧ Rep B ρ' τ s m ∧ Are ρ' τ.n vs ws

theorem merge_ok {a b τ : Sym} {va vb vs : List Tm} (e : merge a b va vb = some (vs, τ)) : Meets B a τ va vs ∧ Meets B b τ vb vs := by
  unfold merge at e
  split at e
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only at e
    generalize hps : List.eraseDups (α := Tm × Tm) _ = ps at e
    generalize hN : max a.n b.n = N at e
    have hNa : a.n ≤ N := by omega
    have hNb : b.n ≤ N := by omega
    split at e
    · exact absurd e (by simp)
    · rename_i us hus
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e; subst e1
      -- what is the same on both sides
      have side : ∀ (c : Sym) (vc : List Tm) (pick : Tm × Tm → Tm), Side pick a.facts b.facts c.facts → c.n ≤ N → c.pc = a.pc →
          (va.zip vb).map pick = vc → c.low ≤ max a.low b.low →
          (∀ r x y, a.reg r = some x → b.reg r = some y → c.reg r = some (pick (x, y))) →
          (∀ o x y, (o, x) ∈ a.frame → b.slot o = some y → ∃ t, t = pick (x, y) ∧ ((o, t) ∈ c.frame ∨ c.slot o = some t)) →
          (∀ f, f ∈ a.facts → b.facts.contains f = true → f ∈ c.facts) → Meets B c τ vc us := by
        intro c vc pick hs hcn hpc hvc hlow hreg hfr hfa ρ s m ws h hw
        have hF := h.facts
        have ag : Agree c.n ρ (joined ρ N ps pick) := by intro i hi; simp only [joined, show i < N by omega, ite_true]
        subst e2
        refine ⟨(show c.n ≤ N + ps.length by omega), joined ρ N ps pick, ag, ?_, joints_are hs hcn hF hus (by rw [hvc]; exact hw)⟩
        exact {
          pc := h.pc.trans hpc
          sp := by rw [← ag 0 h.n0]; exact h.sp
          n0 := by have := h.n0; show 0 < N + ps.length; omega
          regs := by
            intro r t e
            simp only [Sym.reg, List.getElem?_map, List.getElem?_zipWith, List.getElem?_take_of_lt r.isLt] at e
            cases ha : a.regs[r.val]? with
            | none => simp [ha] at e
            | some x =>
              cases hb : b.regs[r.val]? with
              | none => simp [ha, hb] at e
              | some y =>
                cases x with
                | none => simp [ha, hb] at e
                | some x =>
                  cases y with
                  | none => simp [ha, hb] at e
                  | some y =>
                    simp only [ha, hb, Option.map_some, Option.join_some, Option.bind_some] at e
                    exact joint_is hs hcn hF e (h.regs r _ (hreg r x y (by simp [Sym.reg, ha]) (by simp [Sym.reg, hb])))
          io := h.io
          fl := by intro _ _ _ e; exact absurd e (by simp)
          frame := by
            intro o t e
            simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at e
            obtain ⟨⟨o', x, y⟩, ⟨⟨o'', x'⟩, h1, y', h2, h3⟩, t', h4, h5, h6⟩ := e
            simp only [Prod.mk.injEq] at h3
            obtain ⟨rfl, rfl, rfl⟩ := h3
            simp only at h5 h4; subst h5 h6
            obtain ⟨u, rfl, h7⟩ := hfr _ _ _ h1 h2
            have ⟨g1, g2⟩ := h7.elim (h.frame _ _) h.slot
            exact ⟨g1, joint_is hs hcn hF h4 g2⟩
          low0 := by simp only; omega
          low := by have h1 := h.low; have h2 := h.low0; simp only; omega
          facts := by
            intro f hf
            rw [List.mem_append] at hf
            rcases hf with hf | hf
            rotate_left
            · refine alsoSigned_ok hs hF (fun p hp => ?_) f hf
              rw [← hps, List.mem_eraseDups, List.mem_filter, List.mem_append, List.mem_append] at hp
              rcases hp.1 with (hp | hp) | hp
              · rw [List.mem_filterMap] at hp
                obtain ⟨q, h1, h2⟩ := hp
                obtain ⟨r, h3⟩ := List.mem_iff_getElem?.1 h1
                simp only [id] at h2; subst h2
                rw [List.getElem?_zipWith] at h3
                have hr : r < 33 := by
                  by_cases hr : r < 33
                  · exact hr
                  · rw [List.getElem?_eq_none (l := a.regs.take 33) (by simp only [List.length_take]; omega)] at h3; simp at h3
                rw [List.getElem?_take_of_lt hr] at h3
                cases ha : a.regs[r]? with
                | none => simp [ha] at h3
                | some x =>
                  cases hb : b.regs[r]? with
                  | none => simp [ha, hb] at h3
                  | some y =>
                    cases x with
                    | none => simp [ha, hb] at h3
                    | some x =>
                      cases y with
                      | none => simp [ha, hb] at h3
                      | some y =>
                        simp only [ha, hb, Option.some.injEq] at h3; subst h3
                        exact (h.regs ⟨r, hr⟩ _ (hreg ⟨r, hr⟩ x y (by simp [Sym.reg, ha]) (by simp [Sym.reg, hb]))).1
              · rw [List.mem_map] at hp
                obtain ⟨⟨o, x, y⟩, h1, h2⟩ := hp
                simp only at h2; subst h2
                rw [List.mem_filterMap] at h1
                obtain ⟨⟨o', x'⟩, h1, h2⟩ := h1
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
                obtain ⟨y', h2, rfl, rfl, rfl⟩ := h2
                obtain ⟨u, rfl, h7⟩ := hfr _ _ _ h1 h2
                exact (h7.elim (h.frame _ _) h.slot).2.1
              · have : pick p ∈ vc := hvc ▸ List.mem_map_of_mem hp
                exact are_ok hw _ this
            rw [List.mem_filter] at hf
            exact ag.facts (show c.n ≤ N + ps.length by omega) hF f (hfa f hf.1 hf.2)
          byte := by intro _ _ e; exact absurd e (by simp)
          out := h.out
          above := h.above }
      constructor
      · refine side a va Prod.fst (.inl ⟨rfl, rfl⟩) hNa rfl (List.map_fst_zip (by omega)) (by omega) ?_ ?_ ?_
        · intro r x y h1 _; exact h1
        · intro o x y h1 _; exact ⟨x, rfl, .inl h1⟩
        · intro f h1 _; exact h1
      · refine side b vb Prod.snd (.inr ⟨rfl, rfl⟩) hNb hc.1.symm (List.map_snd_zip (by omega)) (by omega) ?_ ?_ ?_
        · intro r x y _ h1; exact h1
        · intro o x y _ h1; exact ⟨y, rfl, .inr h1⟩
        · intro f _ h1; exact List.contains_iff_mem.1 h1
  · exact absurd e (by simp)

theorem meet_ok {a b τ : Sym} {va vb vs : List Tm} (e : meet code a b va vb = some (vs, τ)) :
    (∀ {ρ s m ws}, Rep B ρ a s m → Are ρ a.n va ws → a.n ≤ τ.n ∧ To code B.k s fun t => ∃ ρ', Agree a.n ρ ρ' ∧ Rep B ρ' τ t m ∧ Are ρ' τ.n vs ws) ∧
    (∀ {ρ s m ws}, Rep B ρ b s m → Are ρ b.n vb ws → b.n ≤ τ.n ∧ To code B.k s fun t => ∃ ρ', Agree b.n ρ ρ' ∧ Rep B ρ' τ t m ∧ Are ρ' τ.n vs ws) := by
  unfold meet at e
  simp only at e
  split at e
  · exact absurd e (by simp)
  · rename_i y hy
    split at e
    · exact absurd e (by simp)
    · rename_i x hx
      have hy' := List.mem_of_find?_eq_some hy
      have hx' := List.mem_of_find?_eq_some hx
      have ⟨h1, h2⟩ := merge_ok (B := B) e
      have nx := trace_n far hx'
      have ny := trace_n far hy'
      have mn := merge_n e
      constructor
      · intro ρ s m ws h hw
        refine ⟨by omega, (trace_ok far h hx').mono fun t ht => ?_⟩
        obtain ⟨_, ρ', g⟩ := h1 (ws := ws) ht (by rw [nx]; exact hw)
        rw [nx] at g; exact ⟨ρ', g⟩
      · intro ρ s m ws h hw
        refine ⟨by omega, (trace_ok far h hy').mono fun t ht => ?_⟩
        obtain ⟨_, ρ', g⟩ := h2 (ws := ws) ht (by rw [ny]; exact hw)
        rw [ny] at g; exact ⟨ρ', g⟩
where
  merge_n {a b τ : Sym} {va vb vs : List Tm} (e : merge a b va vb = some (vs, τ)) : a.n ≤ τ.n ∧ b.n ≤ τ.n := by
    unfold merge at e
    split at e
    · simp only at e
      split at e
      · exact absurd e (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨_, e2⟩ := e; subst e2; simp only; omega
    · exact absurd e (by simp)

theorem meet_ok.merge_n' {a b τ : Sym} {va vb vs : List Tm} (e : meet code a b va vb = some (vs, τ)) : a.n ≤ τ.n ∧ b.n ≤ τ.n := by
  unfold meet at e
  simp only at e
  split at e
  · exact absurd e (by simp)
  · rename_i y hy
    split at e
    · exact absurd e (by simp)
    · rename_i x hx
      have nx := trace_n far (List.mem_of_find?_eq_some hx)
      have ny := trace_n far (List.mem_of_find?_eq_some hy)
      have := meet_ok.merge_n e
      omega

end Ki.Code
