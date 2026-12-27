import Ki.Code.Sound
/-! The theorem: what `checkCode` takes does what the program does. -/
namespace Ki.Code
open Ki

/-- The machine is at the entry of the function d, called with the words vs; m is the memory of the program. -/
structure Entry (k : Stack) (pc : Nat) (d : Fun) (vs : List W) (s : State) (m : Mem) : Prop where
  pc : s.pc = pc
  len : vs.length = d.params.length
  canon : canons d.params vs = vs
  low : guard ≤ k.lim
  room : k.lim ≤ (s.r 4).toNat ∧ (s.r 4).toNat + 8 ≤ k.top
  top : k.top + 8 < 2 ^ 64
  args : ∀ i w, vs[i]? = some w → match argPlace d.heap vs.length i with
    | .inl r => s.r r = w
    | .inr q => (s.r 4).toNat + q + 8 ≤ k.top ∧ ld s.mem (s.r 4 + BitVec.ofInt 64 q) 8 = w
  out : ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → s.mem x = m x
  io : s.mem.io = m.io

/-- What the machine does from the entry s on, where the function comes to the result. -/
def Returned (code : Nat → Option (Ins × Nat)) (k : Stack) (d : Fun) (s : State) : Res → Prop
  | .fuel | .wrong => True
  | .stuck | .recur _ _ => Faults code k s
  | .stop => Faults code k s ∨ Traps code k s
  | .err e a m => To code k s fun t =>
      e ≠ 0 ∧ t.pc = (ld s.mem (s.r 4) 8).toNat ∧ t.r 4 = s.r 4 + 8 ∧ t.r 5 = s.r 5 ∧ t.r 3 = e ∧ t.r 14 = a ∧
      (∀ x : W, (s.r 4).toNat ≤ x.toNat → x.toNat < k.top → t.mem x = s.mem x) ∧
      (∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → t.mem x = m x) ∧ t.mem.io = m.io
  | .val ws m => To code k s fun t =>
      (d.raises = true → t.r 3 = 0) ∧ t.pc = (ld s.mem (s.r 4) 8).toNat ∧ t.r 4 = s.r 4 + 8 ∧ t.r 5 = s.r 5 ∧ t.r 14 = s.r 14 + BitVec.ofNat 64 d.grow ∧
      (ws.length = d.outs.length ∧ canons d.outs ws = ws) ∧ (∀ i w, ws[i]? = some w → t.r (outPlace d.heap ws.length i) = w) ∧ (d.heap = false → t.r 15 = s.r 15) ∧
      (∀ x : W, (s.r 4).toNat ≤ x.toNat → x.toNat < k.top → t.mem x = s.mem x) ∧
      (∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → t.mem x = m x) ∧ t.mem.io = m.io

def EvalOk (C : Ctx) (f : Nat) : Prop :=
  ∀ (B : Base) (H : Hand) (L : Option Loop) (e : Exp) (env : List Tm) (σ : Sym) (r : Option (List Tm × Sym)), walk C H L e env σ = some r →
    ∀ {ρ : Names} {s : State} {m : Mem} {ews : List W}, Rep B ρ σ s m → Are ρ σ.n env ews → (∀ L', L = some L' → L'.n ≤ σ.n ∧ LoopOk B ρ L') → HandOk B ρ σ.n H →
      Done C B H L ρ σ.n s r (eval B.k C.prog f ews m e)

def LoopsOk (C : Ctx) (f : Nat) : Prop :=
  ∀ (B : Base) (H : Hand) (l : Loop) (body : Exp) (env : List Tm) (r : Option (List Tm × Sym)), walk C H (some l) body (env ++ fresh l.ts l.n) l.σ = some r →
    ∀ {ρ : Names} {s : State} {m : Mem} {ews ws : List W}, Are ρ l.n env ews → LoopOk B ρ l → AtHead B l ρ s m ws → HandOk B ρ l.n H →
      ws.length = l.ts.length → canons l.ts ws = ws → Done C B H none ρ l.n s r (evalLoop B.k C.prog f ews m l.ts ws body)

def FunsOk (C : Ctx) (f : Nat) : Prop :=
  ∀ (g : Nat) (d : Fun), C.prog[g]? = some d → ∀ {k : Stack} {vs : List W} {s : State} {m : Mem}, Entry k (C.entry g) d vs s m →
    Returned C.code k d s (evalFun k C.prog f d vs m)

variable {C : Ctx} {B : Base} {ρ : Names} {σ : Sym} {s : State} {m : Mem} {f : Nat}

theorem loops_step (he : EvalOk C f) (hl : LoopsOk C f) : LoopsOk C (f + 1) := by
  intro B H l body env r hw ρ s m ews ws hv hlo hh hO hn hc
  obtain ⟨ρ', ag, h1, h2⟩ := hh
  have hle : l.n ≤ l.σ.n := by have := hlo.n; omega
  have g := he B H (some l) body _ _ _ hw h2 ((ag.are hle hv).append h1) (by rintro L' ⟨⟩; exact ⟨hle, hlo.names ag⟩) (hO.names ag hle)
  simp only [evalLoop]
  cases hr : eval B.k C.prog f (ews ++ ws) m body with
  | recur ws' m' =>
    rw [hr] at g
    simp only [Done] at g
    refine Done.bind g ?_
    rintro t ⟨L', e, ⟨h3, h4⟩, hh'⟩
    cases e
    simp only [h3, ite_true, h4]
    exact (hl B H l body env r hw (ag.are (Nat.le_refl _) hv) (hlo.names ag)
      (hh') (hO.names ag (Nat.le_refl _)) h3 h4).names ag (Nat.le_refl _) (by simp) hO.1
  | err =>
    rw [hr] at g; exact Thrown.names ag hO.1 g
  | _ =>
    rw [hr] at g
    simp only [Done] at g ⊢ <;> first
      | exact g
      | (refine g.mono fun t => ?_
         rintro ⟨vs, τ, ρ2, h3, h4, h5, h6⟩
         exact ⟨vs, τ, ρ2, h3, by omega, ag.trans (h5.le hle) (Nat.le_refl _), h6⟩)

/-! ### Expressions -/

theorem arith_ok {H : Hand} {L : Option Loop} {op : Op} {t : IntTy} {chk : Chk} {a b : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.arith op t chk a b) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.arith op t chk a b)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta tb ha hb
    split at hw
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hca, hcb⟩, htop⟩ := hc
      have ht : t.good := by
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at htop
        unfold IntTy.good
        rcases htop with (((h | h) | h) | h) | ⟨h, _⟩ <;> first | (subst h; simp [truth]; done) | simp [h]
      have ia := atom_is hv ha
      have ib := atom_is hv hb
      have hx := ia.run h.facts ht hca
      have hy := ib.run h.facts ht hcb
      simp only [eval]
      generalize a.eval ews = u at *
      generalize b.eval ews = v at *
      generalize t.val u = x at *
      generalize t.val v = y at *
      rw [Option.map_eq_some_iff] at hw
      obtain ⟨τ, hτ, hr⟩ := hw
      have key : (chk.isKept = true ∧ Checked C B ρ σ τ s m (!op.fails t x y)) ∨ (τ = σ ∧ (chk.isKept = false ∨ op.fails t x y = false)) := by
        have guard : ∀ {op : Op}, (match passes σ.facts op t ta tb with | some c => guardAt C (· = c) σ | none => none) = some τ → Checked C B ρ σ τ s m (!op.fails t x y) := by
          intro op e
          split at e
          · rename_i c hc
            exact guard_checked h e (by intro c' h'; simp only [decide_eq_true_eq] at h'; subst h'; exact passes_is h.facts op ia ib hx hy hc)
          · exact absurd e (by simp)
        cases hk : chk.isKept with
        | false =>
          right
          cases op <;> simp only [hk, Bool.false_eq_true, ite_false, Option.some.injEq] at hτ <;> exact ⟨hτ.symm, .inl rfl⟩
        | true =>
          cases op
          case add | sub | mul =>
            left; simp only [hk, ite_true, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false] at hτ
            exact ⟨rfl, guard hτ⟩
          case div | mod =>
            left; refine ⟨rfl, ?_⟩
            cases hs : t.signed with
            | true =>
              simp only [hk, ite_true, hs, Bool.true_or, Bool.or_true, Bool.true_and] at hτ
              exact guardDivs_ok hs h ia ib hx hy hτ
            | false =>
              simp only [hk, ite_true, hs, Bool.and_false, Bool.false_eq_true, ite_false] at hτ
              exact guard hτ
          all_goals right; simp only [Option.some.injEq] at hτ; exact ⟨hτ.symm, .inr rfl⟩
      have good : op.fails t x y = false → To C.code B.k s (fun t' => ∃ ρ', Agree σ.n ρ ρ' ∧ Rep B ρ' τ t' m) ∧ σ.n ≤ τ.n := by
        intro hf
        rcases key with ⟨_, hk⟩ | ⟨e, _⟩
        · exact ⟨hk.2.2 (by simp [hf]), hk.1⟩
        · subst e; exact ⟨.now ⟨ρ, .refl _ _, h⟩, Nat.le_refl _⟩
      cases hf : op.fails t x y with
      | true =>
        simp only [ite_true, failed]
        split
        · rename_i hk'
          rcases key with ⟨_, hk⟩ | ⟨_, hk⟩
          · exact hk.2.1 (by simp [hf])
          · rcases hk with hk | hk
            · rw [hk] at hk'; exact absurd hk' (by simp)
            · rw [hf] at hk; exact absurd hk (by simp)
        · trivial
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have ⟨g1, g2⟩ := good hf
        refine Done.bind g1 ?_
        rintro t' ⟨ρ', ag, h'⟩
        subst hr
        have ia' := ag.is g2 ia
        have ib' := ag.is g2 ib
        exact Done.val g2 ag (h'.fact (after_ok h'.facts op ia' ib' hx hy hf)) (.cons (resTm_is h'.facts op ia' ib' hx hy) .nil)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem cast_ok {H : Hand} {L : Option Loop} {t u : IntTy} {chk : Chk} {a : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.cast t u chk a) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.cast t u chk a)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta ha
    split at hw
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨ht, hu⟩, hca⟩ := hc
      have ht := fine_good ht; have hu := fine_good hu
      have ia := atom_is hv ha
      have hx := ia.run h.facts ht hca
      simp only [eval]
      generalize a.eval ews = w at *
      generalize t.val w = x at *
      rw [Option.map_eq_some_iff] at hw
      obtain ⟨τ, hτ, hr⟩ := hw
      have key : (chk.isKept = true ∧ Checked C B ρ σ τ s m (u.has x)) ∨ (τ = σ ∧ (chk.isKept = false ∨ u.has x = true)) := by
        split at hτ
        · rename_i hk
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
          exact .inl ⟨hk.1, guard_checked h hτ fun c hc => castTms_is h.facts hu hk.2 ia hx hc⟩
        · rename_i hk
          simp only [Option.some.injEq] at hτ
          refine .inr ⟨hτ.symm, ?_⟩
          cases hk1 : chk.isKept with
          | false => exact .inl rfl
          | true =>
            simp only [hk1, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hk
            exact .inr ((has_iff u x).2 (fits_sound ht hu hk x ⟨hx.lo, hx.hi⟩))
      cases hf : u.has x with
      | false =>
        simp only [Bool.false_eq_true, ite_false, failed]
        split
        · rename_i hk'
          rcases key with ⟨_, hk⟩ | ⟨_, hk⟩
          · exact hk.2.1 hf
          · rcases hk with hk | hk
            · rw [hk] at hk'; exact absurd hk' (by simp)
            · rw [hf] at hk; exact absurd hk (by simp)
        · trivial
      | true =>
        simp only [ite_true]
        have hwx : BitVec.ofInt 64 x = w := hx.word.symm
        have cu : u.canon w = w := by rw [← hwx]; exact canon_ofInt u (good_top hu) x ((has_iff u x).1 hf)
        have ⟨g1, g2⟩ : To C.code B.k s (fun t' => ∃ ρ', Agree σ.n ρ ρ' ∧ Rep B ρ' τ t' m) ∧ σ.n ≤ τ.n := by
          rcases key with ⟨_, hk⟩ | ⟨e, _⟩
          · exact ⟨hk.2.2 hf, hk.1⟩
          · subst e; exact ⟨.now ⟨ρ, .refl _ _, h⟩, Nat.le_refl _⟩
        refine Done.bind g1 ?_
        rintro t' ⟨ρ', ag, h'⟩
        have ia' := ag.is g2 ia
        subst hr
        split
        · exact Done.val g2 ag h' (.cons (ia'.to hwx.symm) .nil)
        · refine Done.val (τ := { τ with facts := _ }) g2 ag (h'.fact ?_) (.cons (ia'.to hwx.symm) .nil)
          intro f hf
          rcases List.mem_cons.1 hf with e | hf
          · subst e; exact ⟨hu, ia'.1, by rw [ia'.2]; exact cu⟩
          · exact h'.facts f hf
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem wrap_ok {H : Hand} {L : Option Loop} {t u : IntTy} {a : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.wrap t u a) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.wrap t u a)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta ha
    split at hw
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨ht, hu⟩, hca⟩ := hc
      have ht := fine_good ht; have hu := fine_good hu
      have ia := atom_is hv ha
      have hx := ia.run h.facts ht hca
      simp only [eval, Option.some.injEq] at hw ⊢
      subst hw
      refine Done.val (Nat.le_refl _) (.refl _ _) h (.cons ((mkExt_is h.facts hu ia).to ?_) .nil)
      rw [hx.word]
      exact congrArg (BitVec.ofInt 64) (by rw [val_ofInt u (good_top hu), ← hx.word])
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem cmp_ok {H : Hand} {L : Option Loop} {c : Cmp} {t : IntTy} {a b : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.cmp c t a b) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.cmp c t a b)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta tb ha hb
    split at hw
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨ht, hca⟩, hcb⟩ := hc
      have ht := fine_good ht
      have ia := atom_is hv ha; have ib := atom_is hv hb
      simp only [eval, Option.some.injEq] at hw ⊢
      subst hw
      exact Done.val (Nat.le_refl _) (.refl _ _) h (.cons (cmp_is c ia ib (ia.run h.facts ht hca) (ib.run h.facts ht hcb)) .nil)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem need_ok {H : Hand} {L : Option Loop} {chk : Chk} {a : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.need chk a) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.need chk a)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta ha
    have ia := atom_is hv ha
    simp only [eval]
    split at hw
    · rename_i hk
      rw [Option.map_eq_some_iff] at hw
      obtain ⟨τ, hτ, hr⟩ := hw; subst hr
      have c := guard_checked h hτ (p := a.eval ews != 0) (by intro c hc; simp only [decide_eq_true_eq] at hc; subst hc; exact truthy_is ia)
      split
      · rename_i h0
        simp only [failed, hk, ite_true]; exact c.2.1 (by simp [h0])
      · rename_i h0
        refine Done.bind (c.2.2 (by simpa using h0)) ?_
        rintro t ⟨ρ', ag, h'⟩
        exact Done.val c.1 ag h' .nil
    · rename_i hk
      simp only [Option.some.injEq] at hw; subst hw
      split
      · simp only [failed, hk]; trivial
      · exact Done.val (Nat.le_refl _) (.refl _ _) h .nil
  · exact absurd hw (by simp)

theorem within_ok {H : Hand} {L : Option Loop} {chk : Chk} {a i : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.within chk a i) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.within chk a i)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta ti ha hi
    have ia := atom_is hv ha; have ii := atom_is hv hi
    simp only [eval]
    generalize a.eval ews = p at *
    generalize i.eval ews = j at *
    split at hw
    · rename_i hk
      split at hw
      · rename_i w sx d q τ hev
        split at hw
        · rename_i hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
          obtain ⟨hq, hw8⟩ := hq
          subst hw8
          split
          · trivial
          · rename_i ho
            have hn := runEv_n far hev
            simp only [Ev.names] at hn
            rw [Option.map_eq_some_iff] at hw
            obtain ⟨υ, hυ, hr⟩ := hw; subst hr
            have nυ := guardAt_n hυ
            simp only at nυ
            refine Done.bind (runEv_ok far h hev) ?_
            rintro t ⟨hb, p', s0, g1, g2, g3, g4⟩
            have : p' = p := by rw [← g1.2, hq, ia.2]
            subst this
            simp only [no_fault ho (by omega), Bool.false_eq_true, ite_false, widen8] at g4
            have rd : ld t.mem p' 8 = ld m p' 8 := by rw [← g3]; exact g2.read ho
            rw [rd] at g4
            have ⟨ag, i1, h2⟩ := g2.name hb d (t := tu64) (by simp [IntTy.good, tu64]) (w := ld m p' 8) (canon64 _ _)
            refine Done.go (.one g4) ?_
            have ij := ag.is (n := τ.n) (m := τ.n + 1) (Nat.le_succ _) (by rw [hn]; exact ii)
            have c := guard_checked h2 hυ (p := decide (j.toNat < (ld m p' 8).toNat)) (by
              intro c hc; simp only [decide_eq_true_eq] at hc; subst hc
              refine ij.cc i1 ?_
              simp only [Cc.holds, Fk.flags, Flags.sub])
            split
            · rename_i hlt
              refine Done.bind (c.2.2 (by simpa using hlt)) ?_
              rintro t2 ⟨ρ2, ag2, h3⟩
              refine Done.val (by omega) ?_ h3 .nil
              have ag3 : Agree σ.n (named ρ τ.n [ld m p' 8]) ρ2 := ag2.le (show σ.n ≤ τ.n + 1 by omega)
              exact (ag.le (by omega)).trans ag3 (Nat.le_refl _)
            · rename_i hlt
              simp only [failed, hk, ite_true]; exact c.2.1 (by simpa using hlt)
        · exact absurd hw (by simp)
      · exact absurd hw (by simp)
    · rename_i hk
      simp only [Option.some.injEq] at hw; subst hw
      split
      · trivial
      · split
        · exact Done.val (Nat.le_refl _) (.refl _ _) h .nil
        · simp only [failed, hk]; trivial
  · exact absurd hw (by simp)

theorem load_ok {H : Hand} {L : Option Loop} {t : IntTy} {a : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.load t a) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.load t a)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta w sx d q τ ha hev
    have ia := atom_is hv ha
    simp only [eval]
    generalize a.eval ews = p at *
    split at hw
    · rename_i hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hq
      obtain ⟨⟨⟨⟨ht, hq⟩, hw1⟩, hw2⟩, hw3⟩ := hq
      have ht := fine_good ht
      split
      · trivial
      · rename_i ho
        rw [not_or] at ho
        obtain ⟨ho, hb1⟩ := ho
        have hn := runOn_n 9 hev
        simp only [Ev.names] at hn
        simp only [Option.some.injEq] at hw; subst hw
        refine Done.bind (runOn_ok 9 h hev) ?_
        rintro t' ⟨hb, p', s0, g1, g2, g3, g4⟩
        have : p' = p := by rw [← g1.2, hq, ia.2]
        subst this
        rw [← hw1] at ho
        simp only [no_fault ho (by rw [hw1]; exact bytes_pos t), Bool.false_eq_true, ite_false] at g4
        have rd : ld t'.mem p' w = ld m p' w := by rw [← g3]; exact g2.read ho
        rw [rd, read_ty ht hw1 hw2 hw3 m p' hb1] at g4
        have ⟨ag, i1, h2⟩ := g2.name hb d ht (w := t.canon (ld m p' t.bytes)) (canon_canon t (good_top ht) _)
        refine Done.go (.one g4) ?_
        exact Done.val (show σ.n ≤ τ.n + 1 by omega) (ag.le (by omega)) h2 (.cons i1 .nil)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem store_ok {H : Hand} {L : Option Loop} {t : IntTy} {a v : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.store t a v) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.store t a v)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta tv w q x τ ha hv' hev
    have ia := atom_is hv ha; have iv := atom_is hv hv'
    simp only [eval]
    generalize a.eval ews = p at *
    generalize v.eval ews = y at *
    split at hw
    · rename_i hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hq
      obtain ⟨⟨⟨⟨ht, hq⟩, hw1⟩, hw2⟩, hw3⟩ := hq
      have ht := fine_good ht
      split
      · trivial
      · rename_i ho
        have hn := runOn_n 9 hev
        simp only [Ev.names] at hn
        simp only [Option.some.injEq] at hw; subst hw
        refine Done.bind (runOn_ok 9 h hev) ?_
        rintro t' ⟨p', z, s0, g1, gx, g2, g3, g4⟩
        have : p' = p := by rw [← g1.2, hq, ia.2]
        subst this
        rw [← hw1] at ho ⊢
        simp only [no_fault ho (by rw [hw1]; exact bytes_pos t), Bool.false_eq_true, ite_false] at g4
        have h2 := g2.write (x := z) ho
        rw [g3] at h2
        have same : st m p' w z = st m p' w y := by
          rcases hw3 with e | e
          · subst e; rw [← gx.2, ← iv.2]
          · have w8 : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
              rw [hw1]; unfold IntTy.bytes; unfold IntTy.good at ht
              rcases ht with h | h | h | h | h <;> rw [h] <;> decide
            have g : (IntTy.mk (8 * w - 1) false).good := by rcases w8 with h | h | h | h <;> subst h <;> simp [IntTy.good]
            have e1 := (mkExt_is g2.facts g gx).2
            have e2 := (mkExt_is g2.facts g (by rw [hn]; exact iv)).2
            rw [e, e2] at e1
            refine st_low (by omega) ?_
            rw [canon_unsigned g rfl, canon_unsigned g rfl] at e1
            simp only [IntTy.bits, show 8 * w - 1 + 1 = 8 * w by omega] at e1
            exact e1.symm
        rw [same] at h2
        exact Done.go (.one g4) (Done.val (Nat.le_of_eq hn.symm) (.refl _ _) h2 .nil)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

/-- After a call of the system. -/
theorem Rep.asked (h : Rep B ρ σ s m) (hb : σ.byte = none) {M M' : Mem} (h1 : ∀ x : W, B.k.lim ≤ x.toNat → x.toNat < B.k.top → M x = s.mem x)
    (h2 : ∀ x : W, ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < B.k.top) → M x = M' x) (h3 : M.io = M'.io) (nx : Nat) (u v w : W) :
    Agree σ.n ρ (named ρ σ.n [w]) ∧ Is (named ρ σ.n [w]) (σ.n + 1) (.sym σ.n tu64) w ∧
    Rep B (named ρ σ.n [w]) (σ.asked nx) { s with pc := nx, r := put (put (put s.r 1 u) 11 v) 0 w, mem := M } M' := by
  have g := (((h.mems h1 h2 h3).pcs nx).set rfl 1 none u (by simp)).set rfl 11 none v (by simp)
  exact g.name rfl 0 (by simp [IntTy.good, tu64]) (canon64 _ _)

/-- The bytes that a call of the system may write lie outside of the stack. -/
theorem words_plain {r : Reg → W} (h1 : r 0 ≠ 9) (h2 : r 0 ≠ 25) (h3 : r 0 ≠ 521) : words r = some (r 0, r 7, r 6, r 2, r 10) := by
  simp only [words, if_neg h1, if_neg h2, if_neg h3]

theorem fill_in {k : Stack} {p : W} {n N : Nat} (hn : n ≤ N) (ho : ¬ k.owns p N) (hk : guard ≤ k.lim) (M : Mem) (f : Nat → BitVec 8) (x : W)
    (h1 : k.lim ≤ x.toNat) (h2 : x.toNat < k.top) : M.fill p n f x = M x := by
  simp only [Mem.fill]; split
  · rename_i hi
    refine absurd ⟨(x - p).toNat, by omega, ?_⟩ ho
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]; omega
  · rfl

theorem owned_not {k : Stack} {p : W} {n : Nat} (ho : ¬ k.owns p n) (hk : guard ≤ k.lim) (x : W) (h1 : k.lim ≤ x.toNat) (h2 : x.toNat < k.top) :
    ¬ (x - p).toNat < n := by
  intro hi
  refine absurd ⟨(x - p).toNat, by omega, ?_⟩ ho
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]; omega

theorem Rep.bytes (h : Rep B ρ σ s m) {p : W} {n : Nat} (ho : ¬ B.k.owns p n) : s.mem.bytes p n = m.bytes p n := by
  refine List.map_congr_left fun i hi => ?_
  exact h.out _ (by have := not_owned ho (List.mem_range.1 hi); omega)

theorem sys_ok {H : Hand} {L : Option Loop} {nr : W} {a b c d : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.sys nr a b c d) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.sys nr a b c d)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta tb tc td nx τ ha hb hc hd hev
    have ia := atom_is hv ha; have ib := atom_is hv hb; have ic := atom_is hv hc; have id' := atom_is hv hd
    simp only [eval]
    generalize a.eval ews = x at *
    generalize b.eval ews = y at *
    generalize c.eval ews = z at *
    generalize d.eval ews = u at *
    split at hw
    · rename_i hq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hq
      obtain ⟨⟨q0, q7⟩, q3⟩ := hq
      simp only [Option.some.injEq] at hw; subst hw
      have hn := runEv_n far hev
      simp only [Ev.names] at hn
      split
      · trivial
      · rename_i ho
        cases hs : m.sys nr x y z u with
        | none =>
          exfalso
          simp only [Mem.sys] at hs
          rcases q3 with ((((((e | e) | ⟨⟨(e | e) | e, _⟩, _⟩) | ⟨⟨⟨e | e, _⟩, _⟩, _⟩) | ⟨⟨⟨⟨⟨e, _⟩, _⟩, _⟩, _⟩, _⟩) | ⟨⟨⟨⟨e, _⟩, _⟩, _⟩, _⟩) | ⟨e, _⟩) | ⟨⟨⟨⟨⟨e, _⟩, _⟩, _⟩, _⟩, _⟩ <;> subst e <;> simp at hs
        | some p =>
          obtain ⟨w, m'⟩ := p
          refine Done.bind (runEv_ok far h hev) ?_
          rintro t ⟨h1, h2, hcode⟩
          have e0 : t.r 0 = if nr = 521 then 9 else nr := (h1.regs _ _ q0).2.symm
          clear q0
          have e7 : t.r 7 = x := (h1.regs _ _ q7).2.symm.trans ia.2
          have hio := h1.io
          have fin : ∀ (M : Mem) (a b c d : W), words t.r = some (nr, a, b, c, d) → t.mem.sys nr a b c d = some (w, M) →
              (∀ x : W, B.k.lim ≤ x.toNat → x.toNat < B.k.top → M x = t.mem x) →
              (∀ x : W, ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < B.k.top) → M x = m' x) → M.io = m'.io →
              Done C B H L ρ σ.n t (some ([.sym τ.n tu64], τ.asked nx)) (.val [w] m') := by
            intro M a b c d g4 hM g1 g2 g3
            have ⟨ag, i1, h3⟩ := h1.asked h2 g1 g2 g3 nx (BitVec.ofNat 64 nx) (M.io.os []).1 w
            refine Done.go (.one (by simp only [step, hcode, g4, hM]; rfl)) ?_
            exact Done.val (show σ.n ≤ τ.n + 1 by omega) (ag.le (by omega)) h3 (.cons i1 .nil)
          have told : ∀ e : Event, (t.mem.told e).io = (m.told e).io := fun e => by simp only [Mem.told, hio]
          have ans : ∀ e : Event, (t.mem.told e).answer = (m.told e).answer := fun e => by simp only [Mem.answer, told]
          rcases q3 with ((((((e | e) | ⟨⟨(e | e) | e, q6⟩, q2⟩) | ⟨⟨⟨e, q6⟩, q2⟩, q10⟩) | ⟨⟨⟨⟨⟨e, q6⟩, q2⟩, q10⟩, q8⟩, q9⟩) | ⟨⟨⟨⟨e, q6⟩, q2⟩, q10⟩, q8⟩) | ⟨e, q6⟩) | ⟨⟨⟨⟨⟨e, q6⟩, q2⟩, q10⟩, q8⟩, q9⟩
          · subst e
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin (t.mem.told (.close x)) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl) (by simp [Mem.sys, e0, e7, ans]) (fun _ _ _ => rfl) (fun x hx => h1.out x hx) (told _)
          · subst e
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin (t.mem.told (.exit x)) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl) (by simp [Mem.sys, e0, e7, ans]) (fun _ _ _ => rfl) (fun x hx => h1.out x hx) (told _)
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have e2 : t.r 2 = z := (h1.regs _ _ q2).2.symm.trans ic.2
            have ho : ¬ B.k.owns y z.toNat := fun g => ho (.inl ⟨.inl rfl, g⟩)
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin ((t.mem.told (.read x z)).fill y (min z.toNat (m.told (.read x z)).answer.1.toNat) (m.told (.read x z)).answer.2) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl)
              (by simp [Mem.sys, e0, e7, e6, e2, ans]) ?_ ?_ (told _)
            · intro x' g1 g2; exact fill_in (Nat.min_le_left _ _) ho B.low _ _ x' g1 g2
            · intro x' hx
              simp only [Mem.fill]; split
              · rfl
              · exact h1.out x' hx
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have e2 : t.r 2 = z := (h1.regs _ _ q2).2.symm.trans ic.2
            have ho : ¬ B.k.owns y z.toNat := fun g => ho (.inl ⟨.inr (.inl rfl), g⟩)
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin (t.mem.told (.write x (m.bytes y z.toNat))) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl) (by simp [Mem.sys, e0, e7, e6, e2, ans, h1.bytes ho]) (fun _ _ _ => rfl) (fun x hx => h1.out x hx) (told _)
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have e2 : t.r 2 = z := (h1.regs _ _ q2).2.symm.trans ic.2
            have ho : ¬ B.k.owns y z.toNat := fun g => ho (.inl ⟨.inr (.inr rfl), g⟩)
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin ((t.mem.told (.dents x z)).fill y (min z.toNat (m.told (.dents x z)).answer.1.toNat) (m.told (.dents x z)).answer.2) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl)
              (by simp [Mem.sys, e0, e7, e6, e2, ans]) ?_ ?_ (told _)
            · intro x' g1 g2; exact fill_in (Nat.min_le_left _ _) ho B.low _ _ x' g1 g2
            · intro x' hx
              simp only [Mem.fill]; split
              · rfl
              · exact h1.out x' hx
          · have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have e2 : t.r 2 = z := (h1.regs _ _ q2).2.symm.trans ic.2
            have ho : ¬ B.k.owns y 4096 := fun g => ho (.inr (.inr (.inr (.inl ⟨e, g⟩))))
            have et : t.mem.text y = m.text y := by simp only [Mem.text, h1.bytes ho]
            rcases e with e | e <;> subst e <;> simp only [Mem.sys] at hs <;> simp at hs <;> obtain ⟨rfl, rfl⟩ := hs
            · have e10 : t.r 10 = u := by
                rcases q10 with q | q
                · exact absurd q (by decide)
                · exact (h1.regs _ _ q).2.symm.trans id'.2
              refine fin (t.mem.told (.openat x (m.text y) z u)) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl) (by simp [Mem.sys, e0, e7, e6, e2, e10, ans, et]) (fun _ _ _ => rfl) (fun x hx => h1.out x hx) (told _)
            · refine fin (t.mem.told (.unlinkat x (m.text y) z)) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl) (by simp [Mem.sys, e0, e7, e6, e2, ans, et]) (fun _ _ _ => rfl) (fun x hx => h1.out x hx) (told _)
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have ho : ¬ B.k.owns x (pages y) := fun g => ho (.inr (.inl ⟨.inl rfl, g⟩))
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin (if (t.mem.told (.pages x y)).answer.1 = x then (t.mem.told (.pages x y)).fill x (pages y) fun _ => 0 else t.mem.told (.pages x y)) _ _ _ _
              (by
                simp only [words, e0, (h1.regs _ _ q2).2.symm, (h1.regs _ _ q10).2.symm, (h1.regs _ _ q8).2.symm, (h1.regs _ _ q9).2.symm]
                rfl)
              (by simp [Mem.sys, e7, e6, ans]) ?_ ?_ ?_
            · intro x' g1 g2; split
              · exact fill_in (Nat.le_refl _) ho B.low _ _ x' g1 g2
              · rfl
            · intro x' hx
              rw [ans]; split
              · simp only [Mem.fill]; split
                · rfl
                · exact h1.out x' hx
              · exact h1.out x' hx
            · rw [ans]; split <;> exact told _
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have e2 : t.r 2 = y := (h1.regs _ _ q2).2.symm.trans ib.2
            have e8 : t.r 8 = u := (h1.regs _ _ q8).2.symm.trans id'.2
            have ho1 : ¬ B.k.owns x (pages y) := fun g => ho (.inr (.inr (.inr (.inr ⟨rfl, .inl g⟩))))
            have ho2 : ¬ B.k.owns u (pages y) := fun g => ho (.inr (.inr (.inr (.inr ⟨rfl, .inr g⟩))))
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin (if (t.mem.told (.move x y u)).answer.1 = u then (t.mem.told (.move x y u)).remap x u (pages y) (t.mem.told (.move x y u)).answer.2 else t.mem.told (.move x y u)) _ _ _ _
              (by
                simp only [words, e0, e2, e6, (h1.regs _ _ q10).2.symm]
                rfl)
              (by simp [Mem.sys, e7, e6, e8, ans]) ?_ ?_ ?_
            · intro x' g1 g2; split
              · have n1 := owned_not ho1 B.low x' g1 g2
                have n2 := owned_not ho2 B.low x' g1 g2
                simp only [Mem.remap, if_neg n1, if_neg n2]; rfl
              · rfl
            · intro x' hx
              rw [ans]; split
              · simp only [Mem.remap]; split
                · rename_i hi
                  refine h1.out _ ?_
                  have := not_owned ho1 hi
                  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; omega
                · split
                  · rfl
                  · exact h1.out x' hx
              · exact h1.out x' hx
            · rw [ans]; split <;> exact told _
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have ho : ¬ B.k.owns y 144 := fun g => ho (.inr (.inr (.inl ⟨rfl, g⟩)))
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin ((t.mem.told (.stat x)).fill y 144 (m.told (.stat x)).answer.2) _ _ _ _ (by rw [words_plain (by simp [e0]) (by simp [e0]) (by simp [e0]), e0]; rfl)
              (by simp [Mem.sys, e7, e6, ans]) ?_ ?_ (told _)
            · intro x' g1 g2; exact fill_in (Nat.le_refl _) ho B.low _ _ x' g1 g2
            · intro x' hx
              simp only [Mem.fill]; split
              · rfl
              · exact h1.out x' hx
          · subst e
            have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
            have e8 : t.r 8 = z := (h1.regs _ _ q8).2.symm.trans ic.2
            have e9 : t.r 9 = u := (h1.regs _ _ q9).2.symm.trans id'.2
            have ho : ¬ B.k.owns x (pages y) := fun g => ho (.inr (.inl ⟨.inr rfl, g⟩))
            simp only [Mem.sys] at hs; simp at hs; obtain ⟨rfl, rfl⟩ := hs
            refine fin (if (t.mem.told (.file x y z u)).answer.1 = x then (t.mem.told (.file x y z u)).fill x (pages y) (t.mem.told (.file x y z u)).answer.2 else t.mem.told (.file x y z u)) _ _ _ _
              (by
                simp only [words, e0, (h1.regs _ _ q2).2.symm, (h1.regs _ _ q10).2.symm]
                rfl)
              (by simp [Mem.sys, e7, e6, e8, e9, ans]) ?_ ?_ ?_
            · intro x' g1 g2; split
              · exact fill_in (Nat.le_refl _) ho B.low _ _ x' g1 g2
              · rfl
            · intro x' hx
              rw [ans]; split
              · simp only [Mem.fill]; split
                · rfl
                · exact h1.out x' hx
              · exact h1.out x' hx
            · rw [ans]; split <;> exact told _
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem succ_at (a : W) (i : Nat) : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem owns_less {k : Stack} {a : W} {n : Nat} (h : ¬ k.owns a (n + 1)) : ¬ k.owns a 1 ∧ ¬ k.owns (a + 1) n := by
  constructor
  · rintro ⟨i, h1, h2⟩; exact h ⟨i, by omega, h2⟩
  · rintro ⟨i, h1, h2⟩; rw [succ_at] at h2; exact h ⟨i + 1, by omega, h2⟩

/-- Bytes that go from outside of the stack to outside of it. -/
theorem Rep.move : ∀ (n : Nat) {s : State} {m : Mem} {d a : W}, Rep B ρ σ s m → ¬ B.k.owns d n → ¬ B.k.owns a n →
    Rep B ρ σ { s with mem := s.mem.move n d a } (m.move n d a)
  | 0, _, _, _, _, h, _, _ => h
  | n + 1, s, m, d, a, h, h1, h2 => by
    have ⟨d1, d2⟩ := owns_less h1
    have ⟨a1, a2⟩ := owns_less h2
    have g := h.write (x := ld m a 1) d1
    rw [← h.read a1] at g
    have := Rep.move n g d2 a2
    simpa only [Mem.move, h.read a1] using this

theorem no_faults {p : W} {n : Nat} (h : ¬ B.k.owns p n) : B.k.faultsIn p n = false := by
  rw [Stack.faultsIn, List.any_eq_false]
  intro i hi
  have h0 := not_owned h (List.mem_range.1 hi)
  have := B.room
  simp only [Stack.faults, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem move_ok {H : Hand} {L : Option Loop} {a b c : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.move a b c) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.move a b c)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta tb tc nx τ ha hb hc hev
    have ia := atom_is hv ha; have ib := atom_is hv hb; have ic := atom_is hv hc
    simp only [eval]
    generalize a.eval ews = x at *
    generalize b.eval ews = y at *
    generalize c.eval ews = z at *
    split at hw
    · rename_i hq
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨⟨q7, q6⟩, q1⟩ := hq
      simp only [Option.some.injEq] at hw; subst hw
      have hn := runEv_n far hev
      simp only [Ev.names] at hn
      split
      · trivial
      · rename_i ho
        have ho1 : ¬ B.k.owns x z.toNat := fun g => ho (.inl g)
        have ho2 : ¬ B.k.owns y z.toNat := fun g => ho (.inr g)
        refine Done.bind (runEv_ok far h hev) ?_
        rintro t ⟨h1, _, hcode⟩
        have e7 : t.r 7 = x := (h1.regs _ _ q7).2.symm.trans ia.2
        have e6 : t.r 6 = y := (h1.regs _ _ q6).2.symm.trans ib.2
        have e1 : t.r 1 = z := (h1.regs _ _ q1).2.symm.trans ic.2
        have g := ((((h1.move z.toNat ho1 ho2).pcs nx).set rfl 7 none (x + z) (by simp)).set rfl 6 none (y + z) (by simp)).set rfl 1 none 0 (by simp)
        refine Done.go (.one (by simp only [step, hcode, e7, e6, e1, no_faults ho1, no_faults ho2]; rfl)) ?_
        exact Done.val (Nat.le_of_eq hn.symm) (.refl _ _) g .nil
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem room_ok {H : Hand} {L : Option Loop} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L .room env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (_hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m .room) := by
  simp only [walk] at hw
  split at hw
  · rename_i c yes no hev
    split at hw
    · rename_i τ hev2
      split at hw
      · rename_i hq
        simp only [beq_iff_eq] at hq
        simp only [Option.some.injEq] at hw; subst hw
        have hn := runEv_n far hev
        simp only [Ev.names] at hn
        have ⟨ag, _, h1⟩ := Rep.name (σ := { σ with byte := none }) { h with byte := fun _ _ e => by simp at e } rfl 13 (t := tu64) (by simp [IntTy.good, tu64]) (w := s.r 13) (canon64 _ _)
        have es : ({ s with r := put s.r 13 (s.r 13) } : State) = s := by
          have : put s.r 13 (s.r 13) = s.r := by funext x; simp only [put]; split <;> simp_all
          rw [this]
        rw [es] at h1
        have ny : σ.n ≤ yes.n := by have := hn.1; simp only [Sym.limit] at this; omega
        simp only [eval]
        refine Done.bind (runEv_ok far h1 hev) ?_
        rintro t ⟨b, t1, _, g2, g3⟩
        refine Done.go (.one g2) ?_
        cases b with
        | true =>
          simp only [ite_true] at g3
          exact Done.val ny ag g3 .nil
        | false =>
          simp only [Bool.false_eq_true, ite_false] at g3
          refine Done.bind (runEv_ok far g3 hev2) ?_
          rintro t2 ⟨g4, g5⟩
          exact .fault ⟨t2, .refl _, .inr ⟨g4, (g5.regs _ _ hq).2.symm⟩⟩
      · exact absurd hw (by simp)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem heapEnd_ok {H : Hand} {L : Option Loop} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L .heapEnd env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (_hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m .heapEnd) := by
  simp only [walk] at hw
  split at hw
  · rename_i d o nx τ hev
    obtain ⟨ho, hw⟩ := ite_some hw
    subst ho
    simp only [ite_true, Option.some.injEq] at hw; subst hw
    have hn := runEv_n far hev
    simp only [Ev.names] at hn
    simp only [eval]
    split
    · trivial
    · rename_i hne
      refine Done.bind (runEv_ok far h hev) ?_
      rintro t ⟨h1, h2, hcode⟩
      have e : t.mem.io.thread = m.io.thread := by rw [h1.io]
      have el : ld t.mem (m.io.thread + 8) 8 = ld m (m.io.thread + 8) 8 :=
        ld_congr fun i hi => h1.out _ (by have := not_owned hne hi; omega)
      cases hf : B.k.faults (m.io.thread + 8) with
      | true => exact .fault ⟨t, .refl _, .inl (by simp only [step, hcode, e, hf, ite_true])⟩
      | false =>
        have ⟨ag, i1, h3⟩ := (h1.pcs nx).name rfl d (t := tu64) (by simp [IntTy.good, tu64]) (w := ld m (m.io.thread + 8) 8) (canon64 _ _)
        refine Done.go (.one (by simp only [step, hcode, e, hf, el]; rfl)) ?_
        exact Done.val (show σ.n ≤ τ.n + 1 by omega) (ag.le (by simp only; omega)) h3 (.cons i1 .nil)
  · exact absurd hw (by simp)

theorem put_ok {H : Hand} {L : Option Loop} {a : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.put a) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.put a)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta nx τ ha hev
    have ia := atom_is hv ha
    simp only [eval]
    generalize a.eval ews = x at *
    split at hw
    · rename_i o ho
      split at hw
      · rename_i v hsl
        split at hw
        · rename_i hq
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
          obtain ⟨⟨⟨q0, q7⟩, q2⟩, q8⟩ := hq
          simp only [Option.some.injEq] at hw; subst hw
          have hn := runOn_n 9 hev
          simp only [Ev.names] at hn
          refine Done.bind (runOn_ok 9 h hev) ?_
          rintro t ⟨h1, h2, hcode⟩
          rw [Option.bind_eq_some_iff] at ho
          obtain ⟨p, h6, ho⟩ := ho
          have hat := off_at h1.sp ho (h1.regs 6 p h6)
          have e0 : t.r 0 = 1 := (h1.regs _ _ q0).2.symm
          have e7 : t.r 7 = 2 := (h1.regs _ _ q7).2.symm
          have e2 : t.r 2 = 1 := (h1.regs _ _ q2).2.symm
          have ⟨_, iv⟩ := h1.slot hsl
          have g8 : tu8.good := by simp [IntTy.good, tu8]
          have e8 : tu8.canon (ld t.mem (B.at o) 8) = tu8.canon x :=
            (mkExt_is h1.facts g8 iv).2.symm.trans ((congrArg (Tm.eval ρ) q8).trans (mkExt_is h1.facts g8 (by rw [hn]; exact ia)).2)
          have eb : t.mem (B.at o) = x.setWidth 8 := by
            have := ld_byte t.mem 8 (B.at o) 0 (by omega) (by omega)
            simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
            rw [← this]
            rw [tu8_canon, tu8_canon] at e8
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            have e9 := congrArg (fun z => BitVec.getLsbD z j) e8
            have g9 := fun z : W => getLsbD_mask z 8 j (by omega)
            simp only [show BitVec.ofNat 64 (2 ^ 8 - 1) = 255#64 from rfl] at g9
            simp only [g9, hj, decide_true, Bool.and_true] at e9
            simp only [BitVec.getLsbD_setWidth, e9]
          have hs : t.mem.sys (t.r 0) (t.r 7) (t.r 6) (t.r 2) (t.r 10) = some ((t.mem.told (.write 2 [x.setWidth 8])).answer.1, t.mem.told (.write 2 [x.setWidth 8])) := by
            simp [Mem.sys, e0, e7, e2, hat, Mem.bytes, eb]
          have ⟨ag, _, h3⟩ := h1.asked h2 (M := t.mem.told (.write 2 [x.setWidth 8])) (M' := m.told (.write 2 [x.setWidth 8])) (fun _ _ _ => rfl) (fun x hx => h1.out x hx)
            (by simp only [Mem.told, h1.io]) nx (BitVec.ofNat 64 nx) ((t.mem.told (.write 2 [x.setWidth 8])).io.os []).1 (t.mem.told (.write 2 [x.setWidth 8])).answer.1
          refine Done.go (.one (by simp only [step, hcode, words_plain (show t.r 0 ≠ 9 by simp [e0]) (show t.r 0 ≠ 25 by simp [e0]) (show t.r 0 ≠ 521 by simp [e0]), hs]; rfl)) ?_
          exact Done.val (show σ.n ≤ τ.n + 1 by omega) (ag.le (by omega)) h3 .nil
        · exact absurd hw (by simp)
      · exact absurd hw (by simp)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem Done.one_way {H : Hand} {L : Option Loop} {n : Nat} {res : Res} {va vs : List Tm} {a τ : Sym}
    (hm : ∀ {ρ s m ws}, Rep B ρ a s m → Are ρ a.n va ws → a.n ≤ τ.n ∧ To C.code B.k s fun t => ∃ ρ', Agree a.n ρ ρ' ∧ Rep B ρ' τ t m ∧ Are ρ' τ.n vs ws)
    (g : Done C B H L ρ n s (some (va, a)) res) : Done C B H L ρ n s (some (vs, τ)) res := by
  cases res <;> simp only [Done] at g ⊢ <;> try exact g
  refine g.bind fun t => ?_
  rintro ⟨vs', τ', ρ', h1, h2, h3, h4, h5⟩
  cases h1
  have ⟨g1, g2⟩ := hm h4 h5
  refine g2.mono fun t2 => ?_
  rintro ⟨ρ2, h6, h7, h8⟩
  exact ⟨_, _, ρ2, rfl, by omega, h3.trans (h6.le h2) (Nat.le_refl _), h7, h8⟩

theorem truth_one {F : List Fact} {n : Nat} (hF : FactsOk ρ n F) {a : Tm} {w : W} (ha : Is ρ n a w) (h : canonT F truth a = true) (h0 : w ≠ 0) : w = 1 := by
  have := ha.canon hF (by simp [IntTy.good, truth]) h
  rw [canon_u_iff (by simp [IntTy.good, truth]) rfl] at this
  simp only [IntTy.bits, truth] at this
  apply BitVec.eq_of_toNat_eq
  have : w.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  show w.toNat = 1; omega

/-- Two ways that meet: each of them ends as `walk` tells. -/
theorem sides {wx wy : Option (Option (List Tm × Sym))} {r : Option (List Tm × Sym)}
    (hw : (match wx, wy with
      | some none, r => r
      | r, some none => r
      | some (some (va, a)), some (some (vb, b)) => (meet C.code a b va vb).map some
      | _, _ => none) = some r) {H : Hand} {L : Option Loop} {n : Nat} :
    ∃ rx ry, wx = some rx ∧ wy = some ry ∧
      (∀ {t res}, Done C B H L ρ n t rx res → Done C B H L ρ n t r res) ∧ (∀ {t res}, Done C B H L ρ n t ry res → Done C B H L ρ n t r res) := by
  cases wx with
  | none => cases wy with
    | none => exact absurd hw (by simp)
    | some ry => cases ry <;> exact absurd hw (by simp)
  | some rx =>
    cases rx with
    | none =>
      simp only at hw
      exact ⟨none, r, rfl, hw, fun g => g.any, fun g => g⟩
    | some rx =>
      cases wy with
      | none => exact absurd hw (by simp)
      | some ry =>
        cases ry with
        | none => simp only [Option.some.injEq] at hw; subst hw; exact ⟨_, _, rfl, rfl, fun g => g, fun g => g.any⟩
        | some ry =>
          obtain ⟨va, a'⟩ := rx; obtain ⟨vb, b'⟩ := ry
          simp only [Option.map_eq_some_iff] at hw
          obtain ⟨⟨vs, τ⟩, h1, h2⟩ := hw; subst h2
          have ⟨m1, m2⟩ := meet_ok (B := B) h1
          exact ⟨_, _, rfl, rfl, fun g => g.one_way m1, fun g => g.one_way m2⟩

theorem ite_ok {H : Hand} {L : Option Loop} {a : Atom} {x y : Exp} {env : List Tm} {r : Option (List Tm × Sym)} (ih : EvalOk C f)
    (hw : walk C H L (.ite a x y) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews)
    (hL : ∀ L', L = some L' → L'.n ≤ σ.n ∧ LoopOk B ρ L') (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.ite a x y)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta c yes no ha hev
    have ia := atom_is hv ha
    have hn := runEv_n far hev
    simp only [Ev.names] at hn
    simp only [eval]
    generalize a.eval ews = w at *
    split at hw
    · exact absurd hw (by simp)
    · rename_i p q hway
      -- the machine takes the way of the program
      have way : To C.code B.k s fun t => Rep B ρ (if w = 0 then q else p) t m := by
        refine (runEv_ok far h hev).bind ?_
        rintro t ⟨b, t', g1, g2, g3⟩
        refine .next g2 (.now ?_)
        have zero : ∀ {υ : Sym}, Rep B ρ υ t' m → w = 0 → Rep B ρ (υ.known ta 0) t' m := fun g e => g.known (by rw [ia.2, e])
        have one : ∀ {υ : Sym}, υ.n = σ.n → Rep B ρ υ t' m → w ≠ 0 → Rep B ρ (if canonT υ.facts truth ta then υ.known ta 1 else υ) t' m := by
          intro υ nυ g e
          split
          · rename_i hc; exact g.known (by rw [ia.2]; exact truth_one g.facts (by rw [nυ]; exact ia) hc e)
          · exact g
        split at hway
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hway
          obtain ⟨e1, e2⟩ := hway; subst e1 e2 hc
          have e := g1.2.symm.trans (truthy_is (F := σ.facts) ia).2
          by_cases h0 : w = 0
          · subst h0
            have : b = false := by cases b <;> simp [bit] at e ⊢
            subst this; simp only [Bool.false_eq_true, ite_false] at g3
            simp only [ite_true]; exact zero g3 rfl
          · have hb : (w != 0) = true := by simpa using h0
            rw [hb] at e
            have : b = true := by cases b <;> simp [bit] at e ⊢
            subst this; simp only [ite_true] at g3
            simp only [h0, ite_false]; exact one hn.1 g3 h0
        · split at hway
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hway
            obtain ⟨e1, e2⟩ := hway; subst e1 e2 hc
            have e := g1.2.symm.trans (falsy_is (F := σ.facts) ia).2
            by_cases h0 : w = 0
            · subst h0
              have : b = true := by cases b <;> simp [bit] at e ⊢
              subst this; simp only [ite_true] at g3
              simp only [ite_true]; exact zero g3 rfl
            · have hb : (w == 0) = false := by simpa using h0
              rw [hb] at e
              have : b = false := by cases b <;> simp [bit] at e ⊢
              subst this; simp only [Bool.false_eq_true, ite_false] at g3
              simp only [h0, ite_false]; exact one hn.2 g3 h0
          · exact absurd hway (by simp)
      have np : p.n = σ.n ∧ q.n = σ.n := by
        repeat' split at hway
        all_goals first | (cases hway; done) | skip
        all_goals
          simp only [Option.some.injEq, Prod.mk.injEq] at hway
          obtain ⟨e1, e2⟩ := hway; subst e1 e2
          constructor
          all_goals first | exact hn.1 | exact hn.2 | (split <;> first | exact hn.1 | exact hn.2)
      -- each of the ways ends as `walk` tells
      obtain ⟨rx, ry, h1, h2, h3, h4⟩ := sides hw (B := B) (ρ := ρ) (H := H) (L := L) (n := σ.n)
      refine Done.bind way fun t ht => ?_
      split
      · rename_i h0
        simp only [h0, ite_true] at ht
        have := ih B H L y env q ry h2 ht (by rw [np.2]; exact hv) (by rw [np.2]; exact hL) (by rw [np.2]; exact hO)
        rw [np.2] at this; exact h4 this
      · rename_i h0
        simp only [h0, ite_false] at ht
        have := ih B H L x env p rx h1 ht (by rw [np.1]; exact hv) (by rw [np.1]; exact hL) (by rw [np.1]; exact hO)
        rw [np.1] at this; exact h3 this
  · exact absurd hw (by simp)

theorem bind_ok {H : Hand} {L : Option Loop} {x body : Exp} {env : List Tm} {r : Option (List Tm × Sym)} (ih : EvalOk C f)
    (hw : walk C H L (.bind x body) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews)
    (hL : ∀ L', L = some L' → L'.n ≤ σ.n ∧ LoopOk B ρ L') (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.bind x body)) := by
  simp only [walk] at hw
  cases hx : walk C H none x env σ with
  | none => rw [hx] at hw; exact absurd hw (by simp)
  | some rx =>
    have g := ih B H none x env σ rx hx h hv (by simp) hO
    simp only [eval]
    cases hr : eval B.k C.prog f ews m x with
    | val vs m' =>
      rw [hr] at g
      simp only [Done] at g
      refine Done.bind g ?_
      rintro t ⟨us, τ, ρ', h1, h2, h3, h4, h5⟩
      subst h1; rw [hx] at hw
      simp only at hw
      exact (ih B H L body _ τ r hw h4 ((h3.are h2 hv).append h5)
        (fun L' e => ⟨by have := (hL L' e).1; omega, (hL L' e).2.names (h3.le (hL L' e).1)⟩) (hO.names h3 h2)).names h3 h2 (fun L' e => (hL L' e).1) hO.1
    | recur vs m' =>
      rw [hr] at g
      simp only [Done] at g ⊢
      rcases g with g | ⟨t, _, _, h1, _⟩
      · exact g
      · exact absurd h1 (by simp)
    | _ => rw [hr] at g; simp only [Done] at g ⊢ <;> exact g

theorem loop_head {H : Hand} {l : Loop} {τ : Sym} {t : State} {ts : List IntTy} {vs : List Tm} {body : Exp} {env : List Tm} {r : Option (List Tm × Sym)} (ih : LoopsOk C f)
    (e1 : l.n = τ.n) (e2 : l.ts = ts) (e3 : l.σ.n = τ.n + ts.length) (e4 : l.σ.facts = τ.facts) (e5 : l.σ.low = τ.low) (e6 : l.σ.byte = none)
    (hca : canonAll τ.facts ts vs = true) (hs : l.suits τ vs = true) (hw : walk C H (some l) body (env ++ fresh l.ts l.n) l.σ = some r)
    {ews ws : List W} (h : Rep B ρ τ t m) (hv : Are ρ τ.n env ews) (iv : Are ρ τ.n vs ws) (hO : HandOk B ρ τ.n H) :
    ws.length = ts.length ∧ canons ts ws = ws ∧ Done C B H none ρ τ.n t r (evalLoop B.k C.prog f ews m ts ws body) := by
  have ⟨c1, c2, c3⟩ := canonAll_ok h.facts iv hca
  refine ⟨c1, c2, ?_⟩
  subst e2
  have lo : LoopOk B ρ l := {
    n0 := by rw [e1]; exact h.n0
    n := by rw [e1]; exact e3
    good := c3
    facts := by rw [e1, e4]; exact h.facts
    low0 := by rw [e5]; exact h.low0
    low := by rw [e5]; exact h.low
    byte := e6 }
  have g := ih B H l body env r hw (by rw [e1]; exact hv) lo (suits_ok lo (Nat.le_of_eq e1) h iv c1 c2 hs) (by rw [e1]; exact hO) c1 c2
  rw [e1] at g; exact g

theorem loop_ok {H : Hand} {L : Option Loop} {ts : List IntTy} {inits : List Atom} {body : Exp} {env : List Tm} {r : Option (List Tm × Sym)} (ih : LoopsOk C f)
    (hw : walk C H L (.loop ts inits body) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.loop ts inits body)) := by
  simp only [walk] at hw
  split at hw
  · rename_i vs τ hi ht
    have iv := atoms_are hv hi
    have ⟨_, hto⟩ := runTo_ok (B := B) (m := m) _ far h ht
    have hn := runTo_n _ far ht
    obtain ⟨hca, hw⟩ := ite_some hw
    obtain ⟨hs, hw⟩ := ite_some hw
    simp only [eval]
    refine Done.bind hto fun t h' => ?_
    have hv' : Are ρ τ.n env ews := by rw [hn]; exact hv
    have iv' : Are ρ τ.n vs (inits.map (Atom.eval ews)) := by rw [hn]; exact iv
    have e3 : τ.n + (fresh ts τ.n).length = τ.n + ts.length := by rw [fresh_length]
    obtain ⟨c1, c2, g⟩ := loop_head (τ := τ) (ts := ts) (vs := vs) (B := B) (m := m) (t := t) (ρ := ρ) (ews := ews) (H := H) ih rfl rfl e3 rfl rfl rfl hca hs hw h' hv' iv' (by rw [hn]; exact hO)
    rw [List.length_map] at c1
    simp only [c1, ite_true, c2]
    rw [hn] at g
    exact g.outer
  · exact absurd hw (by simp)

theorem recur_ok {H : Hand} {L : Option Loop} {args : List Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.recur args) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews)
    (hL : ∀ L', L = some L' → L'.n ≤ σ.n ∧ LoopOk B ρ L') :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.recur args)) := by
  simp only [walk] at hw
  split at hw
  · rename_i l vs τ hi ht
    have iv := atoms_are hv hi
    have ⟨_, hto⟩ := runTo_ok (B := B) (m := m) _ far h ht
    have hn := runTo_n _ far ht
    split at hw
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have ⟨hl1, hl2⟩ := hL l rfl
      simp only [eval, Done]
      refine hto.mono fun t h' => ?_
      have iv' : Are ρ τ.n vs (args.map (Atom.eval ews)) := by rw [hn]; exact iv
      have ⟨c1, c2, _⟩ := canonAll_ok h'.facts iv' hc.1
      exact ⟨l, rfl, ⟨c1, c2⟩, suits_ok hl2 (by omega) h' iv' c1 c2 hc.2⟩
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

/-! ### Calls -/

theorem ofNat_ofInt8 (x : W) : x - 8 = x + BitVec.ofInt 64 (-8) := by rw [BitVec.sub_eq_add_neg]; rfl

theorem poke_low {τ : Sym} {o : Int} {v : Option Tm} (e : σ.poke o v = some τ) : o ≤ -8 ∧ τ.low ≤ o ∧ τ.byte = σ.byte ∧ τ.facts = σ.facts := by
  unfold Sym.poke at e
  split at e
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases e; exact ⟨hc.1, Int.min_le_right _ _, rfl, rfl⟩
  · exact absurd e (by simp)

theorem argRegs_ne4 (b : Bool) (k i : Nat) {r : Reg} (h : argPlace b k i = .inl r) : r ≠ 4 := by
  unfold argPlace at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · generalize (if b = true then 2 else 1) = c at h
      split at h
      · simp only [Sum.inl.injEq] at h
        subst h
        generalize i - c = j
        by_cases hi : j < 8
        · match j, hi with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [argRegs]; omega)]; decide
      · exact absurd h (by simp)

theorem argPlace_pos (b : Bool) (k i : Nat) {q : Int} (h : argPlace b k i = .inr q) : 8 ≤ q := by
  unfold argPlace at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · generalize (if b = true then 2 else 1) = c at h
      split at h
      · exact absurd h (by simp)
      · simp only [Sum.inr.injEq] at h; omega

/-! ### Errors and calls -/

theorem jumps_ok {e : Tm} {w : W} {y z : Sym} (h : Rep B ρ σ s m) (ie : Is ρ σ.n e w) (hj : jumps C e σ = some (y, z)) :
    y.n = σ.n ∧ z.n = σ.n ∧ To C.code B.k s fun t => Rep B ρ (if w = 0 then z else y) t m := by
  unfold jumps at hj
  split at hj
  · rename_i c yes no hev
    split at hj
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨e1, e2⟩ := hj; subst e1 e2 hc
      have hn := runEv_n far hev
      simp only [Ev.names] at hn
      refine ⟨hn.1, hn.2, (runEv_ok far h hev).bind ?_⟩
      rintro t ⟨b, t', g1, g2, g3⟩
      refine .next g2 (.now ?_)
      have e := g1.2.symm.trans (truthy_is (F := σ.facts) ie).2
      by_cases h0 : w = 0
      · subst h0
        have : b = false := by cases b <;> simp [bit] at e ⊢
        subst this; simp only [Bool.false_eq_true, ite_false] at g3
        simp only [ite_true]; exact g3
      · have hb : (w != 0) = true := by simpa using h0
        rw [hb] at e
        have : b = true := by cases b <;> simp [bit] at e ⊢
        subst this; simp only [ite_true] at g3
        simp only [h0, ite_false]; exact g3
    · exact absurd hj (by simp)
  · exact absurd hj (by simp)

theorem jumps_n {e : Tm} {y z : Sym} (hj : jumps C e σ = some (y, z)) : y.n = σ.n := by
  unfold jumps at hj
  split at hj
  · rename_i c yes no hev
    split at hj
    · simp only [Option.some.injEq, Prod.mk.injEq] at hj
      have hn := runEv_n far hev
      simp only [Ev.names] at hn
      rw [← hj.1]; exact hn.1
    · exact absurd hj (by simp)
  · exact absurd hj (by simp)

theorem onWay_n {e : Tm} : ∀ (k : Nat) (σ : Sym), (onWay C e k σ).n = σ.n
  | 0, _ => rfl
  | k + 1, σ => by
    unfold onWay
    split
    · rename_i yes no hj; exact (onWay_n k yes).trans (jumps_n hj)
    · rfl

theorem onWay_ok {e : Tm} {w : W} (h0 : w ≠ 0) : ∀ (k : Nat) {σ : Sym} {s : State}, Rep B ρ σ s m → Is ρ σ.n e w →
    To C.code B.k s fun t => Rep B ρ (onWay C e k σ) t m
  | 0, _, _, h, _ => .now h
  | k + 1, σ, s, h, ie => by
    unfold onWay
    split
    · rename_i yes no hj
      have ⟨j1, _, j2⟩ := jumps_ok h ie hj
      simp only [h0, ite_false] at j2
      rw [← j1] at ie
      exact j2.bind fun t K => onWay_ok h0 k (σ := yes) (s := t) K ie
    · exact .now h

theorem leaves_ok {H : Hand} {e a : Tm} {we wa : W} (h : Rep B ρ σ s m) (ie : Is ρ σ.n e we) (ia : Is ρ σ.n a wa) (h0 : we ≠ 0) (hO : HandOk B ρ σ.n H)
    (hl : leaves C H σ e a = true) : Thrown C B H ρ s we wa m := by
  have hw := onWay_ok (C := C) h0 far h ie
  have wn := onWay_n (C := C) (e := e) far σ
  cases H with
  | fn r =>
    simp only [leaves, Bool.and_eq_true] at hl
    obtain ⟨hr, hl⟩ := hl
    split at hl
    · rename_i τ hev
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hl
      refine hw.bind fun s' h' => (runEv_ok far h' hev).bind ?_
      rintro t ⟨g, nx, hcode⟩
      have at00 : B.at 0 = B.sp := by simp [Base.at]
      have r4 : t.r 4 = B.sp := (g.regs 4 _ c1).2.symm.trans g.sp
      have ⟨s1, s2⟩ := g.slot c3
      have pcv : ld t.mem (t.r 4) 8 = ρ 1 := by rw [r4, ← at00]; exact s2.2.symm
      have nf : B.k.faults (t.r 4) = false := by rw [r4, ← at00]; exact has_no_fault s1
      have hst : step C.code B.k t = .next { t with pc := (ld t.mem (t.r 4) 8).toNat, r := put t.r 4 (t.r 4 + 8) } := by
        simp only [step, hcode, nf]; rfl
      refine .next hst (.now ⟨h0, hr, by simp only [pcv], by simp only [put, ite_true, r4], ?_, ?_, ?_, g.above, g.out, g.io⟩)
      · simp only [put]; exact (g.regs 5 _ c2).2.symm
      · simp only [put]; exact (g.regs 3 _ c4).2.symm.trans ie.2
      · simp only [put]; exact (g.regs 14 _ c5).2.symm.trans ia.2
    · exact absurd hl (by simp)
  | «catch» l =>
    simp only [leaves] at hl
    split at hl
    · rename_i τ ht
      simp only [Bool.and_eq_true] at hl
      have hn := (runTo_n _ far ht).trans wn
      refine hw.bind fun s' h' => (runTo_ok (B := B) (m := m) _ far h' ht).2.mono fun t g => ⟨h0, ?_⟩
      have iv : Are ρ τ.n [e, a] [we, wa] := by rw [hn]; exact .cons ie (.cons ia .nil)
      have ⟨c1, c2, _⟩ := canonAll_ok g.facts iv hl.1
      have := hO.1
      simp only [Hand.below] at this
      exact suits_ok (hO.2 l rfl) (by omega) g iv c1 c2 hl.2
    · exact absurd hl (by simp)

/-- After a call: what lies above the stack pointer is as it was. -/
theorem back_ok {ρ' : Names} {σ1 τ : Sym} {t t1 t2 : State} {m' : Mem} {o : Int} {bp : Tm} {nx : Nat} {names : List Tm} {r0 r3 r14 r15 : Option Tm}
    (h1 : Rep B ρ τ t m) (h2 : Rep B ρ σ1 t1 m) (n1 : σ1.n = τ.n) (hbp : τ.reg 5 = some bp) (ho : (B.k.lim : Int) ≤ B.sp.toNat + (o - 8)) (ho' : o ≤ 0)
    (ag : Agree τ.n ρ ρ') (q1 : t2.pc = nx) (q2 : t2.r 4 = t.r 4) (q3 : t2.r 5 = t.r 5)
    (hr0 : ∀ u, r0 = some u → Is ρ' (τ.n + names.length) u (t2.r 0)) (hr3 : ∀ u, r3 = some u → Is ρ' (τ.n + names.length) u (t2.r 3))
    (hr14 : ∀ u, r14 = some u → Is ρ' (τ.n + names.length) u (t2.r 14))
    (hr15 : ∀ u, r15 = some u → Is ρ' (τ.n + names.length) u (t2.r 15))
    {lo : Nat} (hlo : (lo : Int) ≤ B.sp.toNat + o) (q8 : ∀ x : W, lo ≤ x.toNat → x.toNat < B.k.top → t2.mem x = t1.mem x)
    (q9 : ∀ x : W, ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < B.k.top) → t2.mem x = m' x) (q10 : t2.mem.io = m'.io) :
    Rep B ρ' (σ1.back τ o bp nx names r0 r3 r14 r15) t2 m' := by
  have hr := B.room; have htop := B.top; have hlow := B.low
  have hle : τ.n ≤ τ.n + names.length := Nat.le_add_right _ _
  have ea := at_nat B (o := o - 8) (by omega) (by omega)
  exact {
    pc := q1
    sp := by rw [← ag 0 h1.n0]; exact h1.sp
    n0 := by have := h1.n0; simp only [Sym.back]; omega
    regs := by
      intro r' u e
      have get : ∀ (r' : Reg), ((((List.replicate 16 none).set 0 r0 |>.set 3 r3 |>.set 4 (τ.reg 4) |>.set 5 (some bp) |>.set 14 r14 |>.set 15 r15)[r'.val]?).join : Option Tm) =
          if r' = 15 then r15 else if r' = 14 then r14 else if r' = 5 then some bp else if r' = 4 then τ.reg 4 else if r' = 3 then r3 else if r' = 0 then r0 else none := by
        intro r'
        generalize τ.reg 4 = x4
        revert r'
        intro ⟨i, hi⟩
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
        | i + 16, h => exact absurd h (by omega)
      simp only [Sym.back, Sym.reg] at e get ⊢
      rw [get r'] at e
      split at e
      · rename_i hr'; subst hr'; exact hr15 u e
      split at e
      · rename_i hr'; subst hr'; exact hr14 u e
      · split at e
        · rename_i hr'; subst hr'; cases e
          rw [q3]; exact ag.is hle (h1.regs 5 _ hbp)
        · split at e
          · rename_i hr'; subst hr'
            rw [q2]; exact ag.is hle (h1.regs 4 u e)
          · split at e
            · rename_i hr'; subst hr'; exact hr3 u e
            · split at e
              · rename_i hr'; subst hr'; exact hr0 u e
              · exact absurd e (by simp)
    fl := by intro _ _ _ e; exact absurd e (by simp [Sym.back])
    frame := by
      intro o' u e
      simp only [Sym.back] at e ⊢
      rw [List.mem_filter, decide_eq_true_iff] at e
      have ⟨g1, g2⟩ := h2.frame o' u e.1
      refine ⟨g1, ?_⟩
      have g3 := g1.1; have g4 := g1.2; have g5 := e.2
      simp only at g5
      have eb := at_nat B (o := o') (by omega) (by omega)
      have : ld t2.mem (B.at o') 8 = ld t1.mem (B.at o') 8 := by
        refine ld_congr fun i hi => q8 _ ?_ ?_
        · rw [addr_nat (by omega)]; omega
        · rw [addr_nat (by omega)]; omega
      rw [this]; rw [n1] at g2; exact ag.is hle g2
    low0 := h2.low0
    low := h2.low
    facts := ag.facts hle h1.facts
    byte := by intro _ _ e; exact absurd e (by simp [Sym.back])
    out := q9
    io := q10
    above := by
      intro x x1 x2
      rw [q8 x (by omega) x2]; exact h2.above x x1 x2 }

theorem pieceTy_good (k : Nat) : (pieceTy k).good := by
  have all : ∀ f ∈ floats, (IntTy.mk f.top f.signed).good := by simp [floats, IntTy.good]
  simp only [pieceTy, pieceTop]
  split
  · split <;> simp [IntTy.good]
  · split
    · rename_i f h; exact all f (List.mem_of_getElem? h)
    · simp [IntTy.good]

theorem pieceTy_out (k : Nat) (w : W) : (pieceTy k).canon w = pieceOut k w := by
  unfold pieceOut
  split
  · rename_i h; exact canon_signed (pieceTy_good k) h w
  · rename_i h; exact canon_unsigned (pieceTy_good k) (by simpa [pieceTy] using h) w

theorem after_io (m : Mem) (k lo hi : Nat) : (m.after k lo hi).io = m.io := by
  unfold Mem.after; split <;> rfl

theorem after_in {m : Mem} {k lo hi : Nat} {x : W} (h1 : lo ≤ x.toNat) (h2 : x.toNat < hi) : m.after k lo hi x = m x := by
  unfold Mem.after; split
  · simp only [h1, h2, and_self, ite_true]
  · rfl

theorem after_out {m m' : Mem} {k lo hi : Nat} {x : W} (ha : m.answer = m'.answer) (h : True → m x = m' x) (hx : ¬ (lo ≤ x.toNat ∧ x.toNat < hi)) :
    m.after k lo hi x = m'.after k lo hi x := by
  unfold Mem.after; split
  · simp only [if_neg hx, ha]
  · exact h trivial

theorem piece_ok {H : Hand} {L : Option Loop} {k : Nat} {as : List Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.piece k as) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.piece k as)) := by
  simp only [walk] at hw
  split at hw
  · rename_i vs k' nx τ hi hev
    have iv := atoms_are hv hi
    split at hw
    · rename_i o bp ho hbp
      obtain ⟨hkg, hw⟩ := ite_some hw
      obtain ⟨hk, ⟨o0, ol⟩, hg⟩ := hkg
      subst hk
      simp only [true_and, o0, ol, hg, ite_true, Option.some.injEq] at hw; subst hw
      have hn := runEv_n far hev
      simp only [Ev.names] at hn
      simp only [eval]
      refine Done.bind (runEv_ok far h hev) ?_
      rintro t ⟨h1, h2, hcode⟩
      rw [Option.bind_eq_some_iff] at ho
      obtain ⟨q, h4, ho⟩ := ho
      have hat := off_at h1.sp ho (h1.regs 4 q h4)
      by_cases hf : (t.r 4).toNat < B.k.lim + 256
      · exact .fault ⟨t, .refl _, .inl (by simp only [step, hcode, hf, ite_true])⟩
      · have eargs : (pieceRegs k).map t.r = as.map (Atom.eval ews) := by
          rw [← hn] at iv
          generalize as.map (Atom.eval ews) = ws at iv ⊢
          generalize pieceRegs k = rs at hg ⊢
          clear hw hi
          induction iv generalizing rs with
          | nil => cases rs with | nil => rfl | cons _ _ => simp at hg
          | cons x _ ih =>
            cases rs with
            | nil => simp at hg
            | cons r rs =>
              simp only [List.map_cons, List.cons.injEq] at hg ⊢
              exact ⟨(h1.regs _ _ hg.1).2.symm.trans x.2, ih rs hg.2⟩
        have hio : (t.mem.told (.piece k (as.map (Atom.eval ews)))).io = (m.told (.piece k (as.map (Atom.eval ews)))).io := by simp only [Mem.told, h1.io]
        have hans : (t.mem.told (.piece k (as.map (Atom.eval ews)))).answer = (m.told (.piece k (as.map (Atom.eval ews)))).answer := by simp only [Mem.answer, hio]
        have hst := show step C.code B.k t = _ by simp only [step, hcode, if_neg hf, eargs]; rfl
        refine Done.go (.one hst) ?_
        let v : Tm := .sym τ.n (pieceTy k)
        have ag := named_agree ρ τ.n [pieceOut k (m.told (.piece k (as.map (Atom.eval ews)))).answer.1]
        have i1 : Is (named ρ τ.n [pieceOut k (m.told (.piece k (as.map (Atom.eval ews)))).answer.1]) (τ.n + 1) v (pieceOut k (m.told (.piece k (as.map (Atom.eval ews)))).answer.1) := by
          have e : named ρ τ.n [pieceOut k (m.told (.piece k (as.map (Atom.eval ews)))).answer.1] τ.n = pieceOut k (m.told (.piece k (as.map (Atom.eval ews)))).answer.1 := by simp [named]
          exact ⟨⟨by omega, pieceTy_good k, by rw [e, ← pieceTy_out]; exact canon_canon _ (good_top (pieceTy_good k)) _⟩, e⟩
        have hr := B.room; have htop := B.top; have hlow := B.low
        have hl := h1.low
        have ol : τ.low - guard ≤ o := by simpa [Sym.near] using ol
        have ho0 : ((t.r 4).toNat : Int) = B.sp.toNat + o := by rw [hat]; exact at_nat B (by omega) (by omega)
        refine Done.val (show σ.n ≤ τ.n + 1 by omega) (ag.le (by omega)) (back_ok (r0 := some v) (r3 := none) (r14 := τ.reg 14) (r15 := τ.reg 15) (names := [v]) (nx := nx) (m' := (m.told (.piece k (as.map (Atom.eval ews)))).after k B.k.lim B.k.top)
          (o := o) (lo := (t.r 4).toNat) h1 h1 rfl hbp (by omega) (by omega) ag rfl (by simp) (by simp)
          (by intro u e; cases e; simp only [ite_true, hans]; exact i1) (by intro _ e; exact absurd e (by simp))
          (by intro u e; exact ag.is (Nat.le_succ _) (h1.regs 14 u e)) (by intro u e; exact ag.is (Nat.le_succ _) (h1.regs 15 u e))
          (by omega) (by intro x g1 g2; simp only [show ¬ x.toNat < (t.r 4).toNat by omega, and_false, ite_false]; exact after_in (by omega) g2)
          (by
            intro x hx
            have := B.k.lim
            have g : ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < (t.r 4).toNat) := by omega
            simp only [g, ite_false]; exact after_out hans (fun _ => h1.out x hx) hx) (by rw [after_io]; exact hio)) (.cons i1 .nil)
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem err_raises {k : Stack} {P : List Fun} {d : Fun} {ws : List W} {e a : W} {m' : Mem} (h : evalFun k P f d ws m = .err e a m') : d.raises = true := by
  cases f with
  | zero => simp [evalFun] at h
  | succ f =>
    simp only [evalFun] at h
    split at h
    · split at h <;> exact absurd h (by simp)
    · exact absurd h (by simp)
    · split at h
      · assumption
      · exact absurd h (by simp)
    · rename_i h1 h2; rw [h] at h2; exact absurd rfl (h2 _ _ _)

theorem u64_good : ∀ t ∈ [tu64, tu64], t.good := by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht; subst ht; simp [IntTy.good, tu64]

/-- From the call on: p is where the machine lands, the entry of the function or a jump to it. -/
theorem called_ok {H : Hand} {L : Option Loop} {g p nx : Nat} {d : Fun} {vs : List Tm} {ws : List W} {r : Option (List Tm × Sym)} (ih : FunsOk C f)
    (hd : C.prog[g]? = some d) (hw : called C H d.toSig vs nx σ = some r) (h1 : Rep B ρ σ s m) (iv : Are ρ σ.n vs ws) (hO : HandOk B ρ σ.n H)
    (hstep : step C.code B.k s = if B.k.faults (s.r 4 - 8) then .fault else
      .next { s with pc := p, r := put s.r 4 (s.r 4 - 8), mem := st s.mem (s.r 4 - 8) 8 (BitVec.ofNat 64 nx) })
    (hp : p = C.entry g ∨ ∃ n', C.code p = some (.jmp (C.entry g), n')) :
    ws.length = d.params.length ∧ canons d.params ws = ws ∧ Done C B H L ρ σ.n s r (evalFun B.k C.prog f d ws m) := by
  unfold called at hw
  split at hw
  · rename_i o bp ho hbp
    obtain ⟨hc, hw⟩ := ite_some hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hnx, hca⟩, hfine⟩, hargs⟩ := hc
    have ⟨c1, c2, _⟩ := canonAll_ok h1.facts iv hca
    refine ⟨c1, c2, ?_⟩
    split at hw
    · exact absurd hw (by simp)
    · rename_i σ1 hpoke
      -- the stack pointer
      rw [Option.bind_eq_some_iff] at ho
      obtain ⟨q, h4, ho⟩ := ho
      have hat := off_at h1.sp ho (h1.regs 4 q h4)
      have hat8 : s.r 4 - 8 = B.at (o - 8) := by rw [hat, ofNat_ofInt8, at_add]; rfl
      rw [hat8] at hstep
      cases hf : B.k.faults (B.at (o - 8)) with
      | true => rw [hf] at hstep; exact .fault ⟨s, .refl _, .inl hstep⟩
      | false =>
        rw [hf] at hstep
        simp only [Bool.false_eq_true, ite_false] at hstep
        refine Done.go (.one hstep) ?_
        have hgo : Go C.code B.k { s with pc := p, r := put s.r 4 (B.at (o - 8)), mem := st s.mem (B.at (o - 8)) 8 (BitVec.ofNat 64 nx) }
            { s with pc := C.entry g, r := put s.r 4 (B.at (o - 8)), mem := st s.mem (B.at (o - 8)) 8 (BitVec.ofNat 64 nx) } := by
          rcases hp with hp | ⟨n', hp⟩
          · rw [hp]; exact .refl _
          · exact .one (by simp only [step, hp])
        refine Done.go hgo ?_
        have h2 := h1.poke hpoke (BitVec.ofNat 64 nx) (fun t e => by cases e; exact Is.lit _) hf
        have ⟨p1, p2, p3, p4⟩ := poke_low hpoke
        have n1 := poke_n hpoke
        have hr := B.room; have htop := B.top; have hlow := B.low
        have hl := h2.low
        have ea := at_nat B (o := o - 8) (by omega) (by omega)
        have r4 : ∀ v : W, (put s.r 4 v) 4 = v := fun v => by simp [put]
        have ent : Entry B.k (C.entry g) d ws { s with pc := C.entry g, r := put s.r 4 (B.at (o - 8)), mem := st s.mem (B.at (o - 8)) 8 (BitVec.ofNat 64 nx) } m := {
          pc := rfl
          len := c1
          canon := c2
          low := hlow
          room := by simp only [r4]; omega
          top := htop
          out := h2.out
          io := h2.io
          args := by
            intro i w hw'
            have hlen := iv.length
            have hi' : i < vs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hw').1
            have hvi : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi'
            have ⟨w', g1, g2⟩ := iv.get hvi
            have : w' = w := by rw [hw'] at g1; exact (Option.some.inj g1).symm
            subst this
            have ha := List.all_eq_true.1 hargs (vs[i], i) (by rw [List.mem_zipIdx_iff_getElem?]; exact hvi)
            simp only at ha
            rw [← hlen]
            split
            · rename_i r' hpl
              rw [hpl] at ha
              simp only [beq_iff_eq] at ha
              simp only [put, argRegs_ne4 _ _ _ hpl, ite_false]
              exact (h1.regs _ _ ha).2.symm.trans g2.2
            · rename_i q hpl
              rw [hpl] at ha
              simp only [beq_iff_eq] at ha
              have hq := argPlace_pos _ _ _ hpl
              have ⟨g3, g4⟩ := h1.slot ha
              simp only [r4]
              have g5 := g3.1; have g6 := g3.2
              refine ⟨by omega, ?_⟩
              rw [at_add]
              have eb := at_nat B (o := o - 8 + q) (by omega) (by omega)
              rw [ld_st_other (by omega) (by omega) (by omega)]
              exact g4.2.symm.trans g2.2 }
        have R := ih g d hd ent
        have b4 : B.at (o - 8) + 8 = s.r 4 := by rw [← hat8, BitVec.sub_add_cancel]
        have pcv : (ld (st s.mem (B.at (o - 8)) 8 (BitVec.ofNat 64 nx)) (B.at (o - 8)) 8).toNat = nx := by
          rw [ld_st, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnx
        cases hres : evalFun B.k C.prog f d ws m with
        | fuel => trivial
        | wrong => trivial
        | stuck => rw [hres] at R; exact R
        | recur _ _ => rw [hres] at R; exact .fault R
        | stop => rw [hres] at R; exact R
        | err e a m' =>
          rw [hres] at R
          simp only [Returned, r4] at R
          have hrs : d.toSig.raises = true := err_raises hres
          simp only [hrs, ite_true] at hw
          split at hw
          · rename_i τ' υ _ hj1 hj2
            obtain ⟨hlv, _⟩ := ite_some hw
            refine Done.bind R ?_
            rintro t2 ⟨q0, q1, q2, q3, q4, q5, q8, q9, q10⟩
            have ag := named_agree ρ σ.n [e, a]
            have hle : σ.n ≤ σ.n + 2 := by omega
            have ifr : Are (named ρ σ.n [e, a]) (σ.n + 2) (fresh [tu64, tu64] σ.n) [e, a] :=
              fresh_are rfl (by show [tu64.canon e, tu64.canon a] = [e, a]; rw [show tu64.canon e = e from canon64 _ _, show tu64.canon a = a from canon64 _ _]) u64_good (Nat.le_refl _)
            have ie : Is (named ρ σ.n [e, a]) (σ.n + 2) (.sym σ.n tu64) e := by cases ifr with | cons x _ => exact x
            have ia : Is (named ρ σ.n [e, a]) (σ.n + 2) (.sym (σ.n + 1) tu64) a := by cases ifr with | cons _ y => cases y with | cons y _ => exact y
            have K := back_ok (r0 := none) (r3 := (fresh [tu64, tu64] σ.n)[0]?) (r14 := (fresh [tu64, tu64] σ.n)[1]?) (r15 := none) (o := o) (lo := (B.at (o - 8)).toNat) (names := fresh [tu64, tu64] σ.n) (nx := nx)
              h1 h2 n1 hbp (by omega) (by omega) ag (q1.trans pcv) (q2.trans b4) (by rw [q3]; simp [put]) (by intro _ e; exact absurd e (by simp))
              (by intro u e; cases e; rw [q4]; exact ie) (by intro u e; cases e; rw [q5]; exact ia) (by intro _ e; exact absurd e (by simp)) (by omega) q8 q9 q10
            have ⟨j1, _, j2⟩ := jumps_ok K ie hj2
            simp only [q0, ite_false] at j2
            have j1' : υ.n = σ.n + 2 := j1
            refine Done.bind j2 fun t3 K3 => ?_
            exact Thrown.names ag hO.1 (leaves_ok K3 (by rw [j1']; exact ie) (by rw [j1']; exact ia) q0 (by rw [j1']; exact hO.names ag hle) hlv)
          · exact absurd hw (by simp)
        | val outs m' =>
          rw [hres] at R
          simp only [Returned, r4] at R
          refine Done.bind R ?_
          rintro t2 ⟨q0, q1, q2, q3, q4, ⟨q5, q6⟩, q7, q15, q8, q9, q10⟩
          have ag := named_agree ρ σ.n outs
          have hgood : ∀ t ∈ d.outs, t.good := fun t ht => fine_good (List.all_eq_true.1 hfine t ht)
          have ifr : Are (named ρ σ.n outs) (σ.n + (fresh d.outs σ.n).length) (fresh d.outs σ.n) outs := by
            rw [fresh_length]; exact fresh_are q5 q6 hgood (Nat.le_refl _)
          have hle : σ.n ≤ σ.n + (fresh d.outs σ.n).length := Nat.le_add_right _ _
          have K : ∀ r3, (∀ u, r3 = some u → Is (named ρ σ.n outs) (σ.n + (fresh d.outs σ.n).length) u (t2.r 3)) →
              Rep B (named ρ σ.n outs) (σ1.back σ o bp nx (fresh d.outs σ.n) (if d.heap ∧ d.outs.length = 1 then none else (fresh d.outs σ.n)[0]?) r3
                ((σ.reg 14).map fun x => mkAdd x (.lit (BitVec.ofNat 64 d.grow))) (if d.heap then (fresh d.outs σ.n)[d.outs.length - 1]? else σ.reg 15)) t2 m' := fun r3 hr3 =>
            back_ok (o := o) (lo := (B.at (o - 8)).toNat) h1 h2 n1 hbp (by omega) (by omega) ag (q1.trans pcv) (q2.trans b4) (by rw [q3]; simp [put])
              (by
                intro u e
                split at e
                · exact absurd e (by simp)
                · rename_i hne
                  have ⟨w, g1, g2⟩ := ifr.get e
                  have e0 : outPlace d.heap outs.length 0 = 0 := by
                    unfold outPlace; rw [q5]; split
                    · rename_i hx; exact absurd ⟨hx.1, hx.2.symm⟩ hne
                    · rfl
                  have := q7 0 w g1
                  rw [e0] at this; rw [this]; exact g2) hr3
              (by
                intro u e
                rw [Option.map_eq_some_iff] at e; obtain ⟨u', e, e'⟩ := e; subst e'
                rw [q4]
                have : (put s.r 4 (B.at (o - 8))) 14 = s.r 14 := by simp [put]
                rw [this]
                exact mkAdd_is (ag.is hle (h1.regs 14 u' e)) (Is.lit _))
              (by
                intro u e
                split at e
                · rename_i hh
                  have ⟨w, g1, g2⟩ := ifr.get e
                  have hlt := (List.getElem?_eq_some_iff.1 g1).1
                  have e0 : outPlace d.heap outs.length (d.outs.length - 1) = 15 := by
                    unfold outPlace; rw [if_pos ⟨hh, by omega⟩]
                  have := q7 _ w g1
                  rw [e0] at this; rw [this]; exact g2
                · rename_i hh
                  rw [q15 (by simpa using hh)]
                  have : (put s.r 4 (B.at (o - 8))) 15 = s.r 15 := by simp [put]
                  rw [this]
                  exact ag.is hle (h1.regs 15 u e)) (by omega) q8 q9 q10
          cases hrs : d.toSig.raises with
          | false =>
            simp only [hrs, Bool.false_eq_true, ite_false, Option.some.injEq] at hw
            subst hw
            exact Done.val (ρ' := named ρ σ.n outs) hle ag (K none (by simp)) ifr
          | true =>
            simp only [hrs, ite_true] at hw
            split at hw
            · rename_i τ' υ _ hj1 hj2
              obtain ⟨_, hw⟩ := ite_some hw
              simp only [Option.some.injEq] at hw; subst hw
              have ⟨_, j1, j2⟩ := jumps_ok (K (some (.lit 0)) (by intro u e; cases e; rw [q0 hrs]; exact Is.lit _)) (Is.lit 0) hj1
              simp only [ite_true] at j2
              have j1' : τ'.n = σ.n + (fresh d.outs σ.n).length := j1
              refine Done.bind j2 fun t3 K3 => ?_
              exact Done.val (ρ' := named ρ σ.n outs) (by omega) ag K3 (by rw [j1']; exact ifr)
            · exact absurd hw (by simp)
  · exact absurd hw (by simp)

theorem call_ok {H : Hand} {L : Option Loop} {g : Nat} {args : List Atom} {env : List Tm} {r : Option (List Tm × Sym)} (ih : FunsOk C f)
    (hw : walk C H L (.call g args) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.call g args)) := by
  simp only [walk] at hw
  split at hw
  · rename_i vs pc nx τ d hi hev hd
    obtain ⟨hpc, hw⟩ := ite_some hw
    have iv := atoms_are hv hi
    have hn := runOn_n 9 hev
    simp only [Ev.names] at hn
    refine Done.bind (runOn_ok 9 h hev) ?_
    rintro t ⟨h1, hcode⟩
    rw [← hn] at iv hO ⊢
    have ⟨c1, c2, D⟩ := called_ok (L := L) ih hd hw h1 iv hO (p := pc) (by simp only [step, hcode]) (.inl hpc)
    rw [List.length_map] at c1
    simp only [eval, hd, c1, ite_true, c2]
    exact D
  · exact absurd hw (by simp)

theorem at_ok (hC : checkCode C = true) {g : Nat} {d : Fun} (hd : C.prog[g]? = some d) {a : Nat} (ha : a ∈ d.at') :
    a = C.entry g ∨ ∃ n', C.code a = some (.jmp (C.entry g), n') := by
  have hck : checkFun C g d = true := by
    unfold checkCode at hC
    exact List.all_eq_true.1 hC (d, g) (by rw [List.mem_zipIdx_iff_getElem?]; exact hd)
  unfold checkFun at hck
  simp only [Bool.and_eq_true] at hck
  have := List.all_eq_true.1 hck.1.1.1.1 a ha
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with e | e
  · exact .inl e
  · right
    split at e
    · rename_i t n' hc; simp only [beq_iff_eq] at e; subst e; exact ⟨n', hc⟩
    · exact absurd e (by simp)

theorem callv_ok (hC : checkCode C = true) {H : Hand} {L : Option Loop} {sg : Sig} {a : Atom} {args : List Atom} {env : List Tm} {r : Option (List Tm × Sym)} (ih : FunsOk C f)
    (hw : walk C H L (.callv sg a args) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.callv sg a args)) := by
  simp only [walk] at hw
  split at hw
  · rename_i ta vs x nx τ ha hi hev
    obtain ⟨hx, hw'⟩ := ite_some hw
    subst hx
    have ia := atom_is hv ha
    have iv := atoms_are hv hi
    have hn := runOn_n 9 hev
    simp only [Ev.names] at hn
    simp only [eval]
    split
    · trivial
    · rename_i d hf
      split
      · rename_i hsg
        subst hsg
        have ⟨g, hd⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
        have hat := List.find?_some hf
        simp only [List.contains_iff_mem] at hat
        have hp := at_ok hC hd hat
        refine Done.bind (runOn_ok 9 h hev) ?_
        rintro t ⟨x, h1, h3, hcode⟩
        have ex : t.r x = a.eval ews := h3.2.symm.trans ia.2
        rw [← hn] at iv hO ⊢
        have ⟨c1, c2, D⟩ := called_ok (L := L) ih hd hw' h1 iv hO (p := (a.eval ews).toNat) (by simp only [step, hcode, ex]) hp
        rw [List.length_map] at c1
        simp only [c1, ite_true, c2]
        exact D
      · trivial
  · exact absurd hw (by simp)

theorem raise_ok {H : Hand} {L : Option Loop} {e a : Atom} {env : List Tm} {r : Option (List Tm × Sym)}
    (hw : walk C H L (.raise e a) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews) (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.raise e a)) := by
  simp only [walk] at hw
  split at hw
  · rename_i te ta yes no he ha hj
    obtain ⟨hl, _⟩ := ite_some hw
    rw [he, Option.getD_some] at hj
    have ie := atom_is hv he
    have ia := atom_is hv ha
    simp only [eval]
    split
    · trivial
    · rename_i h0
      have ⟨j1, _, j2⟩ := jumps_ok h ie hj
      simp only [h0, ite_false] at j2
      refine Done.bind j2 fun t K => ?_
      exact leaves_ok K (by rw [j1]; exact ie) (by rw [j1]; exact ia) h0 (by rw [j1]; exact hO) hl
  · exact absurd hw (by simp)

theorem try_ok {H : Hand} {L : Option Loop} {body hand : Exp} {env : List Tm} {r : Option (List Tm × Sym)} (ih : EvalOk C f)
    (hw : walk C H L (.try body hand) env σ = some r) {ews : List W} (h : Rep B ρ σ s m) (hv : Are ρ σ.n env ews)
    (hL : ∀ L', L = some L' → L'.n ≤ σ.n ∧ LoopOk B ρ L') (hO : HandOk B ρ σ.n H) :
    Done C B H L ρ σ.n s r (eval B.k C.prog (f + 1) ews m (.try body hand)) := by
  simp only [walk] at hw
  split at hw
  · exact absurd hw (by simp)
  · rename_i τ ht
    have ⟨_, hto⟩ := runTo_ok (B := B) (m := m) _ far h ht
    have hn := runTo_n _ far ht
    split at hw
    · exact absurd hw (by simp)
    · obtain ⟨rx, ry, w1, w2, d1, d2⟩ := sides hw (B := B) (ρ := ρ) (H := H) (L := L) (n := τ.n)
      rw [← hn] at hv hL hO ⊢
      refine Done.bind hto fun t h' => ?_
      have lo : ∀ {l : Loop}, l.n = τ.n → l.ts = [tu64, tu64] → l.σ.n = τ.n + 2 → l.σ.facts = τ.facts → l.σ.low = τ.low → l.σ.byte = none → LoopOk B ρ l :=
        fun e1 e2 e3 e4 e5 e6 => {
          n0 := by rw [e1]; exact h'.n0
          n := by rw [e1, e2]; exact e3
          good := by rw [e2]; exact u64_good
          facts := by rw [e1, e4]; exact h'.facts
          low0 := by rw [e5]; exact h'.low0
          low := by rw [e5]; exact h'.low
          byte := e6 }
      have g := ih B _ none body env τ rx w1 h' hv (by simp) ⟨Nat.le_refl _, by rintro l ⟨⟩; exact lo rfl rfl rfl rfl rfl rfl⟩
      simp only [eval]
      cases hr : eval B.k C.prog f ews m body with
      | err e a m' =>
        rw [hr] at g
        refine Done.bind g ?_
        rintro t2 ⟨_, ρ', ag, iv, K⟩
        have hle : τ.n ≤ τ.n + 2 := by omega
        have D := ih B H L hand _ _ ry w2 K ((ag.are hle hv).append iv)
          (fun L' e => ⟨by have := (hL L' e).1; show L'.n ≤ τ.n + 2; omega, (hL L' e).2.names (ag.le (hL L' e).1)⟩) (hO.names ag hle)
        exact d2 (D.names ag hle (fun L' e => (hL L' e).1) hO.1)
      | val vs m' =>
        rw [hr] at g
        exact d1 g
      | recur vs m' =>
        rw [hr] at g
        rcases g with g | ⟨t, _, _, h1, _⟩
        · exact g
        · exact absurd h1 (by simp)
      | _ => rw [hr] at g; exact g

theorem evals_step (hC : checkCode C = true) (he : EvalOk C f) (hl : LoopsOk C f) (hf : FunsOk C f) : EvalOk C (f + 1) := by
  intro B H L e env σ r hw ρ s m ews h hv hL hO
  cases e with
  | ret as =>
    simp only [walk, Option.map_eq_some_iff] at hw
    obtain ⟨vs, h1, h2⟩ := hw; subst h2
    simp only [eval]
    exact Done.val (Nat.le_refl _) (.refl _ _) h (atoms_are hv h1)
  | halt =>
    simp only [walk] at hw
    split at hw
    · rename_i hev
      have ⟨hs, _⟩ := ite_some hw
      simp only [eval, Done]
      rcases runEv_ok far h hev with g | ⟨t, g1, g2⟩
      · exact .inl g
      · exact .inr ⟨t, g1, stops_ok hs g2⟩
    · exact absurd hw (by simp)
  | arith => exact arith_ok hw h hv
  | cast => exact cast_ok hw h hv
  | wrap => exact wrap_ok hw h hv
  | cmp => exact cmp_ok hw h hv
  | need => exact need_ok hw h hv
  | within => exact within_ok hw h hv
  | load => exact load_ok hw h hv
  | store => exact store_ok hw h hv
  | ite => exact ite_ok he hw h hv hL hO
  | bind => exact bind_ok he hw h hv hL hO
  | loop => exact loop_ok hl hw h hv hO
  | recur => exact recur_ok hw h hv hL
  | call => exact call_ok hf hw h hv hO
  | callv => exact callv_ok hC hf hw h hv hO
  | never => simp only [eval]; trivial
  | raise => exact raise_ok hw h hv hO
  | «try» => exact try_ok he hw h hv hL hO
  | sys => exact sys_ok hw h hv
  | move => exact move_ok hw h hv
  | room => exact room_ok hw h hv
  | put => exact put_ok hw h hv
  | heapEnd => exact heapEnd_ok hw h hv
  | piece => exact piece_ok hw h hv

/-! ### Functions -/

/-- The names at the entry. -/
def entryNames (s : State) (vs : List W) : Names := fun i =>
  if i = 0 then s.r 4 else if i = 1 then ld s.mem (s.r 4) 8 else if i = 2 then s.r 5 else if i = 3 then s.r 15 else vs.getD (i - 4) 0

theorem fin_get (r : Reg) : (List.finRange 16)[r.val]? = some r := by
  rw [List.getElem?_eq_getElem (by simp)]; simp

theorem funs_step (hC : checkCode C = true) (he : EvalOk C f) : FunsOk C (f + 1) := by
  intro g d hd k vs s m E
  have hck : checkFun C g d = true := by
    unfold checkCode at hC
    exact List.all_eq_true.1 hC (d, g) (by rw [List.mem_zipIdx_iff_getElem?]; exact hd)
  unfold checkFun at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨_, hp0⟩, hpf⟩, hof⟩, hck⟩ := hck
  have hpg : ∀ t ∈ d.params, t.good := fun t ht => fine_good (List.all_eq_true.1 hpf t ht)
  let B : Base := { k, m0 := s.mem, sp := s.r 4, low := E.low, room := E.room, top := E.top }
  have at0 : ∀ q : Int, B.at q = s.r 4 + BitVec.ofInt 64 q := fun _ => rfl
  have at00 : B.at 0 = s.r 4 := by rw [at0]; simp
  let ρ := entryNames s vs
  let N := 4 + d.params.length
  have i0 : Is ρ N (.sym 0 tu64) (s.r 4) := ⟨⟨by omega, by simp [IntTy.good, tu64], canon64 _ _⟩, rfl⟩
  have i1 : Is ρ N (.sym 1 tu64) (ld s.mem (s.r 4) 8) := ⟨⟨by omega, by simp [IntTy.good, tu64], canon64 _ _⟩, rfl⟩
  have i2 : Is ρ N (.sym 2 tu64) (s.r 5) := ⟨⟨by omega, by simp [IntTy.good, tu64], canon64 _ _⟩, rfl⟩
  have i3 : Is ρ N (.sym 3 tu64) (s.r 15) := ⟨⟨by omega, by simp [IntTy.good, tu64], canon64 _ _⟩, rfl⟩
  have ips : Are ρ N (fresh d.params 4) vs := by
    refine .of (by rw [fresh_length, E.len]) fun i t w h1 h2 => ?_
    rw [fresh_get, Option.map_eq_some_iff] at h1
    obtain ⟨u, h3, h4⟩ := h1; subst h4
    have hi : i < d.params.length := (List.getElem?_eq_some_iff.1 h3).1
    have e : ρ (4 + i) = w := by
      show entryNames s vs (4 + i) = w
      simp only [entryNames, show ¬ 4 + i = 0 by omega, show ¬ 4 + i = 1 by omega, show ¬ 4 + i = 2 by omega, show ¬ 4 + i = 3 by omega, ite_false,
        show 4 + i - 4 = i by omega, List.getD_eq_getElem?_getD, h2, Option.getD_some]
    exact ⟨⟨by omega, hpg u (List.mem_of_getElem? h3), by rw [e]; exact canons_get E.canon h3 h2⟩, e⟩
  have i4 : Is ρ N (.sym 4 tu64) (s.r 14) := by
    simp only [beq_iff_eq] at hp0
    have p0 : d.params[0]? = some tu64 := by rw [← List.head?_eq_getElem?]; exact hp0
    have ⟨w, g1, g2⟩ := ips.get (i := 0) (t := .sym 4 tu64) (by rw [fresh_get, p0]; rfl)
    have := E.args 0 w g1
    have h0 : argPlace d.heap vs.length 0 = .inl 14 := by simp [argPlace]
    rw [h0] at this
    simp only at this
    rw [this]; exact g2
  have hroom := E.room; have htop := E.top; have hlow := E.low
  have hlen : (fresh d.params 4).length = vs.length := ips.length
  have start : Rep B ρ (entrySym (C.entry g) d.heap d.params) s m := {
    pc := E.pc
    sp := rfl
    n0 := by simp only [entrySym]; omega
    regs := by
      intro r t e
      simp only [entrySym, fresh_length] at e ⊢
      simp only [Sym.reg, List.getElem?_map, fin_get, Option.map_some, Option.join_some] at e
      split at e
      · rename_i h; subst h; cases e; exact i0
      · split at e
        · rename_i h; subst h; cases e; exact i2
        split at e
        · rename_i h; rw [h.1]; cases e; exact i3
        · -- a parameter
          · rw [Option.map_eq_some_iff] at e
            obtain ⟨⟨p, i⟩, e1, e2⟩ := e
            simp only at e2; subst e2
            have e3 := List.find?_some e1
            have e4 := List.mem_of_find?_eq_some e1
            rw [List.mem_zipIdx_iff_getElem?] at e4
            simp only [beq_iff_eq] at e3 e4
            have ⟨w, g1, g2⟩ := ips.get e4
            have := E.args i w g1
            rw [← hlen, fresh_length, e3] at this
            simp only at this
            rw [this]; exact g2
    fl := by intro _ _ _ e; exact absurd e (by simp [entrySym])
    frame := by
      intro o t e
      simp only [entrySym, fresh_length] at e ⊢
      rcases List.mem_cons.1 e with e | e
      · cases e; refine ⟨⟨by show (k.lim : Int) ≤ (s.r 4).toNat + 0; omega, by show ((s.r 4).toNat : Int) + 0 + 8 ≤ k.top; omega⟩, ?_⟩
        rw [at00]; exact i1
      · simp only [List.mem_filterMap] at e
        obtain ⟨⟨p, i⟩, e1, e2⟩ := e
        rw [List.mem_zipIdx_iff_getElem?] at e1
        simp only at e1 e2
        split at e2
        · rename_i q hq
          cases e2
          have ⟨w, g1, g2⟩ := ips.get e1
          have := E.args i w g1
          rw [← hlen, fresh_length, hq] at this
          simp only at this
          have hq8 := argPlace_pos _ _ _ hq
          refine ⟨⟨by show (k.lim : Int) ≤ (s.r 4).toNat + _; omega, this.1⟩, ?_⟩
          rw [at0, this.2]; exact g2
        · exact absurd e2 (by simp)
    low0 := Int.le_refl _
    low := by show (k.lim : Int) ≤ (s.r 4).toNat + 0; omega
    facts := by intro f hf; exact absurd hf (by simp [entrySym])
    byte := by intro _ _ e; exact absurd e (by simp [entrySym])
    out := E.out
    io := E.io
    above := fun _ _ _ => rfl }
  have en : (entrySym (C.entry g) d.heap d.params).n = N := by simp only [entrySym, fresh_length]; rfl
  simp only [evalFun]
  cases hwk : walk C (.fn d.raises) none d.body (fresh d.params 4) (entrySym (C.entry g) d.heap d.params) with
  | none => rw [hwk] at hck; exact absurd hck (by simp)
  | some r =>
    have D := he B (.fn d.raises) none d.body _ _ r hwk start (by rw [en]; exact ips) (by simp) ⟨by rw [en]; show 3 ≤ 4 + _; omega, by simp⟩
    show Returned C.code B.k d s _
    cases hres : eval B.k C.prog f vs m d.body with
    | fuel => trivial
    | wrong => trivial
    | stuck => rw [hres] at D; exact D
    | stop => rw [hres] at D; exact D
    | recur ws m' =>
      rw [hres] at D
      simp only [Done] at D
      rcases D with D | ⟨_, _, _, h, _⟩
      · exact D
      · exact absurd h (by simp)
    | err e a m' =>
      rw [hres] at D
      show Returned C.code k d s (if d.raises then .err e a m' else .stuck)
      split
      · refine To.mono D fun t => ?_
        rintro ⟨h0, _, h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      · rename_i hne
        rcases D with D | ⟨_, _, _, h1, _⟩
        · exact D
        · exact absurd h1 hne
    | val ws m' =>
      rw [hres] at D
      simp only [Done] at D
      have R : To C.code B.k s fun t =>
        (d.raises = true → t.r 3 = 0) ∧ t.pc = (ld s.mem (s.r 4) 8).toNat ∧ t.r 4 = s.r 4 + 8 ∧ t.r 5 = s.r 5 ∧ t.r 14 = s.r 14 + BitVec.ofNat 64 d.grow ∧
        (ws.length = d.outs.length ∧ canons d.outs ws = ws) ∧ (∀ i w, ws[i]? = some w → t.r (outPlace d.heap ws.length i) = w) ∧ (d.heap = false → t.r 15 = s.r 15) ∧
        (∀ x : W, (s.r 4).toNat ≤ x.toNat → x.toNat < k.top → t.mem x = s.mem x) ∧
        (∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → t.mem x = m' x) ∧ t.mem.io = m'.io := by
        refine D.bind ?_
        rintro t ⟨us, τ, ρ', h1, h2, h3, h4, h5⟩
        subst h1
        rw [hwk] at hck
        simp only at hck
        split at hck
        · rename_i υ hev
          have hn := runEv_n far hev
          simp only [Ev.names] at hn
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
          obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c8⟩, c9⟩, c7⟩ := hck
          refine (runEv_ok far h4 hev).bind ?_
          rintro t2 ⟨h6, nx, hcode⟩
          rw [en] at h2 h3
          have back : ∀ (r : Reg) (u : Tm) (w : W), υ.reg r = some u → Is ρ N u w → t2.r r = w := fun r u w e hu =>
            (h6.regs r u e).2.symm.trans (h3.is h2 hu).2
          have r4 := back 4 _ _ c1 i0
          have ⟨s1, s2⟩ := h6.slot c4
          have pcv : ld t2.mem (t2.r 4) 8 = ld s.mem (s.r 4) 8 := by
            rw [r4, ← at00]; exact s2.2.symm.trans (by rw [at00]; exact (h3.is h2 i1).2)
          have nf : B.k.faults (t2.r 4) = false := by rw [r4, ← at00]; exact has_no_fault s1
          have hst : step C.code B.k t2 = .next { t2 with pc := (ld t2.mem (t2.r 4) 8).toNat, r := put t2.r 4 (t2.r 4 + 8) } := by
            simp only [step, hcode, nf]; rfl
          have h5' : Are ρ' υ.n us ws := by rw [hn]; exact h5
          have ⟨a1, a2, _⟩ := canonAll_ok h6.facts h5' c5
          refine .next hst (.now ⟨?_, by simp only [pcv], by simp only [put, ite_true, r4], ?_, ?_, ⟨a1, a2⟩, ?_, ?_, ?_, ?_, h6.io⟩)
          · intro hrs
            simp only [hrs, Bool.not_true, Bool.false_or, beq_iff_eq] at c8
            simp only [put]; exact (h6.regs 3 _ c8).2.symm
          · simp only [put]; exact back 5 _ _ c2 i2
          · simp only [put]; exact back 14 _ _ c3 (mkAdd_is i4 (Is.lit _))
          · intro i w e
            have hl5 := h5'.length
            have hi : i < us.length := by rw [hl5]; exact (List.getElem?_eq_some_iff.1 e).1
            have hu : us[i]? = some us[i] := List.getElem?_eq_getElem hi
            have ⟨w', g1, g2⟩ := h5'.get hu
            have : w' = w := by rw [e] at g1; exact (Option.some.inj g1).symm
            subst this
            have ha := List.all_eq_true.1 c7 (us[i], i) (by rw [List.mem_zipIdx_iff_getElem?]; exact hu)
            simp only [beq_iff_eq, hl5] at ha
            have ne : outPlace d.heap ws.length i ≠ 4 := by unfold outPlace; split <;> decide
            simp only [put, ne, ite_false]
            exact (h6.regs _ _ ha).2.symm.trans g2.2
          · intro hh
            simp only [hh, Bool.false_or, beq_iff_eq] at c9
            simp only [put]; exact back 15 _ _ c9 i3
          · exact h6.above
          · exact h6.out
        · exact absurd hck (by simp)
      show Returned C.code k d s (if ws.length = d.outs.length then .val (canons d.outs ws) m' else .stuck)
      split
      · exact R.mono fun t ⟨q0, q1, q2, q3, q4, ⟨q5, q6⟩, q7, q15, q8, q9⟩ => by
          rw [q6]; exact ⟨q0, q1, q2, q3, q4, ⟨q5, q6⟩, q7, q15, q8, q9⟩
      · rename_i hne
        rcases R with R | ⟨_, _, _, _, _, _, _, ⟨q5, _⟩, _⟩
        · exact R
        · exact absurd q5 hne

/-- What `checkCode` takes is right. For every function d of the program, wherever the machine is at its entry with the words vs in their
places and the memory m around the stack: if the program comes to a value, then so does the machine, with that value in rax and that
memory, the stack of the caller and the registers rbp and r14 as they were, and it goes on where it was called from; if a check of the
program fails, the machine comes to a trap. Or else the stack is used up. -/
theorem checked (hC : checkCode C = true) (f : Nat) : EvalOk C f ∧ LoopsOk C f ∧ FunsOk C f := by
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro B H L e env σ r _ ρ s m ews _ _ _ _; simp only [eval]; trivial
    · intro B H l body env r _ ρ s m ews ws _ _ _ _ _ _; simp only [evalLoop]; trivial
    · intro g d _ k vs s m _; simp only [evalFun]; trivial
  | succ f ih => exact ⟨evals_step hC ih.1 ih.2.1 ih.2.2, loops_step ih.1 ih.2.1, funs_step hC ih.1⟩

theorem code_right (hC : checkCode C = true) {g : Nat} {d : Fun} (hd : C.prog[g]? = some d) {k : Stack} {vs : List W} {s : State} {m : Mem}
    (h : Entry k (C.entry g) d vs s m) (f : Nat) : Returned C.code k d s (evalFun k C.prog f d vs m) := (checked hC f).2.2 g d hd h

end Ki.Code
