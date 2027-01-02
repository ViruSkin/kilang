import Ki.Code.Mem
/-! A step of `Sym` is a step of the processor. -/
namespace Ki.Code
open Ki

/-- What stays the same while a function runs: where the stack is, what the memory was at the entry, where the stack pointer was. -/
structure Base where
  k : Stack
  m0 : Mem
  sp : W
  low : guard ≤ k.lim
  room : k.lim ≤ sp.toNat ∧ sp.toNat + 8 ≤ k.top
  top : k.top + 8 < 2 ^ 64

/-- The word at the distance o from the stack pointer at the entry lies in the stack. -/
def Base.has (B : Base) (o : Int) : Prop := (B.k.lim : Int) ≤ B.sp.toNat + o ∧ B.sp.toNat + o + 8 ≤ B.k.top

def Base.at (B : Base) (o : Int) : W := B.sp + BitVec.ofInt 64 o

/-- The state s of the processor is one that σ describes, with the names ρ, and the memory of the program is m. -/
structure Rep (B : Base) (ρ : Names) (σ : Sym) (s : State) (m : Mem) : Prop where
  pc : s.pc = σ.pc
  sp : ρ 0 = B.sp
  n0 : 0 < σ.n
  regs : ∀ r t, σ.reg r = some t → Is ρ σ.n t (s.r r)
  fl : ∀ k x y, σ.fl = some (k, x, y) → ∃ a b, Is ρ σ.n x a ∧ Is ρ σ.n y b ∧ s.fl = some (k.flags a b)
  frame : ∀ o t, (o, t) ∈ σ.frame → B.has o ∧ Is ρ σ.n t (ld s.mem (B.at o) 8)
  low0 : σ.low ≤ 0
  low : (B.k.lim : Int) ≤ B.sp.toNat + σ.low
  facts : FactsOk ρ σ.n σ.facts
  byte : ∀ r t, σ.byte = some (r, t) → ∃ w, Is ρ σ.n t w ∧ s.r r &&& 255#64 = w &&& 255#64
  out : ∀ x : W, ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < B.k.top) → s.mem x = m x
  above : ∀ x : W, B.sp.toNat ≤ x.toNat → x.toNat < B.k.top → s.mem x = B.m0 x
  io : s.mem.io = m.io

theorem Sym.reg_set (σ : Sym) (r r' : Reg) (v : Option Tm) {t : Tm} (h : (σ.set r v).reg r' = some t) : (r' = r ∧ v = some t) ∨ (r' ≠ r ∧ σ.reg r' = some t) := by
  unfold Sym.set Sym.reg at h
  by_cases e : r' = r
  · subst e
    left; refine ⟨rfl, ?_⟩
    simp only [List.getElem?_set] at h
    split at h
    · split at h
      · simpa using h
      · simp at h
    · contradiction
  · right; refine ⟨e, ?_⟩
    have : ¬ r.val = r'.val := fun h => e (Fin.ext h.symm)
    simpa [Sym.reg, List.getElem?_set, this] using h

/-! ### Addresses -/

theorem toInt_mod (w : W) : BitVec.ofInt 64 w.toInt = w := BitVec.ofInt_toInt

theorem off_at {B : Base} {ρ : Names} {n : Nat} (h0 : ρ 0 = B.sp) {p : Tm} {o : Int} (h : p.off = some o) {w : W} (hw : Is ρ n p w) : w = B.at o := by
  unfold Tm.off at h
  split at h
  · cases h; rw [← hw.2]; simp [Tm.eval, h0, Base.at]
  · cases h; rw [← hw.2]; simp only [Tm.eval, Bin.run, h0, Base.at, toInt_mod]
  · exact absurd h (by simp)

theorem at_nat (B : Base) {o : Int} (h : (0 : Int) ≤ B.sp.toNat + o) (h' : B.sp.toNat + o < 2 ^ 64) : ((B.at o).toNat : Int) = B.sp.toNat + o := by
  unfold Base.at
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have := B.sp.isLt
  omega

theorem at_add (B : Base) (o p : Int) : B.at o + BitVec.ofInt 64 p = B.at (o + p) := by
  unfold Base.at; rw [BitVec.add_assoc, ← BitVec.ofInt_add]

/-- A place that is near and that the processor could touch is in the stack, or above what is known already. -/
theorem near_ok {B : Base} {l o : Int} (h0 : l ≤ 0) (hl : (B.k.lim : Int) ≤ B.sp.toNat + l) (hn : l - guard ≤ o)
    (hf : B.k.faults (B.at o) = false) : (B.k.lim : Int) ≤ B.sp.toNat + min l o := by
  have hg := B.low; have hr := B.room; have ht := B.top; have hs := B.sp.isLt
  by_cases h : l ≤ o
  · rw [Int.min_eq_left h]; exact hl
  · rw [Int.min_eq_right (by omega)]
    have e := at_nat B (o := o) (by omega) (by omega)
    simp only [Stack.faults, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
    omega

theorem has_no_fault {B : Base} {o : Int} (h : B.has o) : B.k.faults (B.at o) = false := by
  have ht := B.top
  have ⟨h1, h2⟩ := h
  have e := at_nat B (o := o) (by omega) (by omega)
  simp only [Stack.faults, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-! ### What the events mean -/

/-- What the machine does next in s, where `Sym` tells the event. -/
def EvOk (B : Base) (ρ : Names) (code : Nat → Option (Ins × Nat)) (s : State) (m : Mem) : Ev → Prop
  | .go σ => step code B.k s = .fault ∨ ∃ s', step code B.k s = .next s' ∧ Rep B ρ σ s' m
  | .br c y n => ∃ b s', Is ρ y.n c (bit b) ∧ step code B.k s = .next s' ∧ (if b then Rep B ρ y s' m else Rep B ρ n s' m)
  | .trap σ => step code B.k s = .trap ∧ Rep B ρ σ s m
  | .ret l σ => Rep B ρ σ s m ∧ ∃ nx, code s.pc = some (if l then .back else .ret, nx)
  | .call l t nx σ => Rep B ρ σ s m ∧ code s.pc = some (if l then .go t else .call t, nx)
  | .callr l a nx σ => ∃ x, Rep B ρ σ s m ∧ Is ρ σ.n a (s.r x) ∧ code s.pc = some (if l then .gor x else .callr x, nx)
  | .sys l nx σ => Rep B ρ σ s m ∧ σ.byte = none ∧ code s.pc = some (if l then .svc else .sys, nx)
  | .args d nx σ => Rep B ρ σ s m ∧ σ.byte = none ∧ code s.pc = some (.args d, nx)
  | .movs nx σ => Rep B ρ σ s m ∧ σ.byte = none ∧ code s.pc = some (.movs, nx)
  | .piece k nx σ => Rep B ρ σ s m ∧ σ.byte = none ∧ code s.pc = some (.piece k, nx)
  | .fsload d o nx σ => Rep B ρ σ s m ∧ σ.byte = none ∧ code s.pc = some (.fsload d o, nx)
  | .load w sx d p σ => σ.byte = none ∧ ∃ a s0, Is ρ σ.n p a ∧ Rep B ρ σ s0 m ∧ s0.mem = s.mem ∧
      step code B.k s = if B.k.faults a then .fault else .next { s0 with r := put s0.r d (widen w sx (ld s.mem a w)) }
  | .store w p v σ => ∃ a x s0, Is ρ σ.n p a ∧ Is ρ σ.n v x ∧ Rep B ρ σ s0 m ∧ s0.mem = s.mem ∧
      step code B.k s = if B.k.faults a then .fault else .next { s0 with mem := st s.mem a w x }

variable {B : Base} {ρ : Names} {σ : Sym} {s : State} {m : Mem}

/-- On to the next instruction. -/
theorem Rep.pcs (h : Rep B ρ σ s m) (p : Nat) : Rep B ρ { σ with pc := p, byte := none } { s with pc := p } m :=
  { h with pc := rfl, byte := fun _ _ e => by simp at e }

theorem Rep.set (h : Rep B ρ σ s m) (hb : σ.byte = none) (d : Reg) (v : Option Tm) (w : W) (hv : ∀ t, v = some t → Is ρ σ.n t w) :
    Rep B ρ (σ.set d v) { s with r := put s.r d w } m :=
  { h with
    regs := fun r t e => by
      rcases σ.reg_set d r v e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e1; simp only [put, ite_true]; exact hv t e2
      · simp only [put, e1, ite_false]; exact h.regs r t e2
    byte := fun r t e => by have : σ.byte = some (r, t) := e; rw [hb] at this; simp at this }

theorem Rep.flags (h : Rep B ρ σ s m) (g : Option (Fk × Tm × Tm)) (f : Option Flags)
    (hg : ∀ k x y, g = some (k, x, y) → ∃ a b, Is ρ σ.n x a ∧ Is ρ σ.n y b ∧ f = some (k.flags a b)) :
    Rep B ρ { σ with fl := g } { s with fl := f } m := { h with fl := hg }

theorem Rep.noflags (h : Rep B ρ σ s m) (f : Option Flags) : Rep B ρ { σ with fl := none } { s with fl := f } m :=
  h.flags none f fun _ _ _ e => by simp at e

theorem Rep.touch (h : Rep B ρ σ s m) (o : Int) (hn : σ.near o = true) (hf : B.k.faults (B.at o) = false) : Rep B ρ (σ.touch o) s m :=
  { h with
    low0 := by show min σ.low o ≤ 0; have := h.low0; omega
    low := near_ok h.low0 h.low (by simpa [Sym.near] using hn) hf }

theorem Rep.slot (h : Rep B ρ σ s m) {o : Int} {t : Tm} (e : σ.slot o = some t) : B.has o ∧ Is ρ σ.n t (ld s.mem (B.at o) 8) := by
  unfold Sym.slot at e
  rw [Option.map_eq_some_iff] at e
  obtain ⟨⟨p, x⟩, h1, h2⟩ := e
  have h3 := List.find?_some h1
  have h4 := List.mem_of_find?_eq_some h1
  simp only [beq_iff_eq] at h3 h2
  subst h3 h2; exact h.frame _ _ h4

theorem Rep.addr (h : Rep B ρ σ s m) {a : Addr} {p : Tm} (e : σ.addr a = some p) : Is ρ σ.n p (a.at s.r) := by
  unfold Sym.addr at e
  unfold Addr.at
  cases hb : σ.reg a.base with
  | none => simp [hb] at e
  | some b =>
    have hb' := h.regs _ _ hb
    cases hi : a.index with
    | none => simp [hb, hi] at e; subst e; exact mkAdd_is hb' (Is.lit _)
    | some q =>
      obtain ⟨i, k⟩ := q
      cases hx : σ.reg i with
      | none => simp [hb, hi, hx] at e
      | some x =>
        simp [hb, hi, hx] at e; subst e
        exact mkAdd_is (mkAdd_is hb' (mkMul_is (h.regs _ _ hx) (Is.lit _))) (Is.lit _)

/-- 8 bytes are written into the part of the stack that belongs to the function. -/
theorem Rep.poke (h : Rep B ρ σ s m) {o : Int} {v : Option Tm} {τ : Sym} (e : σ.poke o v = some τ) (w : W) (hv : ∀ t, v = some t → Is ρ σ.n t w)
    (hf : B.k.faults (B.at o) = false) : Rep B ρ τ { s with mem := st s.mem (B.at o) 8 w } m := by
  unfold Sym.poke at e
  split at e
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases e
    have ht := h.touch o hc.2 hf
    have hl := ht.low
    have hr := B.room; have htop := B.top; have hsp := B.sp.isLt; have hg := B.low
    have hmin : (σ.touch o).low ≤ o := Int.min_le_right _ _
    have ho : (B.k.lim : Int) ≤ B.sp.toNat + o := by omega
    have ea := at_nat B (o := o) (by omega) (by omega)
    have inside : ∀ x : W, (∀ i < 8, x = B.at o + BitVec.ofNat 64 i → False) ∨ (B.k.lim ≤ x.toNat ∧ x.toNat < B.sp.toNat) := by
      intro x
      by_cases hx : ∃ i, i < 8 ∧ x = B.at o + BitVec.ofNat 64 i
      · obtain ⟨i, hi, e⟩ := hx
        right; rw [e, addr_nat (by omega)]; omega
      · left; intro i hi e; exact hx ⟨i, hi, e⟩
    have rest : ∀ p t, (p, t) ∈ (σ.frame.filter fun x => decide (x.1 + 8 ≤ o) || decide (o + 8 ≤ x.1)) →
        B.has p ∧ Is ρ σ.n t (ld (st s.mem (B.at o) 8 w) (B.at p) 8) := by
      intro p t hp
      rw [List.mem_filter] at hp
      have ⟨h1, h2⟩ := h.frame p t hp.1
      have ep := at_nat B (o := p) (by have := h1.1; omega) (by have := h1.2; omega)
      have hs := hp.2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      refine ⟨h1, ?_⟩
      rw [ld_st_other (by omega) (by have := h1.2; omega) (by omega)]; exact h2
    exact { ht with
      frame := by
        intro p t hp
        cases v with
        | none => exact rest p t hp
        | some v =>
          rcases List.mem_cons.1 hp with e | hp
          · cases e; refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [ld_st]; exact hv _ rfl
          · exact rest p t hp
      out := by
        intro x hx
        rcases inside x with h1 | h1
        · exact (st_out (fun i hi e => h1 i hi e)).trans (h.out x hx)
        · omega
      above := by
        intro x h1 h2
        rcases inside x with h3 | h3
        · exact (st_out (fun i hi e => h3 i hi e)).trans (h.above x h1 h2)
        · omega }
  · exact absurd e (by simp)

/-! ### The step -/

theorem Is.name0 {n : Nat} (h0 : ρ 0 = B.sp) (hn : 0 < n) (o : Int) : Is ρ n (mkAdd (.sym 0 tu64) (.lit (BitVec.ofInt 64 o))) (B.at o) := by
  refine mkAdd_is (a := .sym 0 tu64) ⟨⟨hn, ?_, canon64 _ _⟩, h0⟩ (Is.lit _)
  simp [IntTy.good, tu64]

theorem mask8 {a b : W} (h : a &&& 255#64 = b &&& 255#64) : tu8.canon a = tu8.canon b := by
  have g : tu8.good := by simp [IntTy.good, tu8]
  rw [canon_unsigned g rfl, canon_unsigned g rfl]; exact h

theorem tu8_canon (a : W) : tu8.canon a = a &&& 255#64 := canon_unsigned (by simp [IntTy.good, tu8]) rfl a

theorem widen_canon {w : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4) (sx : Bool) (v : W) : widen w sx v = (IntTy.mk (8 * w - 1) sx).canon v := by
  have g : (IntTy.mk (8 * w - 1) sx).good := by rcases hw with h | h | h <;> subst h <;> simp [IntTy.good]
  cases sx with
  | true =>
    rw [canon_signed g rfl]
    have e : 63 - (8 * w - 1) = 64 - 8 * w := by omega
    simp only [widen, ite_true, e]
  | false =>
    rw [canon_unsigned g rfl]
    have e : 8 * w - 1 + 1 = 8 * w := by omega
    simp only [widen, IntTy.bits, e]; rfl

theorem widen8 (sx : Bool) (v : W) : widen 8 sx v = v := by
  cases sx
  · simp only [widen]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := getLsbD_mask v 64 j (by omega)
    simp only [show 8 * 8 = 64 from rfl, Bool.false_eq_true, ite_false, this]; simp [hj]
  · simp only [widen, ite_true, show 64 - 8 * 8 = 0 from rfl]; simp

theorem good_of_width {w : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4) (sx : Bool) : (IntTy.mk (8 * w - 1) sx).good := by
  rcases hw with h | h | h <;> subst h <;> simp [IntTy.good]

theorem widen_mask {w : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4) (sx : Bool) (v : W) :
    widen w sx (v &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1)) = widen w sx v := by
  have g := good_of_width hw false
  have e : (IntTy.mk (8 * w - 1) false).canon v = v &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
    rw [canon_unsigned g rfl]; simp only [IntTy.bits, show 8 * w - 1 + 1 = 8 * w by omega]
  rw [widen_canon hw, widen_canon hw, ← e]
  exact canon_of_canon (good_of_width hw sx) g (Nat.le_refl _) v

theorem mkWiden_is {F : List Fact} {n : Nat} (hF : FactsOk ρ n F) {w : Nat} {sx : Bool} {v t : Tm} (e : mkWiden F w sx v = some t) {a : W} {mm : Mem}
    (hv : Is ρ n v (ld mm a 8)) : Is ρ n t (widen w sx (ld mm a w)) := by
  unfold mkWiden at e
  split at e
  · rename_i h; subst h; cases e; rw [widen8]; exact hv
  · split at e
    · rename_i _ hw; cases e
      rw [ld_low mm a w (by omega), widen_mask hw, widen_canon hw]
      exact mkExt_is hF (good_of_width hw sx) hv
    · exact absurd e (by simp)

theorem mkWiden_val {F : List Fact} {n : Nat} (hF : FactsOk ρ n F) {w : Nat} {sx : Bool} {v t : Tm} (e : mkWiden F w sx v = some t) {a : W}
    (hv : Is ρ n v a) : Is ρ n t (widen w sx a) := by
  unfold mkWiden at e
  split at e
  · rename_i h; subst h; cases e; rw [widen8]; exact hv
  · split at e
    · rename_i _ hw; cases e
      rw [widen_canon hw]
      exact mkExt_is hF (good_of_width hw sx) hv
    · exact absurd e (by simp)

theorem two_is {f : Tm → Tm → Tm} {g : W → W → W} {n : Nat} {a b : Option Tm} {x y : W}
    (hf : ∀ {a b x y}, Is ρ n a x → Is ρ n b y → Is ρ n (f a b) (g x y)) (ha : ∀ t, a = some t → Is ρ n t x) (hb : ∀ t, b = some t → Is ρ n t y) :
    ∀ t, two f a b = some t → Is ρ n t (g x y) := by
  intro t e
  cases a <;> cases b <;> simp [two] at e
  subst e; exact hf (ha _ rfl) (hb _ rfl)

theorem alu_run (o : Alu) (a b : W) : o.bin.run a b = o.run a b := by cases o <;> rfl

theorem aluFlags_is {F : List Fact} {n : Nat} (hF : FactsOk ρ n F) (o : Alu) {x y : Tm} {a b : W} (hx : Is ρ n x a) (hy : Is ρ n y b) :
    ∀ k p q, aluFlags F o x y = (k, p, q) → ∃ c d, Is ρ n p c ∧ Is ρ n q d ∧ o.flags a b = k.flags c d := by
  intro k p q e
  cases o <;> simp only [aluFlags, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
  · exact ⟨a, b, hx, hy, rfl⟩
  · exact ⟨a, b, hx, hy, rfl⟩
  · exact ⟨_, 0, mkBin_is hF .and hx hy, Is.lit _, rfl⟩
  · exact ⟨_, 0, mkBin_is hF .or hx hy, Is.lit _, rfl⟩
  · exact ⟨_, 0, mkBin_is hF .xor hx hy, Is.lit _, rfl⟩
  · exact ⟨a, b, hx, hy, rfl⟩
  · exact ⟨_, 0, mkBin_is hF .and hx hy, Is.lit _, rfl⟩

theorem step_ok {code : Nat → Option (Ins × Nat)} (h : Rep B ρ σ s m) {ev : Ev} (e : σ.step code = some ev) : EvOk B ρ code s m ev := by
  have hF := h.facts
  have hr : ∀ r t, σ.reg r = some t → Is ρ σ.n t (s.r r) := h.regs
  unfold Sym.step at e
  split at e
  · exact absurd e (by simp)
  · rename_i i nx hc
    have hc' : code s.pc = some (i, nx) := by rw [h.pc]; exact hc
    have hp := h.pcs nx
    cases i with
    | slot _ _ => exact absurd e (by simp)
    | nop => simp only [Option.some.injEq] at e; subst e; exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp⟩
    | mov d a => simp only [Option.some.injEq] at e; subst e; exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (hr a)⟩
    | xchg d a =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, (hp.set rfl d _ _ (hr a)).set rfl a _ _ (hr d)⟩
    | imm d v =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun t e => by cases e; exact Is.lit _)⟩
    | lea d a => simp only [Option.some.injEq] at e; subst e; exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun t e => h.addr e)⟩
    | load w sx d a =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i p hp'
        have ha := h.addr hp'
        split at e
        · rename_i o ho
          have hat := off_at h.sp ho ha
          split at e
          · rename_i hn
            split at e
            · rename_i v hv
              have ⟨hh, hv'⟩ := h.slot hv
              have hf := has_no_fault hh
              split at e
              · rename_i t ht
                simp only [Option.some.injEq] at e; subst e
                refine .inr ⟨_, by simp only [step, hc', hat, hf]; rfl, ?_⟩
                refine (hp.touch o hn hf).set rfl d _ _ (fun u e => ?_)
                cases e; exact mkWiden_is hF ht hv'
              · exact absurd e (by simp)
            · simp only [Option.some.injEq] at e; subst e
              cases hf : B.k.faults (B.at o) with
              | true => left; simp only [step, hc', hat, hf, ite_true]
              | false =>
                right
                refine ⟨_, by simp only [step, hc', hat, hf]; rfl, ?_⟩
                exact (hp.touch o hn hf).set rfl d _ _ (fun u e => absurd e (by simp))
          · exact absurd e (by simp)
        · simp only [Option.some.injEq] at e; subst e
          exact ⟨rfl, _, _, ha, hp, rfl, by simp only [step, hc']⟩
    | store w a x =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i p hp'
        have ha := h.addr hp'
        split at e
        · rename_i o ho
          have hat := off_at h.sp ho ha
          split at e
          · rename_i hw; subst hw
            rw [Option.map_eq_some_iff] at e
            obtain ⟨τ, hτ, e⟩ := e; subst e
            cases hf : B.k.faults (B.at o) with
            | true => left; simp only [step, hc', hat, hf, ite_true]
            | false => right; exact ⟨_, by simp only [step, hc', hat, hf]; rfl, hp.poke hτ (s.r x) (hr x) hf⟩
          · exact absurd e (by simp)
        · split at e
          · rename_i v hv
            simp only [Option.some.injEq] at e; subst e
            exact ⟨_, _, _, ha, hr x v hv, hp, rfl, by simp only [step, hc']⟩
          · exact absurd e (by simp)
    | alu o d a =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, ?_⟩
      have hs := hp.set rfl d (two (mkBin σ.facts o.bin) (σ.reg d) (σ.reg a)) (o.run (s.r d) (s.r a))
        (by rw [← alu_run]; exact two_is (fun x y => mkBin_is hF o.bin x y) (hr d) (hr a))
      have hfl : ∀ k x y, (match σ.reg d, σ.reg a with | some x, some y => some (aluFlags σ.facts o x y) | _, _ => none) = some (k, x, y) →
          ∃ p q, Is ρ σ.n x p ∧ Is ρ σ.n y q ∧ some (o.flags (s.r d) (s.r a)) = some (k.flags p q) := by
        intro k x y e
        split at e
        · rename_i u v hu hv
          simp only [Option.some.injEq] at e
          have ⟨p, q, h1, h2, h3⟩ := aluFlags_is hF o (hr d _ hu) (hr a _ hv) _ _ _ e
          exact ⟨p, q, h1, h2, by rw [h3]⟩
        · exact absurd e (by simp)
      by_cases hk : o.keeps = true
      · simp only [hk, ite_true]; exact hp.flags _ _ hfl
      · simp only [hk]; exact hs.flags _ _ hfl
    | alui o d v =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, ?_⟩
      have hs := hp.set rfl d (two (mkBin σ.facts o.bin) (σ.reg d) (some (.lit v))) (o.run (s.r d) v)
        (by rw [← alu_run]; exact two_is (fun x y => mkBin_is hF o.bin x y) (hr d) (fun t e => by cases e; exact Is.lit _))
      have hfl : ∀ k x y, (match σ.reg d with | some x => some (aluFlags σ.facts o x (.lit v)) | _ => none) = some (k, x, y) →
          ∃ p q, Is ρ σ.n x p ∧ Is ρ σ.n y q ∧ some (o.flags (s.r d) v) = some (k.flags p q) := by
        intro k x y e
        split at e
        · rename_i u hu
          simp only [Option.some.injEq] at e
          have ⟨p, q, h1, h2, h3⟩ := aluFlags_is hF o (hr d _ hu) (Is.lit v) _ _ _ e
          exact ⟨p, q, h1, h2, by rw [h3]⟩
        · exact absurd e (by simp)
      by_cases hk : o.keeps = true
      · simp only [hk, ite_true]; exact hp.flags _ _ hfl
      · simp only [hk]; exact hs.flags _ _ hfl
    | zero d =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, (hp.set rfl d _ _ (fun t e => by cases e; exact Is.lit _)).noflags _⟩
    | imul d a =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, (hp.set rfl d _ _ (two_is (fun x y => mkBin_is hF .mul x y) (hr d) (hr a))).noflags _⟩
    | mulu a =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, ((hp.set rfl 0 _ _ (two_is (fun x y => mkBin_is hF .mul x y) (hr 0) (hr a))).set rfl 2 _ _
        (two_is (fun x y => mkBin_is hF .mulhu x y) (hr 0) (hr a))).noflags _⟩
    | muls a =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, ((hp.set rfl 0 _ _ (two_is (fun x y => mkBin_is hF .mul x y) (hr 0) (hr a))).set rfl 2 _ _
        (two_is (fun x y => mkBin_is hF .mulhs x y) (hr 0) (hr a))).noflags _⟩
    | divu a =>
      simp only at e
      split at e
      · rename_i x y z h0 ha h2
        split at e
        · rename_i hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
          simp only [Option.some.injEq] at e; subst e
          have hz : s.r 2 = 0 := by rw [← (hr 2 z h2).2, hq.1]; rfl
          have hy := nzT_sound hF (hr a y ha) hq.2
          refine .inr ⟨_, by simp only [step, hc', hz, hy]; simp only [ne_eq, not_true_eq_false, or_self, ite_false]; rfl, ?_⟩
          exact ((hp.set rfl 0 _ _ (fun t e => by cases e; exact mkBin_is hF .udiv (hr 0 x h0) (hr a y ha))).set rfl 2 _ _
            (fun t e => by cases e; exact mkBin_is hF .umod (hr 0 x h0) (hr a y ha))).noflags _
        · exact absurd e (by simp)
      · exact absurd e (by simp)
    | divs a =>
      simp only at e
      split at e
      · rename_i x y z h0 ha h2
        split at e
        · rename_i hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
          simp only [Option.some.injEq] at e; subst e
          have hz : s.r 2 = (s.r 0).sshiftRight 63 := by rw [← (hr 2 z h2).2, hq.1, ← (hr 0 x h0).2]; rfl
          have ⟨_, _, hy, hm⟩ := hF _ (List.contains_iff_mem.1 hq.2)
          rw [(hr a y ha).2] at hy hm; rw [(hr 0 x h0).2] at hm
          refine .inr ⟨_, by simp only [step, hc', hz, hy, hm]; simp only [ne_eq, not_true_eq_false, or_self, ite_false]; rfl, ?_⟩
          exact ((hp.set rfl 0 _ _ (fun t e => by cases e; exact mkBin_is hF .sdiv (hr 0 x h0) (hr a y ha))).set rfl 2 _ _
            (fun t e => by cases e; exact mkBin_is hF .smod (hr 0 x h0) (hr a y ha))).noflags _
        · exact absurd e (by simp)
      · exact absurd e (by simp)
    | land => exact absurd e (by simp)
    | count =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, ((hp.set rfl 1 none _ (fun t e => by simp at e)).set rfl 2 none _ (fun t e => by simp at e)).noflags _⟩
    | lose d =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d none _ (fun t e => by simp at e)⟩
    | cqo =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl 2 _ _ (fun t e => ?_)⟩
      rw [Option.map_eq_some_iff] at e; obtain ⟨x, h0, e⟩ := e; subst e
      exact (hr 0 x h0).bin .sar (Is.lit _)
    | shi o d n =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, (hp.set rfl d _ _ (fun t e => ?_)).noflags _⟩
      rw [Option.map_eq_some_iff] at e; obtain ⟨x, h0, e⟩ := e; subst e
      refine (mkBin_is hF o.bin (hr d x h0) (Is.lit _)).to ?_
      have e1 : (BitVec.ofNat 64 (n % 64)).toNat % 64 = n % 64 := by simp
      cases o <;> simp only [Sh.bin, Bin.run, Sh.run, e1]
    | shc o d =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, (hp.set rfl d _ _ ?_).noflags _⟩
      have := two_is (g := o.bin.run) (fun x y => mkBin_is hF o.bin x y) (hr d) (hr 1)
      cases o <;> exact this
    | set c d =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i k x y hfl
        simp only [Option.some.injEq] at e; subst e
        have ⟨a, b, ha, hb, hf⟩ := h.fl _ _ _ hfl
        obtain ⟨pc, r, fl, mem⟩ := s
        simp only at hf; subst hf
        refine .inr ⟨_, by simp only [step, hc'] <;> rfl, ?_⟩
        have g := hp.set rfl d none ((r d &&& ~~~255#64) ||| (if c.holds (k.flags a b) then 1 else 0)) (fun t e => by cases e)
        exact { g with
          byte := fun r t e => by
            cases e
            refine ⟨_, mkCc_is c k ha hb, ?_⟩
            simp only [put, ite_true]
            rw [← tu8_canon, canon_ins8, tu8_canon]; rfl }
    | carry d =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i k x y hfl
        simp only [Option.some.injEq] at e; subst e
        have ⟨a, b, ha, hb, hf⟩ := h.fl _ _ _ hfl
        obtain ⟨pc, r, fl, mem⟩ := s
        simp only at hf; subst hf
        refine .inr ⟨_, by simp only [step, hc'] <;> rfl, (hp.set rfl d _ _ (fun t e => ?_)).noflags _⟩
        rw [Option.map_eq_some_iff] at e; obtain ⟨u, h0, e⟩ := e; subst e
        exact mkBin_is hF .add (hr d u h0) (mkCc_is .b k ha hb)
    | zx8 d a =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun t e => ?_)⟩
      rw [Option.map_eq_some_iff] at e; obtain ⟨x, h0, e⟩ := e; subst e
      have plain : σ.reg a = some x → Is ρ σ.n (mkExt σ.facts tu8 x) (s.r a &&& 255#64) := fun h0 =>
        (mkExt_is hF (by simp [IntTy.good, tu8]) (hr a x h0)).to (tu8_canon _)
      split at h0
      · rename_i r t hb
        split at h0
        · rename_i hra; subst hra; cases h0
          have ⟨w, h1, h2⟩ := h.byte _ _ hb
          rw [h2]; exact (mkExt_is hF (by simp [IntTy.good, tu8]) h1).to (tu8_canon _)
        · exact plain h0
      · exact plain h0
    | zx32 d a =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun t e => ?_)⟩
      rw [Option.map_eq_some_iff] at e; obtain ⟨x, h0, e⟩ := e; subst e
      have g : (IntTy.mk 31 false).good := by simp [IntTy.good]
      exact (mkExt_is hF g (hr a x h0)).to (canon_unsigned g rfl _)
    | push x =>
      simp only at e
      split at e
      · rename_i o ho
        rw [Option.bind_eq_some_iff] at ho; obtain ⟨p, h4, ho⟩ := ho
        have hat := off_at h.sp ho (hr 4 p h4)
        have hat' : s.r 4 - 8 = B.at (o - 8) := by
          rw [hat, Int.sub_eq_add_neg, ← at_add, BitVec.sub_eq_add_neg]; rfl
        rw [Option.map_eq_some_iff] at e
        obtain ⟨τ, hτ, e⟩ := e; subst e
        cases hf : B.k.faults (B.at (o - 8)) with
        | true => left; simp only [step, hc', hat', hf, ite_true]
        | false =>
          right
          refine ⟨_, by simp only [step, hc', hat', hf]; rfl, ?_⟩
          have g := hp.poke hτ (s.r x) (hr x) hf
          have hb : τ.byte = none := by
            unfold Sym.poke at hτ; split at hτ
            · cases hτ; rfl
            · exact absurd hτ (by simp)
          exact g.set hb 4 _ _ (fun t e => by cases e; exact Is.name0 g.sp g.n0 _)
      · exact absurd e (by simp)
    | pop d =>
      simp only at e
      split at e
      · rename_i o ho
        rw [Option.bind_eq_some_iff] at ho; obtain ⟨p, h4, ho⟩ := ho
        have hat := off_at h.sp ho (hr 4 p h4)
        have hat' : s.r 4 + 8 = B.at (o + 8) := by rw [hat, ← at_add]; rfl
        split at e
        · rename_i hn
          simp only [Option.some.injEq] at e; subst e
          cases hf : B.k.faults (B.at o) with
          | true => left; simp only [step, hc', hat, hf, ite_true]
          | false =>
            right
            refine ⟨_, by simp only [step, hc', hat', hf]; rw [hat]; simp only [hf]; rfl, ?_⟩
            refine ((hp.touch o hn hf).set rfl 4 _ _ (fun t e => by cases e; exact Is.name0 h.sp h.n0 _)).set rfl d _ _ (fun t e => (h.slot e).2)
        · exact absurd e (by simp)
      · exact absurd e (by simp)
    | jcc c t =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i k x y hfl
        simp only [Option.some.injEq] at e; subst e
        have ⟨a, b, ha, hb, hf⟩ := h.fl _ _ _ hfl
        obtain ⟨pc, r, fl, mem⟩ := s
        simp only at hf; subst hf
        refine ⟨c.holds (k.flags a b), _, mkCc_is c k ha hb, by simp only [step, hc'] <;> rfl, ?_⟩
        cases c.holds (k.flags a b)
        · simp only [Bool.false_eq_true, ite_false]; exact hp
        · simp only [ite_true]; exact h.pcs t
    | jmp t => simp only [Option.some.injEq] at e; subst e; exact .inr ⟨_, by simp only [step, hc'] <;> rfl, h.pcs t⟩
    | call t =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, hc'⟩
    | callr x =>
      rw [Option.map_eq_some_iff] at e; obtain ⟨a, h1, h2⟩ := e; subst h2
      exact ⟨x, { h with byte := fun _ _ e => by simp at e }, hr x a h1, hc'⟩
    | ret =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, _, hc'⟩
    | sys =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, rfl, hc'⟩
    | movs =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, rfl, hc'⟩
    | piece k =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, rfl, hc'⟩
    | absload d a =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨rfl, _, _, Is.lit a, hp, rfl, by simp only [step, hc']⟩
    | test32 d =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.flags _ _ ?_⟩
      intro k x y e
      rw [Option.bind_eq_some_iff] at e
      obtain ⟨z, h1, h2⟩ := e
      split at h2
      · rename_i hz
        cases h2
        have iz := hr d _ h1
        refine ⟨s.r d, 0, iz, Is.lit _, ?_⟩
        have g8 : tu8.good := by simp [IntTy.good, tu8]
        have hc8 := canonT_sound hF g8 iz.1 hz
        rw [iz.2] at hc8
        have hlt : (s.r d).toNat < 256 := by simpa [IntTy.bits, tu8] using (canon_u_iff g8 rfl _).1 hc8
        have e1 : s.r d &&& 0xffffffff#64 = s.r d := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and]
          rw [show (0xffffffff#64 : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have e2 : (s.r d).getLsbD 31 = false := by
          rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (by omega)
        have e3 : (s.r d).msb = false := by
          rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega
        rw [e1, e2]; simp only [Fk.flags, Flags.logic, e3]
      · exact absurd h2 (by simp)
    | fsload d o =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, rfl, hc'⟩
    | args d =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, rfl, hc'⟩
    | bin o d a b =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (two_is (g := o.run) (fun x y => mkBin_is hF o x y) (hr a) (hr b))⟩
    | bini o d a v =>
      simp only [Option.some.injEq] at e; subst e
      exact .inr ⟨_, by simp only [step, hc'] <;> rfl,
        hp.set rfl d _ _ (two_is (g := o.run) (fun x y => mkBin_is hF o x y) (hr a) (fun t e => by cases e; exact Is.lit _))⟩
    | flag k a b =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.flags _ _ ?_⟩
      intro k' x y e
      split at e
      · rename_i u v hu hv; cases e; exact ⟨_, _, hr a _ hu, hr b _ hv, rfl⟩
      · exact absurd e (by simp)
    | flagi k a v =>
      simp only [Option.some.injEq] at e; subst e
      refine .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.flags _ _ ?_⟩
      intro k' x y e
      split at e
      · rename_i u hu; cases e; exact ⟨_, _, hr a _ hu, Is.lit v, rfl⟩
      · exact absurd e (by simp)
    | ext n sx d a =>
      simp only at e
      split at e
      · simp only [Option.some.injEq] at e; subst e
        exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun t e => by cases e)⟩
      · rename_i x hx
        rw [Option.map_eq_some_iff] at e
        obtain ⟨t, ht, e⟩ := e; subst e
        exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun u e => by cases e; exact mkWiden_val hF ht (hr a x hx))⟩
    | cset c d =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i k x y hfl
        rw [Option.map_eq_some_iff] at e
        obtain ⟨t, ht, e⟩ := e; subst e
        have ⟨a, b, ha, hb, hf⟩ := h.fl _ _ _ hfl
        obtain ⟨pc, r, fl, mem⟩ := s
        simp only at hf; subst hf
        exact .inr ⟨_, by simp only [step, hc'] <;> rfl, hp.set rfl d _ _ (fun u e => by cases e; exact mkCa_is ht ha hb)⟩
    | jca c t =>
      simp only at e
      split at e
      · exact absurd e (by simp)
      · rename_i k x y hfl
        rw [Option.map_eq_some_iff] at e
        obtain ⟨u, hu, e⟩ := e; subst e
        have ⟨a, b, ha, hb, hf⟩ := h.fl _ _ _ hfl
        obtain ⟨pc, r, fl, mem⟩ := s
        simp only at hf; subst hf
        refine ⟨c.holds (k.flags a b), _, mkCa_is hu ha hb, by simp only [step, hc'] <;> rfl, ?_⟩
        cases c.holds (k.flags a b)
        · simp only [Bool.false_eq_true, ite_false]; exact hp
        · simp only [ite_true]; exact h.pcs t
    | jz z a t =>
      rw [Option.map_eq_some_iff] at e
      obtain ⟨x, hx, e⟩ := e; subst e
      have q : (Cc.holds (Fk.flags .logic (s.r a) 0) (if z then .e else .ne)) = ((s.r a == 0) == z) := by
        cases z <;> simp [Cc.holds, Fk.flags, Flags.logic]
      refine ⟨(s.r a == 0) == z, _, by rw [← q]; exact mkCc_is _ .logic (hr a x hx) (Is.lit 0), by simp only [step, hc'] <;> rfl, ?_⟩
      cases (s.r a == 0) == z
      · simp only [Bool.false_eq_true, ite_false]; exact hp
      · simp only [ite_true]; exact h.pcs t
    | go t =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, hc'⟩
    | gor x =>
      rw [Option.map_eq_some_iff] at e; obtain ⟨a, h1, h2⟩ := e; subst h2
      exact ⟨x, { h with byte := fun _ _ e => by simp at e }, hr x a h1, hc'⟩
    | back =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, _, hc'⟩
    | svc =>
      simp only [Option.some.injEq] at e; subst e
      exact ⟨{ h with byte := fun _ _ e => by simp at e }, rfl, hc'⟩
    | brk => simp only [Option.some.injEq] at e; subst e; exact ⟨by simp only [step, hc'], { h with byte := fun _ _ e => by simp at e }⟩
    | trap => simp only [Option.some.injEq] at e; subst e; exact ⟨by simp only [step, hc'], { h with byte := fun _ _ e => by simp at e }⟩

end Ki.Code
