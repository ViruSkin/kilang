import Ki.Code.Same
import Ki.Code.Walk
/-! The loops of `axpby`: the instructions, then that they come to the memory of `Vec.axpby` (`axpby_x86`, `axpby_arm`, `axpby_rv`). Written by experiment/dotproof/ax.py. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

/-- What the registers hold that no instruction of the run writes. -/
macro "rests" : tactic => `(tactic| (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
                                     simp only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, put, hq, ite_false]))

theorem st8_two (m : W → BitVec 8) (a x : W) : st8 m a x = st4 (st4 m a (x.extractLsb' 0 32)) (a + 4) (x.extractLsb' 32 32) := by
  funext q
  unfold st8 st4
  by_cases h1 : (q - (a + 4)).toNat < 4
  · have e : (q - a).toNat = (q - (a + 4)).toNat + 4 := by bv_omega
    rw [ite_eq_left (show (q - a).toNat < 8 by omega), ite_eq_left h1, e]
    generalize (q - (a + 4)).toNat = k at h1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [show 32 + (8 * k + i) = 8 * (k + 4) + i by omega]; simp [show 8 * k + i < 32 by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : (q - a).toNat < 4
    · rw [ite_eq_left (show (q - a).toNat < 8 by omega), ite_eq_left h2]
      generalize (q - a).toNat = k at h2
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      simp [show 8 * k + i < 32 by omega]
    · rw [ite_eq_right (show ¬ (q - a).toNat < 8 by bv_omega), ite_eq_right h2]

/-- What one element becomes. -/
def ax1 (E : Env) (m : W → BitVec 8) (y x : W) (a b : BitVec 32) : BitVec 32 := E.add32 (E.mul32 (ld m y 4) a) (E.mul32 (ld m x 4) b)
/-- Four at a time, all read before the first is written: the same as one after another, if the two arrays lie apart. -/
theorem axpby_four (E : Env) (m : W → BitVec 8) (y x : W) (a b : BitVec 32) (h1 : 16 ≤ (x - y).toNat) (h2 : 16 ≤ (y - x).toNat) (V : BitVec 256)
    (hV : ∀ i < 4, lane 32 V i = ax1 E m (y + BitVec.ofNat 64 (4 * i)) (x + BitVec.ofNat 64 (4 * i)) a b) :
    st8 (st8 m y (lane 64 V 0)) (y + 8) (lane 64 V 1) = axpby E m y x a b 4 := by
  have e0 := hV 0 (by omega); have e1 := hV 1 (by omega); have e2 := hV 2 (by omega); have e3 := hV 3 (by omega)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.mul_one, Nat.reduceMul] at e0 e1 e2 e3
  have l := fun j k hk => half_lane V j k hk
  have l0 := l 0 0 (by omega); have l1 := l 0 1 (by omega); have l2 := l 1 0 (by omega); have l3 := l 1 1 (by omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd] at l0 l1 l2 l3
  rw [st8_two, st8_two, l0, l1, l2, l3, e0, e1, e2, e3]
  simp only [axpby, ax1, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := bv_omega) only [ld_st4_other]
theorem axpby_add (E : Env) (a b : BitVec 32) (n : Nat) (m : W → BitVec 8) (y x : W) : axpby E m y x a b (n + 4) = axpby E (axpby E m y x a b 4) (y + 16) (x + 16) a b n := by
  simp only [axpby, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]

def axx (E : Env) : Code := [
  (0x0, "660f6ed0", fun s => s.sse 4 2 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm2,eax
  (0x4, "660f6edb", fun s => s.sse 4 3 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm3,ebx
  (0x8, "660f70d200", fun s => s.sse 5 2 (mk 32 4 fun i => lane 32 (s.v 2) (pick [0, 0, 0, 0] i))),  -- pshufd xmm2,xmm2,0x0
  (0xd, "660f70db00", fun s => s.sse 5 3 (mk 32 4 fun i => lane 32 (s.v 3) (pick [0, 0, 0, 0] i))),  -- pshufd xmm3,xmm3,0x0
  (0x12, "4983f804", fun s => s.cmp 4 (s.r 8) 0x4),  -- cmp r8,0x4
  (0x16, "7220", fun s => s.jump 2 56 fun a b => a.ult b),  -- jb 0x38
  (0x18, "0f1006", fun s => s.sse 3 0 (mk 32 4 fun i => ld s.mem (s.r 6 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm0,XMMWORD PTR [rsi]
  (0x1b, "0f59c2", fun s => s.sse 3 0 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 0) i) (lane 32 (s.v 2) i))),  -- mulps xmm0,xmm2
  (0x1e, "0f100f", fun s => s.sse 3 1 (mk 32 4 fun i => ld s.mem (s.r 7 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm1,XMMWORD PTR [rdi]
  (0x21, "0f59cb", fun s => s.sse 3 1 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 1) i) (lane 32 (s.v 3) i))),  -- mulps xmm1,xmm3
  (0x24, "0f58c1", fun s => s.sse 3 0 (mk 32 4 fun i => E.add32 (lane 32 (s.v 0) i) (lane 32 (s.v 1) i))),  -- addps xmm0,xmm1
  (0x27, "0f1106", fun s => (s.store8 0 (s.r 6) (lane 64 (s.v 0) 0)).store8 3 (s.r 6 + 8) (lane 64 (s.v 0) 1)),  -- movups XMMWORD PTR [rsi],xmm0
  (0x2a, "4883c610", fun s => s.set 4 6 (s.r 6 + 0x10)),  -- add rsi,0x10
  (0x2e, "4883c710", fun s => s.set 4 7 (s.r 7 + 0x10)),  -- add rdi,0x10
  (0x32, "4983e804", fun s => s.set 4 8 (s.r 8 - 0x4)),  -- sub r8,0x4
  (0x36, "ebda", fun s => { s with pc := 18 }),  -- jmp 0x12
  (0x38, "4d85c0", fun s => s.cmp 3 (s.r 8) 0),  -- test r8,r8
  (0x3b, "742c", fun s => s.jump 2 105 fun a b => a == b),  -- je 0x69
  (0x3d, "8b06", fun s => s.keep 2 0 (wide (ld s.mem (s.r 6) 4))),  -- mov eax,DWORD PTR [rsi]
  (0x3f, "660f6ec0", fun s => s.sse 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm0,eax
  (0x43, "8b07", fun s => s.keep 2 0 (wide (ld s.mem (s.r 7) 4))),  -- mov eax,DWORD PTR [rdi]
  (0x45, "660f6ec8", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm1,eax
  (0x49, "f30f59c2", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 2) 0) else lane 32 (s.v 0) i)),  -- mulss xmm0,xmm2
  (0x4d, "f30f59cb", fun s => s.sse 4 1 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 1) i)),  -- mulss xmm1,xmm3
  (0x51, "f30f58c1", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0) else lane 32 (s.v 0) i)),  -- addss xmm0,xmm1
  (0x55, "660f7ec0", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- movd eax,xmm0
  (0x59, "8906", fun s => s.store4 2 (s.r 6) (low (s.r 0))),  -- mov DWORD PTR [rsi],eax
  (0x5b, "4883c604", fun s => s.set 4 6 (s.r 6 + 0x4)),  -- add rsi,0x4
  (0x5f, "4883c704", fun s => s.set 4 7 (s.r 7 + 0x4)),  -- add rdi,0x4
  (0x63, "4983e801", fun s => s.set 4 8 (s.r 8 - 0x1)),  -- sub r8,0x1
  (0x67, "ebcf", fun s => { s with pc := 56 })]  -- jmp 0x38

theorem axx_bytes (E : Env) : (axx E).fits 0 105 = true ∧ ((Ki.Code.ops.find? (·.name = "axpby")).map (·.code)) = some (axx E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "axpby")).map (·.code)) = some (axx Env.any).bytes)

/-- One element. -/
theorem axx_one (E : Env) (s : State) (hp : s.pc = 0x3d) (a b : BitVec 32) (ha : lane 32 (s.v 2) 0 = a) (hb : lane 32 (s.v 3) 0 = b) : Reach (axx E) s 0x38 fun u =>
    u.r 6 = s.r 6 + 4 ∧ u.r 7 = s.r 7 + 4 ∧ u.r 8 = s.r 8 - 1 ∧ u.v 2 = s.v 2 ∧ u.v 3 = s.v 3 ∧ u.mem = st4 s.mem (s.r 6) (ax1 E s.mem (s.r 6) (s.r 7) a b) ∧ Keeps [0, 6, 7, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  subst ha; subst hb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 13 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine congrArg (st4 m (r 6)) ?_
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem axx_rest (E : Env) (a b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x38 → (s.r 8).toNat = n → lane 32 (s.v 2) 0 = a → lane 32 (s.v 3) 0 = b →
    Reach (axx E) s 105 fun u => u.mem = axpby E s.mem (s.r 6) (s.r 7) a b n ∧ Keeps [0, 6, 7, 8] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h ha hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 8 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h ha hb
    have one : Reach (axx E) s 0x3d fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 8 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (axx_one E t pt a b (by rw [t2]; exact ha) (by rw [t2]; exact hb)).trans fun u pu ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u3, t1]; bv_omega) (by rw [u4, t2]; exact ha) (by rw [u5, t2]; exact hb)
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (u7 q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, u6, t1, t3]; rfl
/-- Four elements. -/
theorem axx_fours (E : Env) (s : State) (hp : s.pc = 0x18) (a b : BitVec 32) (ha : ∀ i < 4, lane 32 (s.v 2) i = a) (hb : ∀ i < 4, lane 32 (s.v 3) i = b)
    (h1 : 16 ≤ (s.r 7 - s.r 6).toNat) (h2 : 16 ≤ (s.r 6 - s.r 7).toNat) : Reach (axx E) s 0x12 fun u =>
    u.r 6 = s.r 6 + 16 ∧ u.r 7 = s.r 7 + 16 ∧ u.r 8 = s.r 8 - 4 ∧ u.v 2 = s.v 2 ∧ u.v 3 = s.v 3 ∧ u.mem = axpby E s.mem (s.r 6) (s.r 7) a b 4 ∧ Keeps [0, 6, 7, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine axpby_four E m (r 6) (r 7) a b h1 h2 _ fun i hi => ?_
  have ha := ha i hi; have hb := hb i hi
  simp only at ha hb
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  simp only [ha, hb]
  try rfl
theorem axx_all (E : Env) (a b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x12 → (s.r 8).toNat = n → (∀ i < 4, lane 32 (s.v 2) i = a) → (∀ i < 4, lane 32 (s.v 3) i = b) →
    4 * n ≤ (s.r 7 - s.r 6).toNat → 4 * n ≤ (s.r 6 - s.r 7).toNat → Reach (axx E) s 105 fun u => u.mem = axpby E s.mem (s.r 6) (s.r 7) a b n ∧ Keeps [0, 6, 7, 8] s u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hp h ha hb h1 h2
    have one : Reach (axx E) s (if n < 4 then 0x38 else 0x18) fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      simp only at h
      cases c : (r 8).ult 4
      · have : ¬ n < 4 := by have c' : ¬ (r 8).toNat < 4 := by simpa [BitVec.ult] using c
                             omega
        rw [ite_eq_right this]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · iterate 2 refine Go.next rfl (by walks [c]; rfl) ?_
          exact .refl _
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have : n < 4 := by have c' : (r 8).toNat < 4 := by simpa [BitVec.ult] using c
                           omega
        rw [ite_eq_left this]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · iterate 2 refine Go.next rfl (by walks [c]; rfl) ?_
          exact .refl _
        exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    by_cases c : n < 4
    · rw [ite_eq_left c] at pt
      obtain ⟨w, g, w1, w2, w3⟩ := axx_rest E a b n t pt (by rw [t1]; exact h) (by rw [t2]; exact ha 0 (by omega)) (by rw [t2]; exact hb 0 (by omega))
      exact ⟨w, g, w1, by rw [w2, t1, t3], fun q hq => (w3 q hq).trans (by rw [t1])⟩
    · rw [ite_eq_right c] at pt
      refine (axx_fours E t pt a b (by rw [t2]; exact ha) (by rw [t2]; exact hb) (by rw [t1]; omega) (by rw [t1]; omega)).trans fun u pu ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_
      rw [t1] at u1 u2 u3
      have sub : ∀ p q : W, p + 16 - (q + 16) = p - q := fun p q => by bv_omega
      obtain ⟨w, g, w1, w2, w3⟩ := ih (n - 4) (by omega) u pu (by rw [u3]; bv_omega) (by rw [u4, t2]; exact ha) (by rw [u5, t2]; exact hb) (by rw [u1, u2, sub]; omega) (by rw [u1, u2, sub]; omega)
      refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (u7 q hq)).trans (by rw [t1])⟩
      rw [w2, u1, u2, u6, t1, t3, ← axpby_add]; congr 1; omega
/-- `axpby` on x86-64: four at a time, so the two arrays must lie apart. -/
theorem axpby_x86 (E : Env) (s : State) (hp : s.pc = 0) (h1 : 4 * (s.r 8).toNat ≤ (s.r 7 - s.r 6).toNat) (h2 : 4 * (s.r 8).toNat ≤ (s.r 6 - s.r 7).toNat) :
    Reach (axx E) s 105 fun u => u.mem = axpby E s.mem (s.r 6) (s.r 7) (low (s.r 0)) (low (s.r 3)) (s.r 8).toNat ∧ Keeps [0, 6, 7, 8] s u := by
  have one : Reach (axx E) s 0x12 fun u => u.r = s.r ∧ u.mem = s.mem ∧ (∀ i < 4, lane 32 (u.v 2) i = low (s.r 0)) ∧ (∀ i < 4, lane 32 (u.v 3) i = low (s.r 3)) := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 4 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, fun i hi => by
      have p : pick [0, 0, 0, 0] i = 0 := by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
      simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, p, low_wide', ite_true, ↓reduceIte], fun i hi => by
      have p : pick [0, 0, 0, 0] i = 0 := by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
      simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, p, low_wide', ite_true, ↓reduceIte]⟩
  refine one.trans fun t pt ⟨t1, t2, t3, t4⟩ => ?_
  obtain ⟨w, g, w1, w2, w3⟩ := axx_all E _ _ _ t pt rfl t3 t4 (by rw [t1]; exact h1) (by rw [t1]; exact h2)
  exact ⟨w, g, w1, by rw [w2, t1, t2], fun q hq => (w3 q hq).trans (by rw [t1])⟩

def axa (E : Env) : Code := [
  (0x0, "020c044e", fun s => s.vec 4 2 (mk 32 4 fun _ => low (s.r 0))),  -- dup v2.4s, w0
  (0x4, "230c044e", fun s => s.vec 4 3 (mk 32 4 fun _ => low (s.r 1))),  -- dup v3.4s, w1
  (0x8, "9f1000f1", fun s => s.cmp 4 (s.r 4) (4)),  -- cmp x4, #4
  (0xc, "63010054", fun s => s.jump 4 56 fun a b => a.ult b),  -- b.lo #44
  (0x10, "4000c03d", fun s => s.vec 4 0 (mk 32 4 fun i => ld s.mem (s.r 2 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q0, [x2]
  (0x14, "6100c03d", fun s => s.vec 4 1 (mk 32 4 fun i => ld s.mem (s.r 3 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q1, [x3]
  (0x18, "00dc226e", fun s => s.vec 4 0 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 0) i) (lane 32 (s.v 2) i))),  -- fmul v0.4s, v0.4s, v2.4s
  (0x1c, "21dc236e", fun s => s.vec 4 1 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 1) i) (lane 32 (s.v 3) i))),  -- fmul v1.4s, v1.4s, v3.4s
  (0x20, "00d4214e", fun s => s.vec 4 0 (mk 32 4 fun i => E.add32 (lane 32 (s.v 0) i) (lane 32 (s.v 1) i))),  -- fadd v0.4s, v0.4s, v1.4s
  (0x24, "4000803d", fun s => (s.store8 0 (s.r 2) (lane 64 (s.v 0) 0)).store8 4 (s.r 2 + 8) (lane 64 (s.v 0) 1)),  -- str q0, [x2]
  (0x28, "42400091", fun s => s.keep 4 2 (s.r 2 + 16)),  -- add x2, x2, #16
  (0x2c, "63400091", fun s => s.keep 4 3 (s.r 3 + 16)),  -- add x3, x3, #16
  (0x30, "841000d1", fun s => s.keep 4 4 (s.r 4 - 4)),  -- sub x4, x4, #4
  (0x34, "f5ffff17", fun s => { s with pc := 8 }),  -- b #-44
  (0x38, "c40100b4", fun s => (s.cmp 0 (s.r 4) 0).jump 4 112 fun a b => a == b),  -- cbz x4, #56
  (0x3c, "470040b9", fun s => s.keep 4 7 (wide (ld s.mem (s.r 2) 4))),  -- ldr w7, [x2]
  (0x40, "e000271e", fun s => s.vec 4 0 (mk 32 1 fun _ => low (s.r 7))),  -- fmov s0, w7
  (0x44, "670040b9", fun s => s.keep 4 7 (wide (ld s.mem (s.r 3) 4))),  -- ldr w7, [x3]
  (0x48, "e100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 7))),  -- fmov s1, w7
  (0x4c, "0008221e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 2) 0))),  -- fmul s0, s0, s2
  (0x50, "2108231e", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 3) 0))),  -- fmul s1, s1, s3
  (0x54, "0028211e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0))),  -- fadd s0, s0, s1
  (0x58, "0700261e", fun s => s.keep 4 7 (wide (lane 32 (s.v 0) 0))),  -- fmov w7, s0
  (0x5c, "470000b9", fun s => s.store4 4 (s.r 2) (low (s.r 7))),  -- str w7, [x2]
  (0x60, "42100091", fun s => s.keep 4 2 (s.r 2 + 4)),  -- add x2, x2, #4
  (0x64, "63100091", fun s => s.keep 4 3 (s.r 3 + 4)),  -- add x3, x3, #4
  (0x68, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x6c, "f3ffff17", fun s => { s with pc := 56 })]  -- b #-52

theorem axa_bytes (E : Env) : (axa E).fits 0 112 = true ∧ ((Ki.Code.ops.find? (·.name = "arm axpby")).map (·.code)) = some (axa E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm axpby")).map (·.code)) = some (axa Env.any).bytes)

/-- One element. -/
theorem axa_one (E : Env) (s : State) (hp : s.pc = 0x3c) (a b : BitVec 32) (ha : lane 32 (s.v 2) 0 = a) (hb : lane 32 (s.v 3) 0 = b) : Reach (axa E) s 0x38 fun u =>
    u.r 2 = s.r 2 + 4 ∧ u.r 3 = s.r 3 + 4 ∧ u.r 4 = s.r 4 - 1 ∧ u.v 2 = s.v 2 ∧ u.v 3 = s.v 3 ∧ u.mem = st4 s.mem (s.r 2) (ax1 E s.mem (s.r 2) (s.r 3) a b) ∧ Keeps [2, 3, 4, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  subst ha; subst hb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 13 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine congrArg (st4 m (r 2)) ?_
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem axa_rest (E : Env) (a b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x38 → (s.r 4).toNat = n → lane 32 (s.v 2) 0 = a → lane 32 (s.v 3) 0 = b →
    Reach (axa E) s 112 fun u => u.mem = axpby E s.mem (s.r 2) (s.r 3) a b n ∧ Keeps [2, 3, 4, 7] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h ha hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 4 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h ha hb
    have one : Reach (axa E) s 0x3c fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 4 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (axa_one E t pt a b (by rw [t2]; exact ha) (by rw [t2]; exact hb)).trans fun u pu ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u3, t1]; bv_omega) (by rw [u4, t2]; exact ha) (by rw [u5, t2]; exact hb)
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (u7 q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, u6, t1, t3]; rfl
/-- Four elements. -/
theorem axa_fours (E : Env) (s : State) (hp : s.pc = 0x10) (a b : BitVec 32) (ha : ∀ i < 4, lane 32 (s.v 2) i = a) (hb : ∀ i < 4, lane 32 (s.v 3) i = b)
    (h1 : 16 ≤ (s.r 3 - s.r 2).toNat) (h2 : 16 ≤ (s.r 2 - s.r 3).toNat) : Reach (axa E) s 0x8 fun u =>
    u.r 2 = s.r 2 + 16 ∧ u.r 3 = s.r 3 + 16 ∧ u.r 4 = s.r 4 - 4 ∧ u.v 2 = s.v 2 ∧ u.v 3 = s.v 3 ∧ u.mem = axpby E s.mem (s.r 2) (s.r 3) a b 4 ∧ Keeps [2, 3, 4, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine axpby_four E m (r 2) (r 3) a b h1 h2 _ fun i hi => ?_
  have ha := ha i hi; have hb := hb i hi
  simp only at ha hb
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  simp only [ha, hb]
  try rfl
theorem axa_all (E : Env) (a b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x8 → (s.r 4).toNat = n → (∀ i < 4, lane 32 (s.v 2) i = a) → (∀ i < 4, lane 32 (s.v 3) i = b) →
    4 * n ≤ (s.r 3 - s.r 2).toNat → 4 * n ≤ (s.r 2 - s.r 3).toNat → Reach (axa E) s 112 fun u => u.mem = axpby E s.mem (s.r 2) (s.r 3) a b n ∧ Keeps [2, 3, 4, 7] s u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hp h ha hb h1 h2
    have one : Reach (axa E) s (if n < 4 then 0x38 else 0x10) fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      simp only at h
      cases c : (r 4).ult 4
      · have : ¬ n < 4 := by have c' : ¬ (r 4).toNat < 4 := by simpa [BitVec.ult] using c
                             omega
        rw [ite_eq_right this]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · iterate 2 refine Go.next rfl (by walks [c]; rfl) ?_
          exact .refl _
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have : n < 4 := by have c' : (r 4).toNat < 4 := by simpa [BitVec.ult] using c
                           omega
        rw [ite_eq_left this]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · iterate 2 refine Go.next rfl (by walks [c]; rfl) ?_
          exact .refl _
        exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    by_cases c : n < 4
    · rw [ite_eq_left c] at pt
      obtain ⟨w, g, w1, w2, w3⟩ := axa_rest E a b n t pt (by rw [t1]; exact h) (by rw [t2]; exact ha 0 (by omega)) (by rw [t2]; exact hb 0 (by omega))
      exact ⟨w, g, w1, by rw [w2, t1, t3], fun q hq => (w3 q hq).trans (by rw [t1])⟩
    · rw [ite_eq_right c] at pt
      refine (axa_fours E t pt a b (by rw [t2]; exact ha) (by rw [t2]; exact hb) (by rw [t1]; omega) (by rw [t1]; omega)).trans fun u pu ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_
      rw [t1] at u1 u2 u3
      have sub : ∀ p q : W, p + 16 - (q + 16) = p - q := fun p q => by bv_omega
      obtain ⟨w, g, w1, w2, w3⟩ := ih (n - 4) (by omega) u pu (by rw [u3]; bv_omega) (by rw [u4, t2]; exact ha) (by rw [u5, t2]; exact hb) (by rw [u1, u2, sub]; omega) (by rw [u1, u2, sub]; omega)
      refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (u7 q hq)).trans (by rw [t1])⟩
      rw [w2, u1, u2, u6, t1, t3, ← axpby_add]; congr 1; omega
/-- `axpby` on AArch64: four at a time, so the two arrays must lie apart. -/
theorem axpby_arm (E : Env) (s : State) (hp : s.pc = 0) (h1 : 4 * (s.r 4).toNat ≤ (s.r 3 - s.r 2).toNat) (h2 : 4 * (s.r 4).toNat ≤ (s.r 2 - s.r 3).toNat) :
    Reach (axa E) s 112 fun u => u.mem = axpby E s.mem (s.r 2) (s.r 3) (low (s.r 0)) (low (s.r 1)) (s.r 4).toNat ∧ Keeps [2, 3, 4, 7] s u := by
  have one : Reach (axa E) s 0x8 fun u => u.r = s.r ∧ u.mem = s.mem ∧ (∀ i < 4, lane 32 (u.v 2) i = low (s.r 0)) ∧ (∀ i < 4, lane 32 (u.v 3) i = low (s.r 1)) := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, fun i hi => by simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte], fun i hi => by simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]⟩
  refine one.trans fun t pt ⟨t1, t2, t3, t4⟩ => ?_
  obtain ⟨w, g, w1, w2, w3⟩ := axa_all E _ _ _ t pt rfl t3 t4 (by rw [t1]; exact h1) (by rw [t1]; exact h2)
  exact ⟨w, g, w1, by rw [w2, t1, t2], fun q hq => (w3 q hq).trans (by rw [t1])⟩

def axr (E : Env) : Code := [
  (0x0, "530105f0", fun s => s.vec 4 2 (mk 32 1 fun _ => low (s.r 10))),  -- fmv.w.x ft2, a0
  (0x4, "d38105f0", fun s => s.vec 4 3 (mk 32 1 fun _ => low (s.r 11))),  -- fmv.w.x ft3, a1
  (0x8, "63060702", fun s => (s.cmp 0 (s.r 14) 0).jump 4 52 fun a b => a == b),  -- beqz a4, 44
  (0xc, "07200600", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 12) 4)),  -- flw ft0, 0(a2)
  (0x10, "87a00600", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 13) 4)),  -- flw ft1, 0(a3)
  (0x14, "53702010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 2) 0))),  -- fmul.s ft0, ft0, ft2
  (0x18, "d3f03010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 3) 0))),  -- fmul.s ft1, ft1, ft3
  (0x1c, "53701000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0))),  -- fadd.s ft0, ft0, ft1
  (0x20, "27200600", fun s => s.store4 4 (s.r 12) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(a2)
  (0x24, "13064600", fun s => s.keep 4 12 (s.r 12 + 4)),  -- addi a2, a2, 4
  (0x28, "93864600", fun s => s.keep 4 13 (s.r 13 + 4)),  -- addi a3, a3, 4
  (0x2c, "1307f7ff", fun s => s.keep 4 14 (s.r 14 + 0xffffffffffffffff)),  -- addi a4, a4, -1
  (0x30, "6ff09ffd", fun s => { s with pc := 8 })]  -- j -40

theorem axr_bytes (E : Env) : (axr E).fits 0 52 = true ∧ ((Ki.Code.ops.find? (·.name = "rv axpby")).map (·.code)) = some (axr E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv axpby")).map (·.code)) = some (axr Env.any).bytes)

/-- One element. -/
theorem axr_one (E : Env) (s : State) (hp : s.pc = 0xc) (a b : BitVec 32) (ha : lane 32 (s.v 2) 0 = a) (hb : lane 32 (s.v 3) 0 = b) : Reach (axr E) s 0x8 fun u =>
    u.r 12 = s.r 12 + 4 ∧ u.r 13 = s.r 13 + 4 ∧ u.r 14 = s.r 14 - 1 ∧ u.v 2 = s.v 2 ∧ u.v 3 = s.v 3 ∧ u.mem = st4 s.mem (s.r 12) (ax1 E s.mem (s.r 12) (s.r 13) a b) ∧ Keeps [12, 13, 14] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  subst ha; subst hb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, by show r 14 + 0xffffffffffffffff = r 14 - 1; bv_omega, rfl, rfl, ?_, by rests⟩
  refine congrArg (st4 m (r 12)) ?_
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem axr_rest (E : Env) (a b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x8 → (s.r 14).toNat = n → lane 32 (s.v 2) 0 = a → lane 32 (s.v 3) 0 = b →
    Reach (axr E) s 52 fun u => u.mem = axpby E s.mem (s.r 12) (s.r 13) a b n ∧ Keeps [12, 13, 14] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h ha hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 14 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h ha hb
    have one : Reach (axr E) s 0xc fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 14 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (axr_one E t pt a b (by rw [t2]; exact ha) (by rw [t2]; exact hb)).trans fun u pu ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u3, t1]; bv_omega) (by rw [u4, t2]; exact ha) (by rw [u5, t2]; exact hb)
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (u7 q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, u6, t1, t3]; rfl
/-- `axpby` on RISC-V. -/
theorem axpby_rv (E : Env) (s : State) (hp : s.pc = 0) :
    Reach (axr E) s 52 fun u => u.mem = axpby E s.mem (s.r 12) (s.r 13) (low (s.r 10)) (low (s.r 11)) (s.r 14).toNat ∧ Keeps [12, 13, 14] s u := by
  have one : Reach (axr E) s 0x8 fun u => u.r = s.r ∧ u.mem = s.mem ∧ (lane 32 (u.v 2) 0 = low (s.r 10)) ∧ (lane 32 (u.v 3) 0 = low (s.r 11)) := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, by simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte], by simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]⟩
  refine one.trans fun t pt ⟨t1, t2, t3, t4⟩ => ?_
  obtain ⟨w, g, w1, w2, w3⟩ := axr_rest E _ _ _ t pt rfl t3 t4
  exact ⟨w, g, w1, by rw [w2, t1, t2], fun q hq => (w3 q hq).trans (by rw [t1])⟩

end Ki.Vec
