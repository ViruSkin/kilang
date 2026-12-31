import Ki.Code.Axpby
/-! The loops of `vaxpby` and `copy`: the instructions, then that they come to the memory of `Vec.each`. Written by experiment/dotproof/each.py. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

/-- Four at a time, all read before the first is written: the same as one after another, if the array that changes lies apart from the others. -/
theorem each_four (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (m : W → BitVec 8) (y x p : W) (h1 : 16 ≤ (x - y).toNat) (h2 : 16 ≤ (y - x).toNat) (h3 : 16 ≤ (p - y).toNat) (h4 : 16 ≤ (y - p).toNat) (V : BitVec 256)
    (hV : ∀ i < 4, lane 32 V i = f (ld m (y + BitVec.ofNat 64 (4 * i)) 4) (ld m (x + BitVec.ofNat 64 (4 * i)) 4) (ld m (p + BitVec.ofNat 64 (4 * i)) 4)) :
    st8 (st8 m y (lane 64 V 0)) (y + 8) (lane 64 V 1) = each f m y x p 4 := by
  have e0 := hV 0 (by omega); have e1 := hV 1 (by omega); have e2 := hV 2 (by omega); have e3 := hV 3 (by omega)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.mul_one, Nat.reduceMul] at e0 e1 e2 e3
  have l := fun j k hk => half_lane V j k hk
  have l0 := l 0 0 (by omega); have l1 := l 0 1 (by omega); have l2 := l 1 0 (by omega); have l3 := l 1 1 (by omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.mul_zero, Nat.mul_one, Nat.reduceAdd] at l0 l1 l2 l3
  rw [st8_two, st8_two, l0, l1, l2, l3, e0, e1, e2, e3]
  simp only [each, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := bv_omega) only [ld_st4_other]
theorem each_add (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (n : Nat) (m : W → BitVec 8) (y x p : W) : each f m y x p (n + 4) = each f (each f m y x p 4) (y + 16) (x + 16) (p + 16) n := by
  simp only [each, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]

def vax (E : Env) : Code := [
  (0x0, "660f6edb", fun s => s.sse 4 3 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm3,ebx
  (0x4, "660f70db00", fun s => s.sse 5 3 (mk 32 4 fun i => lane 32 (s.v 3) (pick [0, 0, 0, 0] i))),  -- pshufd xmm3,xmm3,0x0
  (0x9, "4983f804", fun s => s.cmp 4 (s.r 8) 0x4),  -- cmp r8,0x4
  (0xd, "7227", fun s => s.jump 2 54 fun a b => a.ult b),  -- jb 0x36
  (0xf, "0f1006", fun s => s.sse 3 0 (mk 32 4 fun i => ld s.mem (s.r 6 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm0,XMMWORD PTR [rsi]
  (0x12, "0f1010", fun s => s.sse 3 2 (mk 32 4 fun i => ld s.mem (s.r 0 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm2,XMMWORD PTR [rax]
  (0x15, "0f59c2", fun s => s.sse 3 0 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 0) i) (lane 32 (s.v 2) i))),  -- mulps xmm0,xmm2
  (0x18, "0f100f", fun s => s.sse 3 1 (mk 32 4 fun i => ld s.mem (s.r 7 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm1,XMMWORD PTR [rdi]
  (0x1b, "0f59cb", fun s => s.sse 3 1 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 1) i) (lane 32 (s.v 3) i))),  -- mulps xmm1,xmm3
  (0x1e, "0f58c1", fun s => s.sse 3 0 (mk 32 4 fun i => E.add32 (lane 32 (s.v 0) i) (lane 32 (s.v 1) i))),  -- addps xmm0,xmm1
  (0x21, "0f1106", fun s => (s.store8 0 (s.r 6) (lane 64 (s.v 0) 0)).store8 3 (s.r 6 + 8) (lane 64 (s.v 0) 1)),  -- movups XMMWORD PTR [rsi],xmm0
  (0x24, "4883c610", fun s => s.set 4 6 (s.r 6 + 0x10)),  -- add rsi,0x10
  (0x28, "4883c710", fun s => s.set 4 7 (s.r 7 + 0x10)),  -- add rdi,0x10
  (0x2c, "4883c010", fun s => s.set 4 0 (s.r 0 + 0x10)),  -- add rax,0x10
  (0x30, "4983e804", fun s => s.set 4 8 (s.r 8 - 0x4)),  -- sub r8,0x4
  (0x34, "ebd3", fun s => { s with pc := 9 }),  -- jmp 0x9
  (0x36, "4d85c0", fun s => s.cmp 3 (s.r 8) 0),  -- test r8,r8
  (0x39, "7436", fun s => s.jump 2 113 fun a b => a == b),  -- je 0x71
  (0x3b, "8b0e", fun s => s.keep 2 1 (wide (ld s.mem (s.r 6) 4))),  -- mov ecx,DWORD PTR [rsi]
  (0x3d, "660f6ec1", fun s => s.sse 4 0 (mk 32 1 fun _ => low (s.r 1))),  -- movd xmm0,ecx
  (0x41, "8b08", fun s => s.keep 2 1 (wide (ld s.mem (s.r 0) 4))),  -- mov ecx,DWORD PTR [rax]
  (0x43, "660f6ed1", fun s => s.sse 4 2 (mk 32 1 fun _ => low (s.r 1))),  -- movd xmm2,ecx
  (0x47, "8b0f", fun s => s.keep 2 1 (wide (ld s.mem (s.r 7) 4))),  -- mov ecx,DWORD PTR [rdi]
  (0x49, "660f6ec9", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 1))),  -- movd xmm1,ecx
  (0x4d, "f30f59c2", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 2) 0) else lane 32 (s.v 0) i)),  -- mulss xmm0,xmm2
  (0x51, "f30f59cb", fun s => s.sse 4 1 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 1) i)),  -- mulss xmm1,xmm3
  (0x55, "f30f58c1", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0) else lane 32 (s.v 0) i)),  -- addss xmm0,xmm1
  (0x59, "660f7ec1", fun s => s.keep 4 1 (wide (lane 32 (s.v 0) 0))),  -- movd ecx,xmm0
  (0x5d, "890e", fun s => s.store4 2 (s.r 6) (low (s.r 1))),  -- mov DWORD PTR [rsi],ecx
  (0x5f, "4883c604", fun s => s.set 4 6 (s.r 6 + 0x4)),  -- add rsi,0x4
  (0x63, "4883c704", fun s => s.set 4 7 (s.r 7 + 0x4)),  -- add rdi,0x4
  (0x67, "4883c004", fun s => s.set 4 0 (s.r 0 + 0x4)),  -- add rax,0x4
  (0x6b, "4983e801", fun s => s.set 4 8 (s.r 8 - 0x1)),  -- sub r8,0x1
  (0x6f, "ebc5", fun s => { s with pc := 54 })]  -- jmp 0x36

theorem vax_bytes (E : Env) : (vax E).fits 0 113 = true ∧ ((Ki.Code.ops.find? (·.name = "vaxpby")).map (·.code)) = some (vax E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "vaxpby")).map (·.code)) = some (vax Env.any).bytes)

/-- One element. -/
theorem vax_one (E : Env) (s : State) (hp : s.pc = 0x3b) (b : BitVec 32) (hb : lane 32 (s.v 3) 0 = b) : Reach (vax E) s 0x36 fun u =>
    u.r 6 = s.r 6 + 4 ∧ u.r 7 = s.r 7 + 4 ∧ u.r 0 = s.r 0 + 4 ∧ u.r 8 = s.r 8 - 1 ∧ u.v 3 = s.v 3 ∧ u.mem = st4 s.mem (s.r 6) ((axf E b) (ld s.mem (s.r 6) 4) (ld s.mem (s.r 7) 4) (ld s.mem (s.r 0) 4)) ∧ Keeps [0, 1, 6, 7, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  subst hb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 16 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine congrArg (st4 m (r 6)) ?_
  try simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem vax_rest (E : Env) (b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x36 → (s.r 8).toNat = n → lane 32 (s.v 3) 0 = b →
    Reach (vax E) s 113 fun u => u.mem = each (axf E b) s.mem (s.r 6) (s.r 7) (s.r 0) n ∧ Keeps [0, 1, 6, 7, 8] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 8 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h hb
    have one : Reach (vax E) s 0x3b fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 8 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (vax_one E t pt b (by rw [t2]; exact hb)).trans fun u pu ⟨u1, u2, u3, uc, uv, um, uk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [uc, t1]; bv_omega) (by rw [uv, t2]; exact hb)
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, u3, um, t1, t3]; rfl
/-- Four elements. -/
theorem vax_fours (E : Env) (s : State) (hp : s.pc = 0xf) (b : BitVec 32) (hb : (∀ i < 4, lane 32 (s.v 3) i = b))
    (h1 : 16 ≤ (s.r 7 - s.r 6).toNat) (h2 : 16 ≤ (s.r 6 - s.r 7).toNat) (h3 : 16 ≤ (s.r 0 - s.r 6).toNat) (h4 : 16 ≤ (s.r 6 - s.r 0).toNat) : Reach (vax E) s 0x9 fun u =>
    u.r 6 = s.r 6 + 16 ∧ u.r 7 = s.r 7 + 16 ∧ u.r 0 = s.r 0 + 16 ∧ u.r 8 = s.r 8 - 4 ∧ u.v 3 = s.v 3 ∧ u.mem = each (axf E b) s.mem (s.r 6) (s.r 7) (s.r 0) 4 ∧ Keeps [0, 1, 6, 7, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 12 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine each_four (axf E b) m (r 6) (r 7) (r 0) h1 h2 h3 h4 _ fun i hi => ?_
  have hb := hb i hi
  simp only at hb
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  simp only [hb]
  try rfl
theorem vax_all (E : Env) (b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x9 → (s.r 8).toNat = n → (∀ i < 4, lane 32 (s.v 3) i = b) →
    4 * n ≤ (s.r 7 - s.r 6).toNat → 4 * n ≤ (s.r 6 - s.r 7).toNat → 4 * n ≤ (s.r 0 - s.r 6).toNat → 4 * n ≤ (s.r 6 - s.r 0).toNat → Reach (vax E) s 113 fun u => u.mem = each (axf E b) s.mem (s.r 6) (s.r 7) (s.r 0) n ∧ Keeps [0, 1, 6, 7, 8] s u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hp h hb h1 h2 h3 h4
    have one : Reach (vax E) s (if n < 4 then 0x36 else 0xf) fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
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
      obtain ⟨w, g, w1, w2, w3⟩ := vax_rest E b n t pt (by rw [t1]; exact h) (by rw [t2]; exact hb 0 (by omega))
      exact ⟨w, g, w1, by rw [w2, t1, t3], fun q hq => (w3 q hq).trans (by rw [t1])⟩
    · rw [ite_eq_right c] at pt
      refine (vax_fours E t pt b (by rw [t2]; exact hb) (by rw [t1]; omega) (by rw [t1]; omega) (by rw [t1]; omega) (by rw [t1]; omega)).trans fun u pu ⟨u1, u2, u3, uc, uv, um, uk⟩ => ?_
      rw [t1] at u1 u2 u3 uc
      have sub : ∀ p q : W, p + 16 - (q + 16) = p - q := fun p q => by bv_omega
      obtain ⟨w, g, w1, w2, w3⟩ := ih (n - 4) (by omega) u pu (by rw [uc]; bv_omega) (by rw [uv, t2]; exact hb) (by rw [u1, u2, sub]; omega) (by rw [u1, u2, sub]; omega) (by rw [u1, u3, sub]; omega) (by rw [u1, u3, sub]; omega)
      refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
      rw [w2, u1, u2, u3, um, t1, t3, ← each_add]; congr 1; omega
/-- `vaxpby` on x86-64: four at a time, so the array that changes must lie apart. -/
theorem vaxpby_x86 (E : Env) (s : State) (hp : s.pc = 0) (h1 : 4 * (s.r 8).toNat ≤ (s.r 7 - s.r 6).toNat) (h2 : 4 * (s.r 8).toNat ≤ (s.r 6 - s.r 7).toNat) (h3 : 4 * (s.r 8).toNat ≤ (s.r 0 - s.r 6).toNat) (h4 : 4 * (s.r 8).toNat ≤ (s.r 6 - s.r 0).toNat) :
    Reach (vax E) s 113 fun u => u.mem = each (axf E (low (s.r 3))) s.mem (s.r 6) (s.r 7) (s.r 0) (s.r 8).toNat ∧ Keeps [0, 1, 6, 7, 8] s u := by
  have one : Reach (vax E) s 0x9 fun u => u.r = s.r ∧ u.mem = s.mem ∧ (∀ i < 4, lane 32 (u.v 3) i = low (s.r 3)) := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, fun i hi => by
      have p : pick [0, 0, 0, 0] i = 0 := by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
      simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, p, low_wide', ite_true, ↓reduceIte]⟩
  refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
  obtain ⟨w, g, w1, w2, w3⟩ := vax_all E _ _ t pt rfl t3 (by rw [t1]; exact h1) (by rw [t1]; exact h2) (by rw [t1]; exact h3) (by rw [t1]; exact h4)
  exact ⟨w, g, w1, by rw [w2, t1, t2], fun q hq => (w3 q hq).trans (by rw [t1])⟩

def vaa (E : Env) : Code := [
  (0x0, "230c044e", fun s => s.vec 4 3 (mk 32 4 fun _ => low (s.r 1))),  -- dup v3.4s, w1
  (0x4, "9f1000f1", fun s => s.cmp 4 (s.r 4) (4)),  -- cmp x4, #4
  (0x8, "a3010054", fun s => s.jump 4 60 fun a b => a.ult b),  -- b.lo #52
  (0xc, "4000c03d", fun s => s.vec 4 0 (mk 32 4 fun i => ld s.mem (s.r 2 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q0, [x2]
  (0x10, "0200c03d", fun s => s.vec 4 2 (mk 32 4 fun i => ld s.mem (s.r 0 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q2, [x0]
  (0x14, "6100c03d", fun s => s.vec 4 1 (mk 32 4 fun i => ld s.mem (s.r 3 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q1, [x3]
  (0x18, "00dc226e", fun s => s.vec 4 0 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 0) i) (lane 32 (s.v 2) i))),  -- fmul v0.4s, v0.4s, v2.4s
  (0x1c, "21dc236e", fun s => s.vec 4 1 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 1) i) (lane 32 (s.v 3) i))),  -- fmul v1.4s, v1.4s, v3.4s
  (0x20, "00d4214e", fun s => s.vec 4 0 (mk 32 4 fun i => E.add32 (lane 32 (s.v 0) i) (lane 32 (s.v 1) i))),  -- fadd v0.4s, v0.4s, v1.4s
  (0x24, "4000803d", fun s => (s.store8 0 (s.r 2) (lane 64 (s.v 0) 0)).store8 4 (s.r 2 + 8) (lane 64 (s.v 0) 1)),  -- str q0, [x2]
  (0x28, "42400091", fun s => s.keep 4 2 (s.r 2 + 16)),  -- add x2, x2, #16
  (0x2c, "63400091", fun s => s.keep 4 3 (s.r 3 + 16)),  -- add x3, x3, #16
  (0x30, "00400091", fun s => s.keep 4 0 (s.r 0 + 16)),  -- add x0, x0, #16
  (0x34, "841000d1", fun s => s.keep 4 4 (s.r 4 - 4)),  -- sub x4, x4, #4
  (0x38, "f3ffff17", fun s => { s with pc := 4 }),  -- b #-52
  (0x3c, "240200b4", fun s => (s.cmp 0 (s.r 4) 0).jump 4 128 fun a b => a == b),  -- cbz x4, #68
  (0x40, "470040b9", fun s => s.keep 4 7 (wide (ld s.mem (s.r 2) 4))),  -- ldr w7, [x2]
  (0x44, "e000271e", fun s => s.vec 4 0 (mk 32 1 fun _ => low (s.r 7))),  -- fmov s0, w7
  (0x48, "070040b9", fun s => s.keep 4 7 (wide (ld s.mem (s.r 0) 4))),  -- ldr w7, [x0]
  (0x4c, "e200271e", fun s => s.vec 4 2 (mk 32 1 fun _ => low (s.r 7))),  -- fmov s2, w7
  (0x50, "670040b9", fun s => s.keep 4 7 (wide (ld s.mem (s.r 3) 4))),  -- ldr w7, [x3]
  (0x54, "e100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 7))),  -- fmov s1, w7
  (0x58, "0008221e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 2) 0))),  -- fmul s0, s0, s2
  (0x5c, "2108231e", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 3) 0))),  -- fmul s1, s1, s3
  (0x60, "0028211e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0))),  -- fadd s0, s0, s1
  (0x64, "0700261e", fun s => s.keep 4 7 (wide (lane 32 (s.v 0) 0))),  -- fmov w7, s0
  (0x68, "470000b9", fun s => s.store4 4 (s.r 2) (low (s.r 7))),  -- str w7, [x2]
  (0x6c, "42100091", fun s => s.keep 4 2 (s.r 2 + 4)),  -- add x2, x2, #4
  (0x70, "63100091", fun s => s.keep 4 3 (s.r 3 + 4)),  -- add x3, x3, #4
  (0x74, "00100091", fun s => s.keep 4 0 (s.r 0 + 4)),  -- add x0, x0, #4
  (0x78, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x7c, "f0ffff17", fun s => { s with pc := 60 })]  -- b #-64

theorem vaa_bytes (E : Env) : (vaa E).fits 0 128 = true ∧ ((Ki.Code.ops.find? (·.name = "arm vaxpby")).map (·.code)) = some (vaa E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm vaxpby")).map (·.code)) = some (vaa Env.any).bytes)

/-- One element. -/
theorem vaa_one (E : Env) (s : State) (hp : s.pc = 0x40) (b : BitVec 32) (hb : lane 32 (s.v 3) 0 = b) : Reach (vaa E) s 0x3c fun u =>
    u.r 2 = s.r 2 + 4 ∧ u.r 3 = s.r 3 + 4 ∧ u.r 0 = s.r 0 + 4 ∧ u.r 4 = s.r 4 - 1 ∧ u.v 3 = s.v 3 ∧ u.mem = st4 s.mem (s.r 2) ((axf E b) (ld s.mem (s.r 2) 4) (ld s.mem (s.r 3) 4) (ld s.mem (s.r 0) 4)) ∧ Keeps [0, 2, 3, 4, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  subst hb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 16 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine congrArg (st4 m (r 2)) ?_
  try simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem vaa_rest (E : Env) (b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x3c → (s.r 4).toNat = n → lane 32 (s.v 3) 0 = b →
    Reach (vaa E) s 128 fun u => u.mem = each (axf E b) s.mem (s.r 2) (s.r 3) (s.r 0) n ∧ Keeps [0, 2, 3, 4, 7] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 4 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h hb
    have one : Reach (vaa E) s 0x40 fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 4 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (vaa_one E t pt b (by rw [t2]; exact hb)).trans fun u pu ⟨u1, u2, u3, uc, uv, um, uk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [uc, t1]; bv_omega) (by rw [uv, t2]; exact hb)
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, u3, um, t1, t3]; rfl
/-- Four elements. -/
theorem vaa_fours (E : Env) (s : State) (hp : s.pc = 0xc) (b : BitVec 32) (hb : (∀ i < 4, lane 32 (s.v 3) i = b))
    (h1 : 16 ≤ (s.r 3 - s.r 2).toNat) (h2 : 16 ≤ (s.r 2 - s.r 3).toNat) (h3 : 16 ≤ (s.r 0 - s.r 2).toNat) (h4 : 16 ≤ (s.r 2 - s.r 0).toNat) : Reach (vaa E) s 0x4 fun u =>
    u.r 2 = s.r 2 + 16 ∧ u.r 3 = s.r 3 + 16 ∧ u.r 0 = s.r 0 + 16 ∧ u.r 4 = s.r 4 - 4 ∧ u.v 3 = s.v 3 ∧ u.mem = each (axf E b) s.mem (s.r 2) (s.r 3) (s.r 0) 4 ∧ Keeps [0, 2, 3, 4, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 12 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, by rests⟩
  refine each_four (axf E b) m (r 2) (r 3) (r 0) h1 h2 h3 h4 _ fun i hi => ?_
  have hb := hb i hi
  simp only at hb
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  simp only [hb]
  try rfl
theorem vaa_all (E : Env) (b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x4 → (s.r 4).toNat = n → (∀ i < 4, lane 32 (s.v 3) i = b) →
    4 * n ≤ (s.r 3 - s.r 2).toNat → 4 * n ≤ (s.r 2 - s.r 3).toNat → 4 * n ≤ (s.r 0 - s.r 2).toNat → 4 * n ≤ (s.r 2 - s.r 0).toNat → Reach (vaa E) s 128 fun u => u.mem = each (axf E b) s.mem (s.r 2) (s.r 3) (s.r 0) n ∧ Keeps [0, 2, 3, 4, 7] s u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hp h hb h1 h2 h3 h4
    have one : Reach (vaa E) s (if n < 4 then 0x3c else 0xc) fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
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
      obtain ⟨w, g, w1, w2, w3⟩ := vaa_rest E b n t pt (by rw [t1]; exact h) (by rw [t2]; exact hb 0 (by omega))
      exact ⟨w, g, w1, by rw [w2, t1, t3], fun q hq => (w3 q hq).trans (by rw [t1])⟩
    · rw [ite_eq_right c] at pt
      refine (vaa_fours E t pt b (by rw [t2]; exact hb) (by rw [t1]; omega) (by rw [t1]; omega) (by rw [t1]; omega) (by rw [t1]; omega)).trans fun u pu ⟨u1, u2, u3, uc, uv, um, uk⟩ => ?_
      rw [t1] at u1 u2 u3 uc
      have sub : ∀ p q : W, p + 16 - (q + 16) = p - q := fun p q => by bv_omega
      obtain ⟨w, g, w1, w2, w3⟩ := ih (n - 4) (by omega) u pu (by rw [uc]; bv_omega) (by rw [uv, t2]; exact hb) (by rw [u1, u2, sub]; omega) (by rw [u1, u2, sub]; omega) (by rw [u1, u3, sub]; omega) (by rw [u1, u3, sub]; omega)
      refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
      rw [w2, u1, u2, u3, um, t1, t3, ← each_add]; congr 1; omega
/-- `vaxpby` on AArch64: four at a time, so the array that changes must lie apart. -/
theorem vaxpby_arm (E : Env) (s : State) (hp : s.pc = 0) (h1 : 4 * (s.r 4).toNat ≤ (s.r 3 - s.r 2).toNat) (h2 : 4 * (s.r 4).toNat ≤ (s.r 2 - s.r 3).toNat) (h3 : 4 * (s.r 4).toNat ≤ (s.r 0 - s.r 2).toNat) (h4 : 4 * (s.r 4).toNat ≤ (s.r 2 - s.r 0).toNat) :
    Reach (vaa E) s 128 fun u => u.mem = each (axf E (low (s.r 1))) s.mem (s.r 2) (s.r 3) (s.r 0) (s.r 4).toNat ∧ Keeps [0, 2, 3, 4, 7] s u := by
  have one : Reach (vaa E) s 0x4 fun u => u.r = s.r ∧ u.mem = s.mem ∧ (∀ i < 4, lane 32 (u.v 3) i = low (s.r 1)) := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, fun i hi => by simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]⟩
  refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
  obtain ⟨w, g, w1, w2, w3⟩ := vaa_all E _ _ t pt rfl t3 (by rw [t1]; exact h1) (by rw [t1]; exact h2) (by rw [t1]; exact h3) (by rw [t1]; exact h4)
  exact ⟨w, g, w1, by rw [w2, t1, t2], fun q hq => (w3 q hq).trans (by rw [t1])⟩

def var (E : Env) : Code := [
  (0x0, "d38105f0", fun s => s.vec 4 3 (mk 32 1 fun _ => low (s.r 11))),  -- fmv.w.x ft3, a1
  (0x4, "630a0702", fun s => (s.cmp 0 (s.r 14) 0).jump 4 56 fun a b => a == b),  -- beqz a4, 52
  (0x8, "07200600", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 12) 4)),  -- flw ft0, 0(a2)
  (0xc, "07210500", fun s => s.vec 4 2 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- flw ft2, 0(a0)
  (0x10, "87a00600", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 13) 4)),  -- flw ft1, 0(a3)
  (0x14, "53702010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 2) 0))),  -- fmul.s ft0, ft0, ft2
  (0x18, "d3f03010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 3) 0))),  -- fmul.s ft1, ft1, ft3
  (0x1c, "53701000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0))),  -- fadd.s ft0, ft0, ft1
  (0x20, "27200600", fun s => s.store4 4 (s.r 12) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(a2)
  (0x24, "13064600", fun s => s.keep 4 12 (s.r 12 + 4)),  -- addi a2, a2, 4
  (0x28, "93864600", fun s => s.keep 4 13 (s.r 13 + 4)),  -- addi a3, a3, 4
  (0x2c, "13054500", fun s => s.keep 4 10 (s.r 10 + 4)),  -- addi a0, a0, 4
  (0x30, "1307f7ff", fun s => s.keep 4 14 (s.r 14 + 0xffffffffffffffff)),  -- addi a4, a4, -1
  (0x34, "6ff01ffd", fun s => { s with pc := 4 })]  -- j -48

theorem var_bytes (E : Env) : (var E).fits 0 56 = true ∧ ((Ki.Code.ops.find? (·.name = "rv vaxpby")).map (·.code)) = some (var E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv vaxpby")).map (·.code)) = some (var Env.any).bytes)

/-- One element. -/
theorem var_one (E : Env) (s : State) (hp : s.pc = 0x8) (b : BitVec 32) (hb : lane 32 (s.v 3) 0 = b) : Reach (var E) s 0x4 fun u =>
    u.r 12 = s.r 12 + 4 ∧ u.r 13 = s.r 13 + 4 ∧ u.r 10 = s.r 10 + 4 ∧ u.r 14 = s.r 14 - 1 ∧ u.v 3 = s.v 3 ∧ u.mem = st4 s.mem (s.r 12) ((axf E b) (ld s.mem (s.r 12) 4) (ld s.mem (s.r 13) 4) (ld s.mem (s.r 10) 4)) ∧ Keeps [10, 12, 13, 14] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  subst hb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 12 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, by show r 14 + 0xffffffffffffffff = r 14 - 1; bv_omega, rfl, ?_, by rests⟩
  refine congrArg (st4 m (r 12)) ?_
  try simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem var_rest (E : Env) (b : BitVec 32) : ∀ (n : Nat) (s : State), s.pc = 0x4 → (s.r 14).toNat = n → lane 32 (s.v 3) 0 = b →
    Reach (var E) s 56 fun u => u.mem = each (axf E b) s.mem (s.r 12) (s.r 13) (s.r 10) n ∧ Keeps [10, 12, 13, 14] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 14 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h hb
    have one : Reach (var E) s 0x8 fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 14 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (var_one E t pt b (by rw [t2]; exact hb)).trans fun u pu ⟨u1, u2, u3, uc, uv, um, uk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [uc, t1]; bv_omega) (by rw [uv, t2]; exact hb)
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, u3, um, t1, t3]; rfl
/-- `vaxpby` on RISC-V. -/
theorem vaxpby_rv (E : Env) (s : State) (hp : s.pc = 0) :
    Reach (var E) s 56 fun u => u.mem = each (axf E (low (s.r 11))) s.mem (s.r 12) (s.r 13) (s.r 10) (s.r 14).toNat ∧ Keeps [10, 12, 13, 14] s u := by
  have one : Reach (var E) s 0x4 fun u => u.r = s.r ∧ u.mem = s.mem ∧ (lane 32 (u.v 3) 0 = low (s.r 11)) := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, by simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]⟩
  refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
  obtain ⟨w, g, w1, w2, w3⟩ := var_rest E _ _ t pt rfl t3 
  exact ⟨w, g, w1, by rw [w2, t1, t2], fun q hq => (w3 q hq).trans (by rw [t1])⟩

def cpx (E : Env) : Code := [
  (0x0, "4983f804", fun s => s.cmp 4 (s.r 8) 0x4),  -- cmp r8,0x4
  (0x4, "7214", fun s => s.jump 2 26 fun a b => a.ult b),  -- jb 0x1a
  (0x6, "0f1007", fun s => s.sse 3 0 (mk 32 4 fun i => ld s.mem (s.r 7 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm0,XMMWORD PTR [rdi]
  (0x9, "0f1106", fun s => (s.store8 0 (s.r 6) (lane 64 (s.v 0) 0)).store8 3 (s.r 6 + 8) (lane 64 (s.v 0) 1)),  -- movups XMMWORD PTR [rsi],xmm0
  (0xc, "4883c610", fun s => s.set 4 6 (s.r 6 + 0x10)),  -- add rsi,0x10
  (0x10, "4883c710", fun s => s.set 4 7 (s.r 7 + 0x10)),  -- add rdi,0x10
  (0x14, "4983e804", fun s => s.set 4 8 (s.r 8 - 0x4)),  -- sub r8,0x4
  (0x18, "ebe6", fun s => { s with pc := 0 }),  -- jmp 0x0
  (0x1a, "4d85c0", fun s => s.cmp 3 (s.r 8) 0),  -- test r8,r8
  (0x1d, "7412", fun s => s.jump 2 49 fun a b => a == b),  -- je 0x31
  (0x1f, "8b0f", fun s => s.keep 2 1 (wide (ld s.mem (s.r 7) 4))),  -- mov ecx,DWORD PTR [rdi]
  (0x21, "890e", fun s => s.store4 2 (s.r 6) (low (s.r 1))),  -- mov DWORD PTR [rsi],ecx
  (0x23, "4883c604", fun s => s.set 4 6 (s.r 6 + 0x4)),  -- add rsi,0x4
  (0x27, "4883c704", fun s => s.set 4 7 (s.r 7 + 0x4)),  -- add rdi,0x4
  (0x2b, "4983e801", fun s => s.set 4 8 (s.r 8 - 0x1)),  -- sub r8,0x1
  (0x2f, "ebe9", fun s => { s with pc := 26 })]  -- jmp 0x1a

theorem cpx_bytes (E : Env) : (cpx E).fits 0 49 = true ∧ ((Ki.Code.ops.find? (·.name = "copy")).map (·.code)) = some (cpx E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "copy")).map (·.code)) = some (cpx Env.any).bytes)

/-- One element. -/
theorem cpx_one (E : Env) (s : State) (hp : s.pc = 0x1f) (hb : True) : Reach (cpx E) s 0x1a fun u =>
    u.r 6 = s.r 6 + 4 ∧ u.r 7 = s.r 7 + 4 ∧ u.r 8 = s.r 8 - 1 ∧ True ∧ u.mem = st4 s.mem (s.r 6) (cpf (ld s.mem (s.r 6) 4) (ld s.mem (s.r 7) 4) (ld s.mem (s.r 7) 4)) ∧ Keeps [1, 6, 7, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, trivial, ?_, by rests⟩
  refine congrArg (st4 m (r 6)) ?_
  try simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem cpx_rest (E : Env) : ∀ (n : Nat) (s : State), s.pc = 0x1a → (s.r 8).toNat = n → True →
    Reach (cpx E) s 49 fun u => u.mem = each cpf s.mem (s.r 6) (s.r 7) (s.r 7) n ∧ Keeps [1, 6, 7, 8] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 8 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h hb
    have one : Reach (cpx E) s 0x1f fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 8 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (cpx_one E t pt trivial).trans fun u pu ⟨u1, u2, uc, uv, um, uk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [uc, t1]; bv_omega) trivial
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, um, t1, t3]; rfl
/-- Four elements. -/
theorem cpx_fours (E : Env) (s : State) (hp : s.pc = 0x6) (hb : True)
    (h1 : 16 ≤ (s.r 7 - s.r 6).toNat) (h2 : 16 ≤ (s.r 6 - s.r 7).toNat) : Reach (cpx E) s 0x0 fun u =>
    u.r 6 = s.r 6 + 16 ∧ u.r 7 = s.r 7 + 16 ∧ u.r 8 = s.r 8 - 4 ∧ True ∧ u.mem = each cpf s.mem (s.r 6) (s.r 7) (s.r 7) 4 ∧ Keeps [1, 6, 7, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, trivial, ?_, by rests⟩
  refine each_four cpf m (r 6) (r 7) (r 7) h1 h2 h1 h2 _ fun i hi => ?_
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
theorem cpx_all (E : Env) : ∀ (n : Nat) (s : State), s.pc = 0x0 → (s.r 8).toNat = n → True →
    4 * n ≤ (s.r 7 - s.r 6).toNat → 4 * n ≤ (s.r 6 - s.r 7).toNat → Reach (cpx E) s 49 fun u => u.mem = each cpf s.mem (s.r 6) (s.r 7) (s.r 7) n ∧ Keeps [1, 6, 7, 8] s u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hp h hb h1 h2
    have one : Reach (cpx E) s (if n < 4 then 0x1a else 0x6) fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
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
      obtain ⟨w, g, w1, w2, w3⟩ := cpx_rest E n t pt (by rw [t1]; exact h) trivial
      exact ⟨w, g, w1, by rw [w2, t1, t3], fun q hq => (w3 q hq).trans (by rw [t1])⟩
    · rw [ite_eq_right c] at pt
      refine (cpx_fours E t pt trivial (by rw [t1]; omega) (by rw [t1]; omega)).trans fun u pu ⟨u1, u2, uc, uv, um, uk⟩ => ?_
      rw [t1] at u1 u2 uc
      have sub : ∀ p q : W, p + 16 - (q + 16) = p - q := fun p q => by bv_omega
      obtain ⟨w, g, w1, w2, w3⟩ := ih (n - 4) (by omega) u pu (by rw [uc]; bv_omega) trivial (by rw [u1, u2, sub]; omega) (by rw [u1, u2, sub]; omega)
      refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
      rw [w2, u1, u2, um, t1, t3, ← each_add]; congr 1; omega
/-- `copy` on x86-64: four at a time, so the array that changes must lie apart. -/
theorem copy_x86 (E : Env) (s : State) (hp : s.pc = 0) (h1 : 4 * (s.r 8).toNat ≤ (s.r 7 - s.r 6).toNat) (h2 : 4 * (s.r 8).toNat ≤ (s.r 6 - s.r 7).toNat) :
    Reach (cpx E) s 49 fun u => u.mem = each cpf s.mem (s.r 6) (s.r 7) (s.r 7) (s.r 8).toNat ∧ Keeps [1, 6, 7, 8] s u := by
  exact cpx_all E _ s hp rfl trivial h1 h2

def cpa : Code := [
  (0x0, "9f1000f1", fun s => s.cmp 4 (s.r 4) (4)),  -- cmp x4, #4
  (0x4, "e3000054", fun s => s.jump 4 32 fun a b => a.ult b),  -- b.lo #28
  (0x8, "6000c03d", fun s => s.vec 4 0 (mk 32 4 fun i => ld s.mem (s.r 3 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q0, [x3]
  (0xc, "4000803d", fun s => (s.store8 0 (s.r 2) (lane 64 (s.v 0) 0)).store8 4 (s.r 2 + 8) (lane 64 (s.v 0) 1)),  -- str q0, [x2]
  (0x10, "42400091", fun s => s.keep 4 2 (s.r 2 + 16)),  -- add x2, x2, #16
  (0x14, "63400091", fun s => s.keep 4 3 (s.r 3 + 16)),  -- add x3, x3, #16
  (0x18, "841000d1", fun s => s.keep 4 4 (s.r 4 - 4)),  -- sub x4, x4, #4
  (0x1c, "f9ffff17", fun s => { s with pc := 0 }),  -- b #-28
  (0x20, "e40000b4", fun s => (s.cmp 0 (s.r 4) 0).jump 4 60 fun a b => a == b),  -- cbz x4, #28
  (0x24, "670040b9", fun s => s.keep 4 7 (wide (ld s.mem (s.r 3) 4))),  -- ldr w7, [x3]
  (0x28, "470000b9", fun s => s.store4 4 (s.r 2) (low (s.r 7))),  -- str w7, [x2]
  (0x2c, "42100091", fun s => s.keep 4 2 (s.r 2 + 4)),  -- add x2, x2, #4
  (0x30, "63100091", fun s => s.keep 4 3 (s.r 3 + 4)),  -- add x3, x3, #4
  (0x34, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x38, "faffff17", fun s => { s with pc := 32 })]  -- b #-24

theorem cpa_bytes (E : Env) : (cpa).fits 0 60 = true ∧ ((Ki.Code.ops.find? (·.name = "arm copy")).map (·.code)) = some (cpa).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm copy")).map (·.code)) = some (cpa).bytes)

/-- One element. -/
theorem cpa_one (E : Env) (s : State) (hp : s.pc = 0x24) (hb : True) : Reach (cpa) s 0x20 fun u =>
    u.r 2 = s.r 2 + 4 ∧ u.r 3 = s.r 3 + 4 ∧ u.r 4 = s.r 4 - 1 ∧ True ∧ u.mem = st4 s.mem (s.r 2) (cpf (ld s.mem (s.r 2) 4) (ld s.mem (s.r 3) 4) (ld s.mem (s.r 3) 4)) ∧ Keeps [2, 3, 4, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, trivial, ?_, by rests⟩
  refine congrArg (st4 m (r 2)) ?_
  try simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem cpa_rest (E : Env) : ∀ (n : Nat) (s : State), s.pc = 0x20 → (s.r 4).toNat = n → True →
    Reach (cpa) s 60 fun u => u.mem = each cpf s.mem (s.r 2) (s.r 3) (s.r 3) n ∧ Keeps [2, 3, 4, 7] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 4 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h hb
    have one : Reach (cpa) s 0x24 fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 4 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (cpa_one E t pt trivial).trans fun u pu ⟨u1, u2, uc, uv, um, uk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [uc, t1]; bv_omega) trivial
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, um, t1, t3]; rfl
/-- Four elements. -/
theorem cpa_fours (E : Env) (s : State) (hp : s.pc = 0x8) (hb : True)
    (h1 : 16 ≤ (s.r 3 - s.r 2).toNat) (h2 : 16 ≤ (s.r 2 - s.r 3).toNat) : Reach (cpa) s 0x0 fun u =>
    u.r 2 = s.r 2 + 16 ∧ u.r 3 = s.r 3 + 16 ∧ u.r 4 = s.r 4 - 4 ∧ True ∧ u.mem = each cpf s.mem (s.r 2) (s.r 3) (s.r 3) 4 ∧ Keeps [2, 3, 4, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, rfl, trivial, ?_, by rests⟩
  refine each_four cpf m (r 2) (r 3) (r 3) h1 h2 h1 h2 _ fun i hi => ?_
  simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
theorem cpa_all (E : Env) : ∀ (n : Nat) (s : State), s.pc = 0x0 → (s.r 4).toNat = n → True →
    4 * n ≤ (s.r 3 - s.r 2).toNat → 4 * n ≤ (s.r 2 - s.r 3).toNat → Reach (cpa) s 60 fun u => u.mem = each cpf s.mem (s.r 2) (s.r 3) (s.r 3) n ∧ Keeps [2, 3, 4, 7] s u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hp h hb h1 h2
    have one : Reach (cpa) s (if n < 4 then 0x20 else 0x8) fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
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
      obtain ⟨w, g, w1, w2, w3⟩ := cpa_rest E n t pt (by rw [t1]; exact h) trivial
      exact ⟨w, g, w1, by rw [w2, t1, t3], fun q hq => (w3 q hq).trans (by rw [t1])⟩
    · rw [ite_eq_right c] at pt
      refine (cpa_fours E t pt trivial (by rw [t1]; omega) (by rw [t1]; omega)).trans fun u pu ⟨u1, u2, uc, uv, um, uk⟩ => ?_
      rw [t1] at u1 u2 uc
      have sub : ∀ p q : W, p + 16 - (q + 16) = p - q := fun p q => by bv_omega
      obtain ⟨w, g, w1, w2, w3⟩ := ih (n - 4) (by omega) u pu (by rw [uc]; bv_omega) trivial (by rw [u1, u2, sub]; omega) (by rw [u1, u2, sub]; omega)
      refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
      rw [w2, u1, u2, um, t1, t3, ← each_add]; congr 1; omega
/-- `copy` on AArch64: four at a time, so the array that changes must lie apart. -/
theorem copy_arm (E : Env) (s : State) (hp : s.pc = 0) (h1 : 4 * (s.r 4).toNat ≤ (s.r 3 - s.r 2).toNat) (h2 : 4 * (s.r 4).toNat ≤ (s.r 2 - s.r 3).toNat) :
    Reach (cpa) s 60 fun u => u.mem = each cpf s.mem (s.r 2) (s.r 3) (s.r 3) (s.r 4).toNat ∧ Keeps [2, 3, 4, 7] s u := by
  exact cpa_all E _ s hp rfl trivial h1 h2

def cpr : Code := [
  (0x0, "630e0700", fun s => (s.cmp 0 (s.r 14) 0).jump 4 28 fun a b => a == b),  -- beqz a4, 28
  (0x4, "07a00600", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 13) 4)),  -- flw ft0, 0(a3)
  (0x8, "27200600", fun s => s.store4 4 (s.r 12) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(a2)
  (0xc, "13064600", fun s => s.keep 4 12 (s.r 12 + 4)),  -- addi a2, a2, 4
  (0x10, "93864600", fun s => s.keep 4 13 (s.r 13 + 4)),  -- addi a3, a3, 4
  (0x14, "1307f7ff", fun s => s.keep 4 14 (s.r 14 + 0xffffffffffffffff)),  -- addi a4, a4, -1
  (0x18, "6ff09ffe", fun s => { s with pc := 0 })]  -- j -24

theorem cpr_bytes (E : Env) : (cpr).fits 0 28 = true ∧ ((Ki.Code.ops.find? (·.name = "rv copy")).map (·.code)) = some (cpr).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv copy")).map (·.code)) = some (cpr).bytes)

/-- One element. -/
theorem cpr_one (E : Env) (s : State) (hp : s.pc = 0x4) (hb : True) : Reach (cpr) s 0x0 fun u =>
    u.r 12 = s.r 12 + 4 ∧ u.r 13 = s.r 13 + 4 ∧ u.r 14 = s.r 14 - 1 ∧ True ∧ u.mem = st4 s.mem (s.r 12) (cpf (ld s.mem (s.r 12) 4) (ld s.mem (s.r 13) 4) (ld s.mem (s.r 13) 4)) ∧ Keeps [12, 13, 14] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, by show r 14 + 0xffffffffffffffff = r 14 - 1; bv_omega, trivial, ?_, by rests⟩
  refine congrArg (st4 m (r 12)) ?_
  try simp (disch := first | assumption | decide | omega) only [State.sse, State.vec, State.set, State.keep, State.cmp, State.store8, State.store4, ↓put_same, ↓put_other, lane_over, lane_mk, low_wide', ite_true, ↓reduceIte]
  try rfl
/-- The rest, one by one. -/
theorem cpr_rest (E : Env) : ∀ (n : Nat) (s : State), s.pc = 0x0 → (s.r 14).toNat = n → True →
    Reach (cpr) s 28 fun u => u.mem = each cpf s.mem (s.r 12) (s.r 13) (s.r 13) n ∧ Keeps [12, 13, 14] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h hb
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 14 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h hb
    have one : Reach (cpr) s 0x4 fun u => u.r = s.r ∧ u.v = s.v ∧ u.mem = s.mem := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      have h1 : ¬ r 14 = 0 := fun e => by simp only [e] at h; simp at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine one.trans fun t pt ⟨t1, t2, t3⟩ => ?_
    refine (cpr_one E t pt trivial).trans fun u pu ⟨u1, u2, uc, uv, um, uk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [uc, t1]; bv_omega) trivial
    refine ⟨w, g, w1, ?_, fun q hq => ((w3 q hq).trans (uk q hq)).trans (by rw [t1])⟩
    rw [w2, u1, u2, um, t1, t3]; rfl
/-- `copy` on RISC-V. -/
theorem copy_rv (E : Env) (s : State) (hp : s.pc = 0) :
    Reach (cpr) s 28 fun u => u.mem = each cpf s.mem (s.r 12) (s.r 13) (s.r 13) (s.r 14).toNat ∧ Keeps [12, 13, 14] s u := by
  exact cpr_rest E _ s hp rfl trivial

end Ki.Vec
