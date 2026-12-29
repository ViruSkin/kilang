import Ki.Code.DotGgufTab
/-! The loops of `dot` over the blocks of a GGUF file on x86-64, the way without AVX: what one turn does. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec


theorem ggx_st (E : Env) (s : State) (hp : s.pc = 0x282) : ∃ t, Go (ggx E) s t ∧ (t.pc = if s.r 6 = 0 then 0x451 else 0x28b) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_c1 (E : Env) (s : State) (h11 : lane 32 (s.v 11) 0 = 0x77800000#32) (hp : s.pc = 0x28b) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2a2) ∧ (low (t.r 0) = ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, w16]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp only at h11
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x, h11]

theorem ggx_c0 (E : Env) (s : State) (hp : s.pc = 0x2a2) : ∃ t, Go (ggx E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x2b2 else 0x2a9) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (wide (low (r 0))).ult 0xf800000#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_c2 (E : Env) (s : State) (hp : s.pc = 0x2a9) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2b2) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem ggx_c3 (E : Env) (s : State) (hp : s.pc = 0x2b2) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2bf) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem ggx_c (E : Env) (s : State) (h11 : lane 32 (s.v 11) 0 = 0x77800000#32) (hp : s.pc = 0x28b) : ∃ t, Go (ggx E) s t ∧ t.pc = 0x2bf ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [7, 8, 9, 11], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := ggx_c1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := ggx_c0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [7, 8, 9, 11] → q ∈ [6, 7, 8, 9, 11] := by decide
  by_cases c : ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := ggx_c3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := ggx_c2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := ggx_c3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem ggx_w (E : Env) (s : State) (hp : s.pc = 0x2bf) : ∃ t, Go (ggx E) s t ∧ (t.pc = if wide (low (s.r 2)) = 8#64 then 0x2eb else 0x2c4) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (r 2)) = 8#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_n1 (E : Env) (s : State) (hp : s.pc = 0x2c4) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2d5) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 8, 9, 11], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 0) i = s.mem (s.r 7 + s.r 1 + 0xfffffffffffffff0 + BitVec.ofNat 64 i)) ∧ (∀ i < 16, lane 8 (t.v 10) i &&& 15#8 = s.mem (s.r 7 + s.r 1 + 0xfffffffffffffff0 + BitVec.ofNat 64 i) >>> 4) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [shifted _ (by omega) (by omega)]
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggx_n2 (E : Env) (s : State) (h8 : ∀ i < 16, lane 8 (s.v 8) i = 15#8) (hp : s.pc = 0x2d5) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2f6) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 8, 9, 11], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 0) i = (lane 8 (s.v 0) i &&& 15#8) - lane 8 (s.v 9) i ∧ lane 8 (t.v 10) i = (lane 8 (s.v 10) i &&& 15#8) - lane 8 (s.v 9) i) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp only at h8
    constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h8 i hi]

theorem ggx_e (E : Env) (s : State) (hp : s.pc = 0x2eb) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2f6) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 8, 9, 11], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 0) i = s.mem (s.r 7 + 2 + BitVec.ofNat 64 i) ∧ lane 8 (t.v 10) i = s.mem (s.r 7 + 2 + BitVec.ofNat 64 (16 + i))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero] <;> first | rfl | (congr 1; bv_omega)

theorem ggx_m1 (E : Env) (s : State) (hp : s.pc = 0x2f6) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x2fc) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 5, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggx_m2 (E : Env) (s : State) (hp : s.pc = 0x2fc) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x31a) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 5, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = (lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem ggx_m3 (E : Env) (s : State) (hp : s.pc = 0x31a) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x334) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem ggx_m4 (E : Env) (s : State) (hp : s.pc = 0x334) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x33b) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 5, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 (16 + i))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
    try rfl

theorem ggx_m5 (E : Env) (s : State) (hp : s.pc = 0x33b) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x35e) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [1, 5, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 10) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 10) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem ggx_m6 (E : Env) (s : State) (hp : s.pc = 0x35e) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x37c) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 8, 9, 11], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 10) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 10) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem ggx_m7 (E : Env) (s : State) (hp : s.pc = 0x37c) : ∃ t, Go (ggx E) s t ∧ (t.pc = if wide (low (s.r 2)) = 3#64 then 0x3ba else 0x39b) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.itof (lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)) ∧ (lane 32 (t.v 6) 0 = ld s.mem (s.r 10) 4) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (r 2)) = 3#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    congr 1; ac_rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggx_m (E : Env) (s : State) (A : Nat → BitVec 32) (hA : ∀ i < 16, (lane 8 (s.v 0) i).signExtend 32 = A i ∧ (lane 8 (s.v 10) i).signExtend 32 = A (16 + i)) (hp : s.pc = 0x2f6) :
    ∃ t, Go (ggx E) s t ∧ t.pc = (if wide (low (s.r 2)) = 3#64 then 0x3ba else 0x39b) ∧ t.r = s.r ∧ t.mem = s.mem ∧ (∀ q ∈ [5, 7, 8, 9, 11], t.v q = s.v q) ∧ lane 32 (t.v 3) 0 = E.itof (isum (fun i => A i * w8 s.mem (s.r 12) i) 32) ∧ lane 32 (t.v 6) 0 = ld s.mem (s.r 10) 4 := by
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := ggx_m1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggx_m2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := ggx_m3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := ggx_m4 E t3 p3
  obtain ⟨t5, g5, p5, r5, m5, v5, a5⟩ := ggx_m5 E t4 p4
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := ggx_m6 E t5 p5
  obtain ⟨t7, g7, p7, r7, m7, v7, a7, b7⟩ := ggx_m7 E t6 p6
  have e3 := (r3.trans r2).trans r1; have f3 := (m3.trans m2).trans m1
  have er := ((r6.trans r5).trans r4).trans e3; have em := ((m6.trans m5).trans m4).trans f3
  have B : ∀ i < 16, (lane 8 (t1.v 1) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by rw [a1 i hi]; rfl
  have B' : ∀ i < 16, (lane 8 (t4.v 1) i).signExtend 32 = w8 s.mem (s.r 12) (16 + i) := fun i hi => by rw [a4 i hi, f3, e3]; rfl
  have S : lane 32 (t6.v 3) 0 + lane 32 (t6.v 3) 1 + lane 32 (t6.v 3) 2 + lane 32 (t6.v 3) 3 = isum (fun i => A i * w8 s.mem (s.r 12) i) 32 := by
    refine sum4 A (w8 s.mem (s.r 12)) (fun k => lane 32 (t6.v 3) k) fun k hk => ?_
    show lane 32 (t6.v 3) k = _
    rw [a6 k hk, a5 k hk, v4 3 (by decide), a3 k hk, a2 k hk, v5 10 (by decide), v5 1 (by decide), v4 10 (by decide), v3 10 (by decide), v2 10 (by decide), v1 10 (by decide), v2 0 (by decide), v2 1 (by decide), v1 0 (by decide)]
    rw [(hA _ (by omega)).1, (hA _ (by omega)).1, (hA _ (by omega)).1, (hA _ (by omega)).1, (hA _ (by omega)).2, (hA _ (by omega)).2, (hA _ (by omega)).2, (hA _ (by omega)).2]
    rw [B _ (by omega), B _ (by omega), B _ (by omega), B _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega)]
  refine ⟨t7, (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7, by rw [p7, er], r7.trans er, m7.trans em, fun q hq => ?_, by rw [a7, S], by rw [b7, er, em]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rw [v7 q (by simp [hq]), v6 q (by simp [hq]), v5 q (by simp; omega), v4 q (by simp; omega), v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp; omega)]

theorem ggx_ta (E : Env) (s : State) (hp : s.pc = 0x39b) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x3a7) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (lane 32 (s.v 3) 0) (E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0)))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggx_t1 (E : Env) (s : State) (hp : s.pc = 0x3ba) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x3cc) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.mul32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0)) ∧ (∀ i < 16, lane 8 (t.v 4) i = 0x80#8) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    rw [low_const (n := 4) _ 0x80#8 (by intro k hk; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick0]; rfl) hi]

theorem ggx_t2 (E : Env) (s : State) (h4 : ∀ i < 16, lane 8 (s.v 4) i = 0x80#8) (hp : s.pc = 0x3cc) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x3e5) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 6, 7, 8, 9, 11], t.v q = s.v q) ∧ (∀ i < 4, lane 32 (t.v 2) i = 0) ∧ (∀ i < 16, lane 8 (t.v 0) i = s.mem (s.r 12 + BitVec.ofNat 64 i) ^^^ 0x80#8 ∧ lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 (16 + i)) ^^^ 0x80#8) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]
  · intro i hi
    simp only at h4
    constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h4 i hi, BitVec.ofNat_add, BitVec.add_assoc] <;> try rfl

theorem ggx_t3 (E : Env) (s : State) (hp : s.pc = 0x3e5) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x407) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.itof (lane 32 (psad (s.v 0) (s.v 2)) 0 + lane 32 (psad (s.v 1) (s.v 2)) 0 + (lane 32 (psad (s.v 0) (s.v 2)) 2 + lane 32 (psad (s.v 1) (s.v 2)) 2) - 0x1000#32)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    rfl

theorem ggx_d1 (E : Env) (s : State) (h11 : lane 32 (s.v 11) 0 = 0x77800000#32) (hp : s.pc = 0x407) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x41f) ∧ (low (t.r 0) = ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7 + 2) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 3, 4, 6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, w16]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp only at h11
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x, h11]

theorem ggx_d0 (E : Env) (s : State) (hp : s.pc = 0x41f) : ∃ t, Go (ggx E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x42f else 0x426) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (wide (low (r 0))).ult 0xf800000#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_d2 (E : Env) (s : State) (hp : s.pc = 0x426) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x42f) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 3, 4, 6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem ggx_d3 (E : Env) (s : State) (hp : s.pc = 0x42f) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x43c) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 3, 6, 7, 8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem ggx_d (E : Env) (s : State) (h11 : lane 32 (s.v 11) 0 = 0x77800000#32) (hp : s.pc = 0x407) : ∃ t, Go (ggx E) s t ∧ t.pc = 0x43c ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 3, 6, 7, 8, 9, 11], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7 + 2) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := ggx_d1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := ggx_d0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [0, 3, 6, 7, 8, 9, 11] → q ∈ [0, 3, 4, 6, 7, 8, 9, 11] := by decide
  by_cases c : ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := ggx_d3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := ggx_d2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := ggx_d3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem ggx_tz (E : Env) (s : State) (hp : s.pc = 0x43c) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x3a7) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (lane 32 (s.v 3) 0) (E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 0) 0))) (lane 32 (s.v 6) 0))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggx_z (E : Env) (s : State) (hp : s.pc = 0x3a7) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x282) ∧ (t.r 6 = s.r 6 - 1 ∧ t.r 7 = s.r 7 + s.r 1 ∧ t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4) ∧ (∀ q, q ∉ [6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggx_body2 (E : Env) : Body (ggx E) E 0x28b 0x451 6 7 [(7, 18), (12, 32), (10, 4)] [0, 3, 6, 7, 10, 12] (fun s => s.r 2 = 2 ∧ s.r 1 = 18 ∧ lane 32 (s.v 11) 0 = 0x77800000#32 ∧ (∀ i < 16, lane 8 (s.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (s.v 9) i = 8#8) (fun m r => gval E (soft E) (fun x y => E.mul32 y x) 2 m (r 7) (r 12) (r 10)) := by
  intro s hp ⟨k2, k1, k11, k8, k9⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggx_c E s k11 hp
  obtain ⟨t1, g1, p1, r1, v1, m1⟩ := ggx_w E t0 p0
  obtain ⟨t2a, g2a, p2a, r2a, m2a, v2a, a2a, b2a⟩ := ggx_n1 E t1 (by rw [p1, r0 2 (by decide), k2]; rfl)
  obtain ⟨t2, g2b, p2, r2b, m2b, v2b, a2⟩ := ggx_n2 E t2a (by rw [v2a 8 (by decide), v1, v0 8 (by decide)]; exact k8) p2a
  have g2 := g2a.trans g2b; have r2 := r2b.trans r2a; have m2 := m2b.trans m2a
  have v2 : ∀ q ∈ [5, 7, 8, 9, 11], t2.v q = t1.v q := fun q hq => (v2b q hq).trans (v2a q hq)
  have e : s.r 7 + s.r 1 + 0xfffffffffffffff0 = s.r 7 + 2 := by rw [k1]; bv_omega
  have A := nibs 8 8#8 (by simp) s.mem (s.r 7 + 2) (lane 8 (t2.v 0)) (lane 8 (t2.v 10)) fun i hi => by
    have a := a2 i hi
    rw [a2a i hi, b2a i hi, v2a 9 (by decide), v1, v0 9 (by decide), k9 i hi, m1, m0, r1, r0 7 (by decide), r0 1 (by decide), e] at a
    exact a
  obtain ⟨t3, g3, p3, r3', m3, v3, a3, b3⟩ := ggx_m E t2 ((w4 8) s.mem (s.r 7 + 2)) A p2
  have v7 : lane 32 (t3.v 7) 0 = lane 32 (s.v 7) 0 := by rw [v3 7 (by decide), v2 7 (by decide), v1, v0 7 (by decide)]
  have d3 : lane 32 (t3.v 5) 0 = soft E (ld s.mem (s.r 7) 2) := by rw [v3 5 (by decide), v2 5 (by decide), v1]; exact a0
  rw [m2, m1, m0, r2, r1, r0 12 (by decide)] at a3
  rw [m2, m1, m0, r2, r1, r0 10 (by decide)] at b3
  obtain ⟨t4, g4, p4, r4', m4, v4, a4⟩ := ggx_ta E t3 (by rw [p3, r2, r1, r0 2 (by decide), k2]; rfl)
  have r4 : ∀ q, q ∉ [0, 3] → t4.r q = t3.r q := fun q _ => by rw [r4']
  have fin : lane 32 (t4.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (gval E (soft E) (fun x y => E.mul32 y x) 2 s.mem (s.r 7) (s.r 12) (s.r 10)) := by
    rw [a4, v7, a3, b3, d3]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := ggx_z E t4 p4
  obtain ⟨t7, g7, p7, r7, v7', m7⟩ := ggx_st E t6 p6
  have q4 : ∀ q, q ∉ [0, 3] → t4.r q = s.r q := fun q hq => by rw [r4 q hq, r3', r2, r1, r0 q hq]
  have ev : ∀ q ∈ [8, 9, 11], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7', v6, v4 q (by simp [hq]), v3 q (by simp; omega), v2 q (by simp; omega), v1, v0 q (by simp; omega)]
  refine ⟨t7, ((((((g0.trans g1).trans g2).trans g3).trans g4).trans g6).trans g7), by rw [p7, c6.1, q4 6 (by decide)], by rw [r7, c6.1, q4 6 (by decide)], fun p hp => ?_, ⟨by rw [m7, m6, m4, m3, m2, m1, m0], fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2.1, q4 7 (by decide), q4 1 (by decide), k1]
    · rw [r7, c6.2.2.1, q4 12 (by decide)]
    · rw [r7, c6.2.2.2, q4 10 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 2 = 2 ∧ t7.r 1 = 18 ∧ lane 32 (t7.v 11) 0 = 0x77800000#32 ∧ (∀ i < 16, lane 8 (t7.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (t7.v 9) i = 8#8
    rw [r7, r6 1 (by decide), r6 2 (by decide), q4 1 (by decide), q4 2 (by decide), ev 11 (by decide), ev 8 (by decide), ev 9 (by decide)]
    exact ⟨k2, k1, k11, k8, k9⟩
  · rw [v7', v6]; exact fin

theorem ggx_body3 (E : Env) : Body (ggx E) E 0x28b 0x451 6 7 [(7, 20), (12, 32), (10, 4)] [0, 3, 6, 7, 10, 12] (fun s => s.r 2 = 3 ∧ s.r 1 = 20 ∧ lane 32 (s.v 11) 0 = 0x77800000#32 ∧ (∀ i < 16, lane 8 (s.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (s.v 9) i = 0#8) (fun m r => gval E (soft E) (fun x y => E.mul32 y x) 3 m (r 7) (r 12) (r 10)) := by
  intro s hp ⟨k2, k1, k11, k8, k9⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggx_c E s k11 hp
  obtain ⟨t1, g1, p1, r1, v1, m1⟩ := ggx_w E t0 p0
  obtain ⟨t2a, g2a, p2a, r2a, m2a, v2a, a2a, b2a⟩ := ggx_n1 E t1 (by rw [p1, r0 2 (by decide), k2]; rfl)
  obtain ⟨t2, g2b, p2, r2b, m2b, v2b, a2⟩ := ggx_n2 E t2a (by rw [v2a 8 (by decide), v1, v0 8 (by decide)]; exact k8) p2a
  have g2 := g2a.trans g2b; have r2 := r2b.trans r2a; have m2 := m2b.trans m2a
  have v2 : ∀ q ∈ [5, 7, 8, 9, 11], t2.v q = t1.v q := fun q hq => (v2b q hq).trans (v2a q hq)
  have e : s.r 7 + s.r 1 + 0xfffffffffffffff0 = s.r 7 + 4 := by rw [k1]; bv_omega
  have A := nibs 0 0#8 (by simp) s.mem (s.r 7 + 4) (lane 8 (t2.v 0)) (lane 8 (t2.v 10)) fun i hi => by
    have a := a2 i hi
    rw [a2a i hi, b2a i hi, v2a 9 (by decide), v1, v0 9 (by decide), k9 i hi, m1, m0, r1, r0 7 (by decide), r0 1 (by decide), e] at a
    exact a
  obtain ⟨t3, g3, p3, r3', m3, v3, a3, b3⟩ := ggx_m E t2 ((w4 0) s.mem (s.r 7 + 4)) A p2
  have v7 : lane 32 (t3.v 7) 0 = lane 32 (s.v 7) 0 := by rw [v3 7 (by decide), v2 7 (by decide), v1, v0 7 (by decide)]
  have d3 : lane 32 (t3.v 5) 0 = soft E (ld s.mem (s.r 7) 2) := by rw [v3 5 (by decide), v2 5 (by decide), v1]; exact a0
  rw [m2, m1, m0, r2, r1, r0 12 (by decide)] at a3
  rw [m2, m1, m0, r2, r1, r0 10 (by decide)] at b3
  obtain ⟨u1, h1, q1, x1, n1, y1, c1, d1⟩ := ggx_t1 E t3 (by rw [p3, r2, r1, r0 2 (by decide), k2]; rfl)
  obtain ⟨u2, h2, q2, x2, n2, y2, z2, d2⟩ := ggx_t2 E u1 d1 q1
  obtain ⟨u3, h3, q3, x3, n3, y3, d3'⟩ := ggx_t3 E u2 q2
  have y3' : ∀ q ∈ [6, 7, 8, 9, 11], u3.v q = t3.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [y3 q (by simp [hq]), y2 q (by simp [hq]), y1 q (by simp [hq])]
  obtain ⟨u4, h4, q4, x4, n4, y4, d4⟩ := ggx_d E u3 (by rw [y3' 11 (by decide), v3 11 (by decide), v2 11 (by decide), v1, v0 11 (by decide)]; exact k11) q3
  obtain ⟨t4, h5, p4, x5, n5, y5, d5⟩ := ggx_tz E u4 q4
  have g4 := (((h1.trans h2).trans h3).trans h4).trans h5
  have r3 : ∀ q, q ∉ [0] → u3.r q = t3.r q := fun q hq => by rw [x3 q hq, x2, x1 q hq]
  have r4 : ∀ q, q ∉ [0, 3] → t4.r q = t3.r q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [x5, x4 q (by simp [hq]), r3 q (by simp [hq])]
  have m3' : u3.mem = t3.mem := (n3.trans n2).trans n1
  have m4 : t4.mem = t3.mem := (n5.trans n4).trans m3'
  have v4 : ∀ q ∈ [8, 9, 11], t4.v q = t3.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [y5 q (by simp [hq]), y4 q (by simp; omega), y3' q (by simp; omega)]
  have em := ((m3.trans m2).trans m1).trans m0
  have zero : ∀ x, lane 32 (psad x (u2.v 2)) 0 = lane 32 (psad x 0) 0 ∧ lane 32 (psad x (u2.v 2)) 2 = lane 32 (psad x 0) 2 := fun x => by
    have b : ∀ i < 16, lane 8 (u2.v 2) i = 0#8 := fun i hi => low_const (n := 4) _ 0#8 z2 hi
    constructor <;> rw [psad, psad]
    · rw [show (0 : Nat) = 2 * 0 + 0 from rfl, lane_32_64 _ 0 0 (by omega) (by omega), lane_32_64 _ 0 0 (by omega) (by omega)]
      simp only [nsum, Nat.mul_zero, Nat.zero_add, lane_zero]
      rw [b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), b 4 (by omega), b 5 (by omega), b 6 (by omega), b 7 (by omega)]; rfl
    · rw [show (2 : Nat) = 2 * 1 + 0 from rfl, lane_32_64 _ 1 0 (by omega) (by omega), lane_32_64 _ 1 0 (by omega) (by omega)]
      simp only [nsum, Nat.mul_one, Nat.reduceAdd, lane_zero]
      rw [b 8 (by omega), b 9 (by omega), b 10 (by omega), b 11 (by omega), b 12 (by omega), b 13 (by omega), b 14 (by omega), b 15 (by omega)]; rfl
  have V := usum (fun j => s.mem (s.r 12 + BitVec.ofNat 64 j)) (u2.v 0) (u2.v 1) (fun j hj => by
    rw [(d2 j hj).1, n1, em, x1 12 (by decide), r3', r2, r1, r0 12 (by decide)]) fun j hj => by
    rw [(d2 j hj).2, n1, em, x1 12 (by decide), r3', r2, r1, r0 12 (by decide)]
  have fin : lane 32 (t4.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (gval E (soft E) (fun x y => E.mul32 y x) 3 s.mem (s.r 7) (s.r 12) (s.r 10)) := by
    rw [d5, y4 7 (by decide), y3' 7 (by decide), v7, y4 3 (by decide), y3 3 (by decide), y2 3 (by decide), c1, d4, y4 0 (by decide), d3', (zero _).1, (zero _).1, (zero _).2, (zero _).2, V,
      y4 6 (by decide), y3' 6 (by decide), a3, b3, d3, m3', em, r3 7 (by decide), r3', r2, r1, r0 7 (by decide)]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := ggx_z E t4 p4
  obtain ⟨t7, g7, p7, r7, v7', m7⟩ := ggx_st E t6 p6
  have q4 : ∀ q, q ∉ [0, 3] → t4.r q = s.r q := fun q hq => by rw [r4 q hq, r3', r2, r1, r0 q hq]
  have ev : ∀ q ∈ [8, 9, 11], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7', v6, v4 q (by simp [hq]), v3 q (by simp; omega), v2 q (by simp; omega), v1, v0 q (by simp; omega)]
  refine ⟨t7, ((((((g0.trans g1).trans g2).trans g3).trans g4).trans g6).trans g7), by rw [p7, c6.1, q4 6 (by decide)], by rw [r7, c6.1, q4 6 (by decide)], fun p hp => ?_, ⟨by rw [m7, m6, m4, m3, m2, m1, m0], fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2.1, q4 7 (by decide), q4 1 (by decide), k1]
    · rw [r7, c6.2.2.1, q4 12 (by decide)]
    · rw [r7, c6.2.2.2, q4 10 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 2 = 3 ∧ t7.r 1 = 20 ∧ lane 32 (t7.v 11) 0 = 0x77800000#32 ∧ (∀ i < 16, lane 8 (t7.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (t7.v 9) i = 0#8
    rw [r7, r6 1 (by decide), r6 2 (by decide), q4 1 (by decide), q4 2 (by decide), ev 11 (by decide), ev 8 (by decide), ev 9 (by decide)]
    exact ⟨k2, k1, k11, k8, k9⟩
  · rw [v7', v6]; exact fin

theorem ggx_body8 (E : Env) : Body (ggx E) E 0x28b 0x451 6 7 [(7, 34), (12, 32), (10, 4)] [0, 3, 6, 7, 10, 12] (fun s => s.r 2 = 8 ∧ s.r 1 = 34 ∧ lane 32 (s.v 11) 0 = 0x77800000#32) (fun m r => gval E (soft E) (fun x y => E.mul32 y x) 8 m (r 7) (r 12) (r 10)) := by
  intro s hp ⟨k2, k1, k11⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggx_c E s k11 hp
  obtain ⟨t1, g1, p1, r1, v1, m1⟩ := ggx_w E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggx_e E t1 (by rw [p1, r0 2 (by decide), k2]; rfl)
  have A := wholes s.mem (s.r 7 + 2) (lane 8 (t2.v 0)) (lane 8 (t2.v 10)) fun i hi => by
    have a := a2 i hi
    rw [m1, m0, r1, r0 7 (by decide)] at a
    exact a
  obtain ⟨t3, g3, p3, r3', m3, v3, a3, b3⟩ := ggx_m E t2 (w8 s.mem (s.r 7 + 2)) A p2
  have v7 : lane 32 (t3.v 7) 0 = lane 32 (s.v 7) 0 := by rw [v3 7 (by decide), v2 7 (by decide), v1, v0 7 (by decide)]
  have d3 : lane 32 (t3.v 5) 0 = soft E (ld s.mem (s.r 7) 2) := by rw [v3 5 (by decide), v2 5 (by decide), v1]; exact a0
  rw [m2, m1, m0, r2, r1, r0 12 (by decide)] at a3
  rw [m2, m1, m0, r2, r1, r0 10 (by decide)] at b3
  obtain ⟨t4, g4, p4, r4', m4, v4, a4⟩ := ggx_ta E t3 (by rw [p3, r2, r1, r0 2 (by decide), k2]; rfl)
  have r4 : ∀ q, q ∉ [0, 3] → t4.r q = t3.r q := fun q _ => by rw [r4']
  have fin : lane 32 (t4.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (gval E (soft E) (fun x y => E.mul32 y x) 8 s.mem (s.r 7) (s.r 12) (s.r 10)) := by
    rw [a4, v7, a3, b3, d3]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := ggx_z E t4 p4
  obtain ⟨t7, g7, p7, r7, v7', m7⟩ := ggx_st E t6 p6
  have q4 : ∀ q, q ∉ [0, 3] → t4.r q = s.r q := fun q hq => by rw [r4 q hq, r3', r2, r1, r0 q hq]
  have ev : ∀ q ∈ [8, 9, 11], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7', v6, v4 q (by simp [hq]), v3 q (by simp; omega), v2 q (by simp; omega), v1, v0 q (by simp; omega)]
  refine ⟨t7, ((((((g0.trans g1).trans g2).trans g3).trans g4).trans g6).trans g7), by rw [p7, c6.1, q4 6 (by decide)], by rw [r7, c6.1, q4 6 (by decide)], fun p hp => ?_, ⟨by rw [m7, m6, m4, m3, m2, m1, m0], fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2.1, q4 7 (by decide), q4 1 (by decide), k1]
    · rw [r7, c6.2.2.1, q4 12 (by decide)]
    · rw [r7, c6.2.2.2, q4 10 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 2 = 8 ∧ t7.r 1 = 34 ∧ lane 32 (t7.v 11) 0 = 0x77800000#32
    rw [r7, r6 1 (by decide), r6 2 (by decide), q4 1 (by decide), q4 2 (by decide), ev 11 (by decide)]
    exact ⟨k2, k1, k11⟩
  · rw [v7', v6]; exact fin

end Ki.Vec
