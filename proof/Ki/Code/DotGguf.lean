import Ki.Code.DotGgufSse
import Ki.Code.DotGgufAvx
/-! The loops of `dot` over the blocks of a GGUF file on x86-64: both ways, from the beginning to the end. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec


theorem ggx_i0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (ggx E) s t ∧ (t.pc = if wide (low (s.r 2)) = 2#64 then 0x7 else 0xc) ∧ (t.r 0 = 0) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (r 2)) = 2#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

theorem ggx_i1 (E : Env) (s : State) (hp : s.pc = 0x7) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0xc) ∧ (t.r 0 = 0x8080808#64) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

theorem ggx_i2 (E : Env) (s : State) (hp : s.pc = 0xc) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x17) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ k < 4, lane 32 (t.v 9) k = low (s.r 0)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick0]

theorem ggx_first (E : Env) (ty : Nat) (ht : ty = 2 ∨ ty = 3 ∨ ty = 8) (s : State) (h2 : s.r 2 = BitVec.ofNat 64 ty) (hp : s.pc = 0) : ∃ t, Go (ggx E) s t ∧ t.pc = 0x17 ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ t.mem = s.mem ∧ ∀ i < 16, lane 8 (t.v 9) i = if ty = 2 then 8#8 else 0#8 := by
  obtain ⟨t0, g0, p0, a0, r0, m0⟩ := ggx_i0 E s hp
  by_cases h : ty = 2
  · subst h
    obtain ⟨t1, g1, p1, a1, r1, m1⟩ := ggx_i1 E t0 (by rw [p0, h2]; rfl)
    obtain ⟨t2, g2, p2, r2, m2, a2⟩ := ggx_i2 E t1 p1
    exact ⟨t2, (g0.trans g1).trans g2, p2, fun q hq => by rw [r2, r1 q hq, r0 q hq], (m2.trans m1).trans m0, fun i hi => low_const (n := 4) _ 8#8 (fun k hk => by rw [a2 k hk, a1]; rfl) hi⟩
  · obtain ⟨t2, g2, p2, r2, m2, a2⟩ := ggx_i2 E t0 (by rw [p0, h2]; rcases ht with rfl | rfl | rfl <;> first | contradiction | rfl)
    exact ⟨t2, g0.trans g2, p2, fun q hq => by rw [r2, r0 q hq], m2.trans m0, fun i hi => by rw [ite_eq_right h]; exact low_const (n := 4) _ 0#8 (fun k hk => by rw [a2 k hk, a0]; rfl) hi⟩

theorem ggx_v0 (E : Env) (s : State) (hp : s.pc = 0x81) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x85) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [9], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = 0) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]

theorem ggx_v1 (E : Env) (s : State) (hp : s.pc = 0x85) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x93) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 9], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 8) i = 15#8) := by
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
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem ggx_v2 (E : Env) (s : State) (hp : s.pc = 0x93) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0xa1) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 16 (t.v 10) i = 1#16) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_16_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem ggx_v3 (E : Env) (s : State) (hp : s.pc = 0xa1) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0xb0) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 10], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 9) i = lane 8 (s.v 9) 0) ∧ (∀ i < 32, lane 8 (t.v 11) i = 1#8) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem ggx_v4 (E : Env) (s : State) (hp : s.pc = 0xb0) : ∃ t, Go (ggx E) s t ∧ (t.pc = if s.r 6 = 0 then 0x259 else 0xb9) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem ggx_v5 (E : Env) (s : State) (hp : s.pc = 0xb9) : ∃ t, Go (ggx E) s t ∧ (t.pc = if wide (low (s.r 2)) = 8#64 then 0x144 else 0xc2) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem ggx_v6 (E : Env) (s : State) (hp : s.pc = 0xc2) : ∃ t, Go (ggx E) s t ∧ (t.pc = if wide (low (s.r 2)) = 3#64 then 0x1b4 else 0xcb) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (r 2)) = 3#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_v7 (E : Env) (s : State) (hp : s.pc = 0x13f) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x259) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_v8 (E : Env) (s : State) (hp : s.pc = 0x1af) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x259) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

theorem ggx_v9 (E : Env) (s : State) (hp : s.pc = 0x259) : ∃ t, Go (ggx E) s t ∧ (t.pc = 1109) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

theorem ggx_u0 (E : Env) (s : State) (hp : s.pc = 0x265) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x268) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [9], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = 0) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]

theorem ggx_u1 (E : Env) (s : State) (hp : s.pc = 0x268) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x278) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 8) i = 15#8) := by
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
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    rw [low_const (n := 4) _ 15#8 (by intro k hk; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick0]; rfl) hi]

theorem ggx_u2 (E : Env) (s : State) (hp : s.pc = 0x278) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x282) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (lane 32 (t.v 11) 0 = 0x77800000#32) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl

theorem ggx_u3 (E : Env) (s : State) (hp : s.pc = 0x451) : ∃ t, Go (ggx E) s t ∧ (t.pc = 1109) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

theorem ggx_with (E : Env) (ty : Nat) (s : State) (ht : ty = 2 ∨ ty = 3 ∨ ty = 8) (h2 : s.r 2 = BitVec.ofNat 64 ty) (h1 : s.r 1 = gsize ty) (h9 : ∀ i < 16, lane 8 (s.v 9) i = if ty = 2 then 8#8 else 0#8) (hp : s.pc = 0x81) :
    ∃ t, Go (ggx E) s t ∧ t.pc = 1109 ∧ t.r 0 = wide (blocks E.add32 0 (fun k => gval E E.htof (fun x y => E.mul32 y x) ty s.mem (s.r 7 + BitVec.ofNat 64 k * gsize ty) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4)) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 6, 7, 10, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggx_v0 E s hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := ggx_v1 E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggx_v2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3, b3⟩ := ggx_v3 E t2 p2
  obtain ⟨u, g4, p4, r4, m4, v4⟩ := ggx_v4 E t3 p3
  have g := (((g0.trans g1).trans g2).trans g3).trans g4
  have r : ∀ q, q ∉ [0] → u.r q = s.r q := fun q hq => by rw [r4, r3, r2 q hq, r1 q hq, r0]
  have m : u.mem = s.mem := by rw [m4, m3, m2, m1, m0]
  have k7 : lane 32 (u.v 7) 0 = 0 := by rw [v4, v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), a0]
  have k8 : ∀ i < 32, lane 8 (u.v 8) i = 15#8 := by rw [v4, v3 8 (by decide), v2 8 (by decide)]; exact a1
  have k10 : ∀ i < 16, lane 16 (u.v 10) i = 1#16 := by rw [v4, v3 10 (by decide)]; exact a2
  have k11 : ∀ i < 32, lane 8 (u.v 11) i = 1#8 := by rw [v4]; exact b3
  have k9 : ∀ i < 32, lane 8 (u.v 9) i = if ty = 2 then 8#8 else 0#8 := fun i hi => by rw [v4, a3 i hi, v2 9 (by decide), v1 9 (by decide), v0 9 (by decide)]; exact h9 0 (by omega)
  have p4 : u.pc = if u.r 6 = 0 then 601 else 0xb9 := by rw [p4, r4]
  have done : ∀ w, Go (ggx E) u w → w.pc = 601 → Same [0, 6, 7, 10, 12] u w → lane 32 (w.v 7) 0 = blocks E.add32 0 (fun k => gval E E.htof (fun x y => E.mul32 y x) ty u.mem (u.r 7 + BitVec.ofNat 64 k * gsize ty) (u.r 12 + BitVec.ofNat 64 k * 32) (u.r 10 + BitVec.ofNat 64 k * 4)) (u.r 6).toNat →
      ∃ t, Go (ggx E) s t ∧ t.pc = 1109 ∧ t.r 0 = wide (blocks E.add32 0 (fun k => gval E E.htof (fun x y => E.mul32 y x) ty s.mem (s.r 7 + BitVec.ofNat 64 k * gsize ty) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4)) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 6, 7, 10, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := ggx_v9 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, ?_, by rw [mz, kw.mem, m], fun q hq => ?_⟩
    · rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [rz q (by simp [hq]), kw.r q (by simp [hq]), r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p4, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · rw [ite_eq_right h] at p4
    obtain ⟨u5, g5, p5, r5, m5, v5⟩ := ggx_v5 E u p4
    have e2 : u.r 2 = BitVec.ofNat 64 ty := by rw [r 2 (by decide), h2]
    have e1 : u.r 1 = gsize ty := by rw [r 1 (by decide), h1]
    have e6 : u5.r 6 ≠ 0 := by rw [r5]; exact h
    rcases ht with rfl | rfl | rfl
    · obtain ⟨u6, g6, p6, r6, m6, v6⟩ := ggx_v6 E u5 (by rw [p5, e2]; rfl)
      have g5 := g5.trans g6; have R5 := r5; have r5 := r6.trans r5; have m5 := m6.trans m5; have v5 := v6.trans v5
      have e6 : u6.r 6 ≠ 0 := by rw [r5]; exact h
      have pw : u6.pc = 0xcb := by rw [p6, R5, e2]; rfl
      obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggv_body2 E) (fun m r r' h => by
      have a := h (7, 18) (by simp); have b := h (12, 32) (by simp); have d := h (10, 4) (by simp)
      simp only at a b d
      rw [a, b, d]) (by decide) u6 (by rw [pw, ite_eq_right e6]) ⟨by rw [r5, e1]; rfl, by rw [v5]; exact k8, by rw [v5]; exact k9, by rw [v5]; exact k10, by rw [v5]; exact k11⟩
      have same : Same [0, 6, 7, 10, 12] u w := ⟨k2.mem.trans m5, fun q hq => (k2.r q hq).trans (by rw [r5])⟩
      rw [v5, k7, m5, r5] at z2
      have fin : lane 32 (w.v 7) 0 = blocks E.add32 0 (fun k => gval E E.htof (fun x y => E.mul32 y x) 2 u.mem (u.r 7 + BitVec.ofNat 64 k * gsize 2) (u.r 12 + BitVec.ofNat 64 k * 32) (u.r 10 + BitVec.ofNat 64 k * 4)) (u.r 6).toNat := z2
      obtain ⟨w', gw, pw', rw', mw, vw⟩ := ggx_v7 E w p2
      exact done w' ((g5.trans g2).trans gw) pw' ⟨mw.trans same.mem, fun q hq => by rw [rw', same.r q hq]⟩ (by rw [vw]; exact fin)
    · obtain ⟨u6, g6, p6, r6, m6, v6⟩ := ggx_v6 E u5 (by rw [p5, e2]; rfl)
      have g5 := g5.trans g6; have R5 := r5; have r5 := r6.trans r5; have m5 := m6.trans m5; have v5 := v6.trans v5
      have e6 : u6.r 6 ≠ 0 := by rw [r5]; exact h
      have pw : u6.pc = 0x1b4 := by rw [p6, R5, e2]; rfl
      obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggv_body3 E) (fun m r r' h => by
      have a := h (7, 20) (by simp); have b := h (12, 32) (by simp); have d := h (10, 4) (by simp)
      simp only at a b d
      rw [a, b, d]) (by decide) u6 (by rw [pw, ite_eq_right e6]) ⟨by rw [r5, e1]; rfl, by rw [v5]; exact k8, by rw [v5]; exact k10, by rw [v5]; exact k11⟩
      have same : Same [0, 6, 7, 10, 12] u w := ⟨k2.mem.trans m5, fun q hq => (k2.r q hq).trans (by rw [r5])⟩
      rw [v5, k7, m5, r5] at z2
      have fin : lane 32 (w.v 7) 0 = blocks E.add32 0 (fun k => gval E E.htof (fun x y => E.mul32 y x) 3 u.mem (u.r 7 + BitVec.ofNat 64 k * gsize 3) (u.r 12 + BitVec.ofNat 64 k * 32) (u.r 10 + BitVec.ofNat 64 k * 4)) (u.r 6).toNat := z2
      exact done w (g5.trans g2) p2 same fin
    · have pw : u5.pc = 0x144 := by rw [p5, e2]; rfl
      obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggv_body8 E) (fun m r r' h => by
      have a := h (7, 34) (by simp); have b := h (12, 32) (by simp); have d := h (10, 4) (by simp)
      simp only at a b d
      rw [a, b, d]) (by decide) u5 (by rw [pw, ite_eq_right e6]) (by rw [r5, e1]; rfl)
      have same : Same [0, 6, 7, 10, 12] u w := ⟨k2.mem.trans m5, fun q hq => (k2.r q hq).trans (by rw [r5])⟩
      rw [v5, k7, m5, r5] at z2
      have fin : lane 32 (w.v 7) 0 = blocks E.add32 0 (fun k => gval E E.htof (fun x y => E.mul32 y x) 8 u.mem (u.r 7 + BitVec.ofNat 64 k * gsize 8) (u.r 12 + BitVec.ofNat 64 k * 32) (u.r 10 + BitVec.ofNat 64 k * 4)) (u.r 6).toNat := z2
      obtain ⟨w', gw, pw', rw', mw, vw⟩ := ggx_v8 E w p2
      exact done w' ((g5.trans g2).trans gw) pw' ⟨mw.trans same.mem, fun q hq => by rw [rw', same.r q hq]⟩ (by rw [vw]; exact fin)

theorem ggx_without (E : Env) (ty : Nat) (s : State) (ht : ty = 2 ∨ ty = 3 ∨ ty = 8) (h2 : s.r 2 = BitVec.ofNat 64 ty) (h1 : s.r 1 = gsize ty) (h9 : ∀ i < 16, lane 8 (s.v 9) i = if ty = 2 then 8#8 else 0#8) (hp : s.pc = 0x265) :
    ∃ t, Go (ggx E) s t ∧ t.pc = 1109 ∧ t.r 0 = wide (blocks E.add32 0 (fun k => gval E (soft E) (fun x y => E.mul32 y x) ty s.mem (s.r 7 + BitVec.ofNat 64 k * gsize ty) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4)) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 3, 6, 7, 10, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggx_u0 E s hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := ggx_u1 E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggx_u2 E t1 p1
  obtain ⟨u, g3, p3, r3, v3, m3⟩ := ggx_st E t2 p2
  have g := ((g0.trans g1).trans g2).trans g3
  have r : ∀ q, q ∉ [0] → u.r q = s.r q := fun q hq => by rw [r3, r2 q hq, r1 q hq, r0]
  have m : u.mem = s.mem := by rw [m3, m2, m1, m0]
  have k7 : lane 32 (u.v 7) 0 = 0 := by rw [v3, v2 7 (by decide), v1 7 (by decide), a0]
  have k8 : ∀ i < 16, lane 8 (u.v 8) i = 15#8 := by rw [v3, v2 8 (by decide)]; exact a1
  have k9 : ∀ i < 16, lane 8 (u.v 9) i = if ty = 2 then 8#8 else 0#8 := by rw [v3, v2 9 (by decide), v1 9 (by decide), v0 9 (by decide)]; exact h9
  have k11 : lane 32 (u.v 11) 0 = 0x77800000#32 := by rw [v3]; exact a2
  have e2 : u.r 2 = BitVec.ofNat 64 ty := by rw [r 2 (by decide), h2]
  have e1 : u.r 1 = gsize ty := by rw [r 1 (by decide), h1]
  have all : ∃ w, Go (ggx E) u w ∧ w.pc = 0x451 ∧ Same [0, 3, 6, 7, 10, 12] u w ∧ lane 32 (w.v 7) 0 = blocks E.add32 0 (fun k => gval E (soft E) (fun x y => E.mul32 y x) ty u.mem (u.r 7 + BitVec.ofNat 64 k * gsize ty) (u.r 12 + BitVec.ofNat 64 k * 32) (u.r 10 + BitVec.ofNat 64 k * 4)) (u.r 6).toNat := by
    rcases ht with rfl | rfl | rfl
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggx_body2 E) (fun m r r' h => by
      have a := h (7, 18) (by simp); have b := h (12, 32) (by simp); have d := h (10, 4) (by simp)
      simp only at a b d
      rw [a, b, d]) (by decide) u (by rw [p3, r3]) ⟨by rw [e2]; rfl, by rw [e1]; rfl, k11, k8, k9⟩
      rw [k7] at z2
      exact ⟨w, g2, p2, k2, z2⟩
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggx_body3 E) (fun m r r' h => by
      have a := h (7, 20) (by simp); have b := h (12, 32) (by simp); have d := h (10, 4) (by simp)
      simp only at a b d
      rw [a, b, d]) (by decide) u (by rw [p3, r3]) ⟨by rw [e2]; rfl, by rw [e1]; rfl, k11, k8, k9⟩
      rw [k7] at z2
      exact ⟨w, g2, p2, k2, z2⟩
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggx_body8 E) (fun m r r' h => by
      have a := h (7, 34) (by simp); have b := h (12, 32) (by simp); have d := h (10, 4) (by simp)
      simp only at a b d
      rw [a, b, d]) (by decide) u (by rw [p3, r3]) ⟨by rw [e2]; rfl, by rw [e1]; rfl, k11⟩
      rw [k7] at z2
      exact ⟨w, g2, p2, k2, z2⟩
  obtain ⟨w, gw, pw, kw, zw⟩ := all
  obtain ⟨z, gz, pz, xz, rz, mz⟩ := ggx_u3 E w pw
  refine ⟨z, (g.trans gw).trans gz, pz, ?_, by rw [mz, kw.mem, m], fun q hq => ?_⟩
  · rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [rz q (by simp [hq]), kw.r q (by simp [hq]), r q (by simp [hq])]

/-- The loop of `dot` over the blocks of a GGUF file on x86-64, wherever it is run from: rdi holds where the first block is, r12 where the numbers of b are, r10 their scales,
rsi how many blocks there are, rdx the type (2 Q4_0, 3 Q4_1, 8 Q8_0) and rcx the size of its blocks. It comes to its end; rax is `dotg` of them, whatever the operations on numbers
with a point give and whatever `cpuid` answers: with AVX2 the instruction makes 32 bits of 16 (`htof`), without it a multiplication does (`soft`). Of the memory only the 4 bytes at
0x7ffffc may have changed (none of the numbers lies there), of the registers those of the list and the vectors. -/
theorem dot_gguf_x86 (E : Env) (ty : Nat) (ht : ty = 2 ∨ ty = 3 ∨ ty = 8) (s : State) (hp : s.pc = 0) (h2 : s.r 2 = BitVec.ofNat 64 ty) (h1 : s.r 1 = gsize ty)
    (ha : ∀ k < (s.r 6).toNat, ∀ i < (gsize ty).toNat, 4 ≤ (s.r 7 + BitVec.ofNat 64 k * gsize ty + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ k < (s.r 6).toNat, ∀ i < 32, 4 ≤ (s.r 12 + BitVec.ofNat 64 k * 32 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsb : ∀ k < (s.r 6).toNat, ∀ i < 4, 4 ≤ (s.r 10 + BitVec.ofNat 64 k * 4 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t cvt, (cvt = E.htof ∨ cvt = soft E) ∧ Go (ggx E) s t ∧ t.pc = 1109 ∧ t.r 0 = wide (dotg E cvt (fun x y => E.mul32 y x) ty s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, a0⟩ := ggx_first E ty ht s h2 hp
  obtain ⟨t, g1, c, vt, mt, rt⟩ := ggx_begins E t0 p0
  have r : ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun q hq => (rt q hq).trans (r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq]))
  rw [m0] at mt
  have same : ∀ cvt, blocks E.add32 0 (fun k => gval E cvt (fun x y => E.mul32 y x) ty t.mem (t.r 7 + BitVec.ofNat 64 k * gsize ty) (t.r 12 + BitVec.ofNat 64 k * 32) (t.r 10 + BitVec.ofNat 64 k * 4)) (t.r 6).toNat =
      dotg E cvt (fun x y => E.mul32 y x) ty s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat := fun cvt => by
    rw [r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
    exact blocks_congr fun k hk => gval_congr E cvt _ ty (fun i hi => mt _ (ha k hk i hi)) (fun i hi => mt _ (hb k hk i hi)) fun i hi => mt _ (hsb k hk i hi)
  have h9 : ∀ i < 16, lane 8 (t.v 9) i = if ty = 2 then 8#8 else 0#8 := by rw [vt]; exact a0
  have e2 : t.r 2 = BitVec.ofNat 64 ty := (r 2 (by decide)).trans h2
  have e1 : t.r 1 = gsize ty := (r 1 (by decide)).trans h1
  rcases c with c | c
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := ggx_with E ty t ht e2 e1 h9 c
    refine ⟨w, E.htof, .inl rfl, (g0.trans g1).trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rw' q (by simp [hq]), r q (by simp [hq])]
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := ggx_without E ty t ht e2 e1 h9 c
    refine ⟨w, soft E, .inr rfl, (g0.trans g1).trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rw' q (by simp [hq]), r q (by simp [hq])]

end Ki.Vec
