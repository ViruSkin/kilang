import Ki.Code.DotGgufTab
/-! The loops of `dot` over the blocks of a GGUF file on x86-64, the way with AVX2: what one turn does. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec


theorem ggv_a2 (E : Env) (s : State) (h8 : ∀ i < 32, lane 8 (s.v 8) i = 15#8) (hp : s.pc = 0xcb) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0xe6) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i)) ∧ (∀ i < 32, lane 8 (t.v 0) i = if i < 16 then s.mem (s.r 7 + 2 + BitVec.ofNat 64 i) &&& 15#8 else s.mem (s.r 7 + 2 + BitVec.ofNat 64 (i - 16)) >>> 4) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp only at h8
    by_cases h : i < 16
    · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h, h8 i hi]
    · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h, h8 i hi, shifted]

theorem ggv_a3 (E : Env) (s : State) (h8 : ∀ i < 32, lane 8 (s.v 8) i = 15#8) (hp : s.pc = 0x1b4) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x1cf) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i)) ∧ (∀ i < 32, lane 8 (t.v 0) i = if i < 16 then s.mem (s.r 7 + 4 + BitVec.ofNat 64 i) &&& 15#8 else s.mem (s.r 7 + 4 + BitVec.ofNat 64 (i - 16)) >>> 4) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp only at h8
    by_cases h : i < 16
    · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h, h8 i hi]
    · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h, h8 i hi, shifted]

theorem ggv_b2 (E : Env) (s : State) (h10 : ∀ i < 16, lane 16 (s.v 10) i = 1#16) (hp : s.pc = 0xe6) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0xf9) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ k < 8, lane 32 (t.v 0) k = (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 0) (2 * (2 * k))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k))).toInt + ((lane 8 (s.v 0) (2 * (2 * k) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k) + 1)).toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 9) (2 * (2 * k))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k))).toInt + ((lane 8 (s.v 9) (2 * (2 * k) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k) + 1)).toInt)))).signExtend 32 + (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 0) (2 * (2 * k + 1))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1))).toInt + ((lane 8 (s.v 0) (2 * (2 * k + 1) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1) + 1)).toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 9) (2 * (2 * k + 1))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1))).toInt + ((lane 8 (s.v 9) (2 * (2 * k + 1) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1) + 1)).toInt)))).signExtend 32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp only at h10
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, madd, maddub, h10, one_mul16]

theorem ggv_b3 (E : Env) (s : State) (h10 : ∀ i < 16, lane 16 (s.v 10) i = 1#16) (hp : s.pc = 0x1cf) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x1e3) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ k < 8, lane 32 (t.v 0) k = (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 0) (2 * (2 * k))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k))).toInt + ((lane 8 (s.v 0) (2 * (2 * k) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k) + 1)).toInt)))).signExtend 32 + (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 0) (2 * (2 * k + 1))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1))).toInt + ((lane 8 (s.v 0) (2 * (2 * k + 1) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1) + 1)).toInt)))).signExtend 32) ∧ (∀ k < 8, lane 32 (t.v 3) k = (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 11) (2 * (2 * k))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k))).toInt + ((lane 8 (s.v 11) (2 * (2 * k) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k) + 1)).toInt)))).signExtend 32 + (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 11) (2 * (2 * k + 1))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1))).toInt + ((lane 8 (s.v 11) (2 * (2 * k + 1) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1) + 1)).toInt)))).signExtend 32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp only at h10
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, madd, maddub, h10, one_mul16]
  · intro k hk
    simp only at h10
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, madd, maddub, h10, one_mul16]

theorem ggv_b8 (E : Env) (s : State) (hp : s.pc = 0x144) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x169) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ k < 8, lane 32 (t.v 0) k = quad (fun t => (w8 s.mem (s.r 7 + 2) (t) * w8 s.mem (s.r 12) (t))) k + quad (fun t => (w8 s.mem (s.r 7 + 2) (t) * w8 s.mem (s.r 12) (t))) (8 + k)) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, sext_sext]
    have e : r 7 + 0x12 = r 7 + 2 + 16 := by bv_omega
    rw [e]
    simp only [quad, w8, BitVec.ofNat_add, BitVec.add_assoc, Nat.mul_add, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc]
    try rfl

theorem ggv_h2 (E : Env) (s : State) (hp : s.pc = 0xf9) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x115) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (s.v 0) 0 + lane 32 (s.v 0) (0 + 4)) + (lane 32 (s.v 0) 1 + lane 32 (s.v 0) (1 + 4)) + (lane 32 (s.v 0) 2 + lane 32 (s.v 0) (2 + 4)) + (lane 32 (s.v 0) 3 + lane 32 (s.v 0) (3 + 4))) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    ac_rfl

theorem ggv_h8 (E : Env) (s : State) (hp : s.pc = 0x169) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x185) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (s.v 0) 0 + lane 32 (s.v 0) (0 + 4)) + (lane 32 (s.v 0) 1 + lane 32 (s.v 0) (1 + 4)) + (lane 32 (s.v 0) 2 + lane 32 (s.v 0) (2 + 4)) + (lane 32 (s.v 0) 3 + lane 32 (s.v 0) (3 + 4))) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    ac_rfl

theorem ggv_h3 (E : Env) (s : State) (hp : s.pc = 0x1e3) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x1ff) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (s.v 0) 0 + lane 32 (s.v 0) (0 + 4)) + (lane 32 (s.v 0) 1 + lane 32 (s.v 0) (1 + 4)) + (lane 32 (s.v 0) 2 + lane 32 (s.v 0) (2 + 4)) + (lane 32 (s.v 0) 3 + lane 32 (s.v 0) (3 + 4))) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    ac_rfl

theorem ggv_h3b (E : Env) (s : State) (hp : s.pc = 0x1ff) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x21b) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = (lane 32 (s.v 3) 0 + lane 32 (s.v 3) (0 + 4)) + (lane 32 (s.v 3) 1 + lane 32 (s.v 3) (1 + 4)) + (lane 32 (s.v 3) 2 + lane 32 (s.v 3) (2 + 4)) + (lane 32 (s.v 3) 3 + lane 32 (s.v 3) (3 + 4))) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    ac_rfl

theorem ggv_e2 (E : Env) (s : State) (hp : s.pc = 0x115) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x12f) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.itof (lane 32 (s.v 0) 0)) (E.mul32 (E.htof (ld s.mem (s.r 7) 2)) (ld s.mem (s.r 10) 4)))) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · have e := lane_16_ld m (r 7) 0 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] at e
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]

theorem ggv_e8 (E : Env) (s : State) (hp : s.pc = 0x185) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x19f) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.itof (lane 32 (s.v 0) 0)) (E.mul32 (E.htof (ld s.mem (s.r 7) 2)) (ld s.mem (s.r 10) 4)))) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · have e := lane_16_ld m (r 7) 0 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] at e
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]

theorem ggv_e3a (E : Env) (s : State) (hp : s.pc = 0x21b) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x230) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.mul32 (E.itof (lane 32 (s.v 0) 0)) (E.htof (ld s.mem (s.r 7) 2))) ∧ (lane 32 (t.v 3) 0 = E.itof (lane 32 (s.v 3) 0)) ∧ (lane 32 (t.v 5) 1 = E.htof (ld s.mem (s.r 7 + 2) 2)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · have e := lane_16_ld m (r 7) 0 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] at e
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · have e : lane 16 (mk 32 1 fun _ => ld m (r 7) 4) 1 = ld m (r 7 + 2) 2 := lane_16_ld m (r 7) 1 (by decide)
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]

theorem ggv_e3b (E : Env) (s : State) (hp : s.pc = 0x230) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x245) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (lane 32 (s.v 0) 0) (E.mul32 (lane 32 (s.v 5) (0 / 2 * 2 + 1)) (lane 32 (s.v 3) 0))) (ld s.mem (s.r 10) 4))) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggv_e3 (E : Env) (s : State) (hp : s.pc = 0x21b) : ∃ t, Go (ggx E) s t ∧ t.pc = 0x245 ∧ t.r = s.r ∧ t.mem = s.mem ∧ (∀ q ∈ [8, 9, 10, 11], t.v q = s.v q) ∧ lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (E.mul32 (E.itof (lane 32 (s.v 0) 0)) (E.htof (ld s.mem (s.r 7) 2))) (E.mul32 (E.htof (ld s.mem (s.r 7 + 2) 2)) (E.itof (lane 32 (s.v 3) 0)))) (ld s.mem (s.r 10) 4)) := by
  obtain ⟨t1, g1, p1, r1, m1, v1, a1, b1, c1⟩ := ggv_e3a E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggv_e3b E t1 p1
  exact ⟨t2, g1.trans g2, p2, r2.trans r1, m2.trans m1, fun q hq => (v2 q hq).trans (v1 q (List.mem_cons_of_mem _ hq)), by rw [a2, a1, b1, show 0 / 2 * 2 + 1 = 1 from rfl, c1, v1 7 (by decide), m1, r1]⟩

theorem ggv_z2 (E : Env) (s : State) (hp : s.pc = 0x12f) : ∃ t, Go (ggx E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x13f else 0xcb) ∧ (t.r 6 = s.r 6 - 1 ∧ t.r 7 = s.r 7 + s.r 1 ∧ t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4) ∧ (∀ q, q ∉ [6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 - 1 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggv_body2 (E : Env) : Body (ggx E) E 0xcb 0x13f 6 7 [(7, 18), (12, 32), (10, 4)] [0, 6, 7, 10, 12] (fun s => s.r 1 = 18 ∧ (∀ i < 32, lane 8 (s.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (s.v 9) i = 8#8) ∧ (∀ i < 16, lane 16 (s.v 10) i = 1#16) ∧ ∀ i < 32, lane 8 (s.v 11) i = 1#8) (fun m r => gval E E.htof (fun x y => E.mul32 y x) 2 m (r 7) (r 12) (r 10)) := by
  intro s hp ⟨k1, k8, k9, k10, k11⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, b0, a0⟩ := ggv_a2 E s k8 hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := ggv_b2 E t0 (by rw [v0 10 (by decide)]; exact k10) p0
  have n : ∀ i < 32, (lane 8 (t0.v 0) i).toNat ≤ 15 := fun i hi => by rw [a0 i hi]; split; exact le15_low _; exact le15_high _
  have b : ∀ i < 32, (lane 8 (t0.v 1) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by rw [b0 i hi]; rfl
  have wq : ∀ i < 32, (lane 8 (t0.v 0) i).setWidth 32 - 8#32 = (w4 8) s.mem (s.r 7 + 2) i := fun i hi => by rw [a0 i hi]; rfl
  have h9 : ∀ i < 32, lane 8 (t0.v 9) i = 8#8 := by rw [v0 9 (by decide)]; exact k9
  have q : ∀ j < 16, (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (t0.v 0) (2 * (j))).toNat : Int) * (lane 8 (t0.v 1) (2 * (j))).toInt + ((lane 8 (t0.v 0) (2 * (j) + 1)).toNat : Int) * (lane 8 (t0.v 1) (2 * (j) + 1)).toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (t0.v 9) (2 * (j))).toNat : Int) * (lane 8 (t0.v 1) (2 * (j))).toInt + ((lane 8 (t0.v 9) (2 * (j) + 1)).toNat : Int) * (lane 8 (t0.v 1) (2 * (j) + 1)).toInt)))).signExtend 32 = quad (fun t => (w4 8) s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t) j := fun j hj => by
    rw [h9 _ (by omega), h9 _ (by omega), pair _ _ _ _ _ (n _ (by omega)) (n _ (by omega)) (by decide), show (8#8).setWidth 32 = 8#32 from rfl, wq _ (by omega), wq _ (by omega), b _ (by omega), b _ (by omega)]
    rfl
  have a1 : ∀ k < 8, lane 32 (t1.v 0) k = quad (fun t => (w4 8) s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t) (2 * k) + quad (fun t => (w4 8) s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t) (2 * k + 1) := fun k hk => by rw [a1 k hk, q _ (by omega), q _ (by omega)]
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggv_h2 E t1 p1
  have g2 := (g0.trans g1).trans g2; have er := (r2.trans r1).trans r0; have em := (m2.trans m1).trans m0
  have vk : ∀ q ∈ [7, 8, 9, 10, 11], t2.v q = s.v q := fun q hq => ((v2 q hq).trans (v1 q hq)).trans (v0 q hq)
  have S0 : lane 32 (t2.v 0) 0 = isum (fun t => (w4 8) s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t) 32 := by rw [a2, a1 0 (by omega), a1 1 (by omega), a1 2 (by omega), a1 3 (by omega), a1 (0 + 4) (by omega), a1 (1 + 4) (by omega), a1 (2 + 4) (by omega), a1 (3 + 4) (by omega)]; exact sum16 (fun t => (w4 8) s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t)
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := ggv_e2 E t2 p2
  obtain ⟨t4, g4, p4, c4, r4, m4, v4⟩ := ggv_z2 E t3 p3
  have e3 := r3.trans er
  rw [e3] at p4 c4
  refine ⟨t4, (g2.trans g3).trans g4, p4, c4.1, fun p hp => ?_, ⟨(m4.trans m3).trans em, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [c4.2.1, k1]
    · exact c4.2.2.1
    · exact c4.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), e3]
  · show t4.r 1 = 18 ∧ (∀ i < 32, lane 8 (t4.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (t4.v 9) i = 8#8) ∧ (∀ i < 16, lane 16 (t4.v 10) i = 1#16) ∧ ∀ i < 32, lane 8 (t4.v 11) i = 1#8
    rw [r4 1 (by decide), e3, v4, v3 8 (by decide), vk 8 (by decide), v3 9 (by decide), vk 9 (by decide), v3 10 (by decide), vk 10 (by decide), v3 11 (by decide), vk 11 (by decide)]
    exact ⟨k1, k8, k9, k10, k11⟩
  · rw [v4, a3, S0, vk 7 (by decide), er, em]; rfl

theorem ggv_z8 (E : Env) (s : State) (hp : s.pc = 0x19f) : ∃ t, Go (ggx E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x1af else 0x144) ∧ (t.r 6 = s.r 6 - 1 ∧ t.r 7 = s.r 7 + s.r 1 ∧ t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4) ∧ (∀ q, q ∉ [6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 - 1 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggv_body8 (E : Env) : Body (ggx E) E 0x144 0x1af 6 7 [(7, 34), (12, 32), (10, 4)] [0, 6, 7, 10, 12] (fun s => s.r 1 = 34) (fun m r => gval E E.htof (fun x y => E.mul32 y x) 8 m (r 7) (r 12) (r 10)) := by
  intro s hp k1
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := ggv_b8 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := ggv_h8 E t1 p1
  have g2 := g1.trans g2; have er := r2.trans r1; have em := m2.trans m1
  have vk : ∀ q ∈ [7, 8, 9, 10, 11], t2.v q = s.v q := fun q hq => (v2 q hq).trans (v1 q hq)
  have S0 : lane 32 (t2.v 0) 0 = isum (fun t => w8 s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t) 32 := by rw [a2, a1 0 (by omega), a1 1 (by omega), a1 2 (by omega), a1 3 (by omega), a1 (0 + 4) (by omega), a1 (1 + 4) (by omega), a1 (2 + 4) (by omega), a1 (3 + 4) (by omega)]; exact sum8 (fun t => w8 s.mem (s.r 7 + 2) t * w8 s.mem (s.r 12) t)
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := ggv_e8 E t2 p2
  obtain ⟨t4, g4, p4, c4, r4, m4, v4⟩ := ggv_z8 E t3 p3
  have e3 := r3.trans er
  rw [e3] at p4 c4
  refine ⟨t4, (g2.trans g3).trans g4, p4, c4.1, fun p hp => ?_, ⟨(m4.trans m3).trans em, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [c4.2.1, k1]
    · exact c4.2.2.1
    · exact c4.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), e3]
  · show t4.r 1 = 34
    rw [r4 1 (by decide), e3]
    exact k1
  · rw [v4, a3, S0, vk 7 (by decide), er, em]; rfl

theorem ggv_z3 (E : Env) (s : State) (hp : s.pc = 0x245) : ∃ t, Go (ggx E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x259 else 0x1b4) ∧ (t.r 6 = s.r 6 - 1 ∧ t.r 7 = s.r 7 + s.r 1 ∧ t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4) ∧ (∀ q, q ∉ [6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 - 1 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggv_body3 (E : Env) : Body (ggx E) E 0x1b4 0x259 6 7 [(7, 20), (12, 32), (10, 4)] [0, 6, 7, 10, 12] (fun s => s.r 1 = 20 ∧ (∀ i < 32, lane 8 (s.v 8) i = 15#8) ∧ (∀ i < 16, lane 16 (s.v 10) i = 1#16) ∧ ∀ i < 32, lane 8 (s.v 11) i = 1#8) (fun m r => gval E E.htof (fun x y => E.mul32 y x) 3 m (r 7) (r 12) (r 10)) := by
  intro s hp ⟨k1, k8, k10, k11⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, b0, a0⟩ := ggv_a3 E s k8 hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1, c1⟩ := ggv_b3 E t0 (by rw [v0 10 (by decide)]; exact k10) p0
  have n : ∀ i < 32, (lane 8 (t0.v 0) i).toNat ≤ 15 := fun i hi => by rw [a0 i hi]; split; exact le15_low _; exact le15_high _
  have b : ∀ i < 32, (lane 8 (t0.v 1) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by rw [b0 i hi]; rfl
  have wq : ∀ i < 32, (lane 8 (t0.v 0) i).setWidth 32 - 0#32 = (w4 0) s.mem (s.r 7 + 4) i := fun i hi => by rw [a0 i hi]; rfl
  have q : ∀ j < 16, (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (t0.v 0) (2 * (j))).toNat : Int) * (lane 8 (t0.v 1) (2 * (j))).toInt + ((lane 8 (t0.v 0) (2 * (j) + 1)).toNat : Int) * (lane 8 (t0.v 1) (2 * (j) + 1)).toInt)))).signExtend 32 = quad (fun t => (w4 0) s.mem (s.r 7 + 4) t * w8 s.mem (s.r 12) t) j := fun j hj => by
    rw [pair1 _ _ _ _ (n _ (by omega)) (n _ (by omega)), b _ (by omega), b _ (by omega), ← BitVec.sub_zero (BitVec.setWidth 32 (lane 8 (t0.v 0) (2 * j))), ← BitVec.sub_zero (BitVec.setWidth 32 (lane 8 (t0.v 0) (2 * j + 1))), wq _ (by omega), wq _ (by omega)]
    rfl
  have h11 : ∀ i < 32, lane 8 (t0.v 11) i = 1#8 := by rw [v0 11 (by decide)]; exact k11
  have u : ∀ j < 16, (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (t0.v 11) (2 * (j))).toNat : Int) * (lane 8 (t0.v 1) (2 * (j))).toInt + ((lane 8 (t0.v 11) (2 * (j) + 1)).toNat : Int) * (lane 8 (t0.v 1) (2 * (j) + 1)).toInt)))).signExtend 32 = quad (w8 s.mem (s.r 12)) j := fun j hj => by
    rw [h11 _ (by omega), h11 _ (by omega), pair1 _ _ _ _ (by decide) (by decide), b _ (by omega), b _ (by omega), show (1#8).setWidth 32 = 1#32 from rfl, BitVec.one_mul, BitVec.one_mul]
    rfl
  have a1 : ∀ k < 8, lane 32 (t1.v 0) k = quad (fun t => (w4 0) s.mem (s.r 7 + 4) t * w8 s.mem (s.r 12) t) (2 * k) + quad (fun t => (w4 0) s.mem (s.r 7 + 4) t * w8 s.mem (s.r 12) t) (2 * k + 1) := fun k hk => by rw [a1 k hk, q _ (by omega), q _ (by omega)]
  have c1 : ∀ k < 8, lane 32 (t1.v 3) k = quad (w8 s.mem (s.r 12)) (2 * k) + quad (w8 s.mem (s.r 12)) (2 * k + 1) := fun k hk => by rw [c1 k hk, u _ (by omega), u _ (by omega)]
  obtain ⟨t2', g2', p2', r2', m2', v2', a2⟩ := ggv_h3 E t1 p1
  obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := ggv_h3b E t2' p2'
  have g2 := ((g0.trans g1).trans g2').trans g2; have er := ((r2.trans r2').trans r1).trans r0; have em := ((m2.trans m2').trans m1).trans m0
  have vk : ∀ q ∈ [7, 8, 9, 10, 11], t2.v q = s.v q := fun q hq => by
    rw [v2 q (List.mem_cons_of_mem _ hq), v2' q (List.mem_cons_of_mem _ hq), v1 q hq, v0 q hq]
  have S0 : lane 32 (t2.v 0) 0 = isum (fun t => (w4 0) s.mem (s.r 7 + 4) t * w8 s.mem (s.r 12) t) 32 := by rw [v2 0 (by decide), a2, a1 0 (by omega), a1 1 (by omega), a1 2 (by omega), a1 3 (by omega), a1 (0 + 4) (by omega), a1 (1 + 4) (by omega), a1 (2 + 4) (by omega), a1 (3 + 4) (by omega)]; exact sum16 (fun t => (w4 0) s.mem (s.r 7 + 4) t * w8 s.mem (s.r 12) t)
  have S1 : lane 32 (t2.v 3) 0 = isum (w8 s.mem (s.r 12)) 32 := by
    rw [c2, v2' 3 (by decide), c1 0 (by omega), c1 1 (by omega), c1 2 (by omega), c1 3 (by omega), c1 (0 + 4) (by omega), c1 (1 + 4) (by omega), c1 (2 + 4) (by omega), c1 (3 + 4) (by omega)]; exact sum16 (w8 s.mem (s.r 12))
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := ggv_e3 E t2 p2
  obtain ⟨t4, g4, p4, c4, r4, m4, v4⟩ := ggv_z3 E t3 p3
  have e3 := r3.trans er
  rw [e3] at p4 c4
  refine ⟨t4, (g2.trans g3).trans g4, p4, c4.1, fun p hp => ?_, ⟨(m4.trans m3).trans em, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [c4.2.1, k1]
    · exact c4.2.2.1
    · exact c4.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), e3]
  · show t4.r 1 = 20 ∧ (∀ i < 32, lane 8 (t4.v 8) i = 15#8) ∧ (∀ i < 16, lane 16 (t4.v 10) i = 1#16) ∧ ∀ i < 32, lane 8 (t4.v 11) i = 1#8
    rw [r4 1 (by decide), e3, v4, v3 8 (by decide), vk 8 (by decide), v3 10 (by decide), vk 10 (by decide), v3 11 (by decide), vk 11 (by decide)]
    exact ⟨k1, k8, k10, k11⟩
  · rw [v4, a3, S0, S1, vk 7 (by decide), er, em]; rfl

end Ki.Vec
