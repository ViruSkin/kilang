import Ki.Code.Lanes
/-! The loop of `dot` over f32, AArch64: the instructions, then what they come to (`dot_f32_arm`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def f32a (E : Env) : Code := [
  (0x0, "86f47e92", fun s => s.keep 4 6 (s.r 4 &&& 0xfffffffffffffffc)),  -- and x6, x4, #0xfffffffffffffffc
  (0x4, "000080d2", fun s => s.keep 4 0 0),  -- mov x0, #0
  (0x8, "e00f1ff8", fun s => (s.store8 0 (s.r 31 + 0xfffffffffffffff0) (s.r 0)).keep 4 31 (s.r 31 + 0xfffffffffffffff0)),  -- str x0, [sp, #-16]!
  (0xc, "e00700f9", fun s => s.store8 4 (s.r 31 + 8) (s.r 0)),  -- str x0, [sp, #8]
  (0x10, "050080d2", fun s => s.keep 4 5 0),  -- mov x5, #0
  (0x14, "631c236e", fun s => s.vec 4 3 0),  -- eor v3.16b, v3.16b, v3.16b
  (0x18, "bf0006eb", fun s => s.cmp 4 (s.r 5) (s.r 6)),  -- cmp x5, x6
  (0x1c, "e0279f9a", fun s => s.keep 4 0 (if s.less then 1 else 0)),  -- cset x0, lo
  (0x20, "200100b4", fun s => (s.cmp 0 (s.r 0) 0).jump 4 68 fun a b => a == b),  -- cbz x0, #36
  (0x24, "4708058b", fun s => s.keep 4 7 (s.r 2 + s.r 5 * 4)),  -- add x7, x2, x5, lsl #2
  (0x28, "e000c03d", fun s => s.vec 4 0 (mk 32 4 fun i => ld s.mem (s.r 7 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q0, [x7]
  (0x2c, "6708058b", fun s => s.keep 4 7 (s.r 3 + s.r 5 * 4)),  -- add x7, x3, x5, lsl #2
  (0x30, "e100c03d", fun s => s.vec 4 1 (mk 32 4 fun i => ld s.mem (s.r 7 + BitVec.ofNat 64 (4 * i)) 4)),  -- ldr q1, [x7]
  (0x34, "00dc216e", fun s => s.vec 4 0 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 0) i) (lane 32 (s.v 1) i))),  -- fmul v0.4s, v0.4s, v1.4s
  (0x38, "63d4204e", fun s => s.vec 4 3 (mk 32 4 fun i => E.add32 (lane 32 (s.v 3) i) (lane 32 (s.v 0) i))),  -- fadd v3.4s, v3.4s, v0.4s
  (0x3c, "a5100091", fun s => s.keep 4 5 (s.r 5 + 4)),  -- add x5, x5, #4
  (0x40, "f6ffff17", fun s => { s with pc := 24 }),  -- b #-40
  (0x44, "e303803d", fun s => (s.store8 0 (s.r 31) (lane 64 (s.v 3) 0)).store8 4 (s.r 31 + 8) (lane 64 (s.v 3) 1)),  -- str q3, [sp]
  (0x48, "e00340b9", fun s => s.keep 4 0 (wide (ld s.mem (s.r 31) 4))),  -- ldr w0, [sp]
  (0x4c, "e10740b9", fun s => s.keep 4 1 (wide (ld s.mem (s.r 31 + 4) 4))),  -- ldr w1, [sp, #4]
  (0x50, "0000271e", fun s => s.vec 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- fmov s0, w0
  (0x54, "2100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 1))),  -- fmov s1, w1
  (0x58, "2028201e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd s0, s1, s0
  (0x5c, "0000261e", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- fmov w0, s0
  (0x60, "e00300b9", fun s => s.store4 4 (s.r 31) (low (s.r 0))),  -- str w0, [sp]
  (0x64, "e00b40b9", fun s => s.keep 4 0 (wide (ld s.mem (s.r 31 + 8) 4))),  -- ldr w0, [sp, #8]
  (0x68, "e10f40b9", fun s => s.keep 4 1 (wide (ld s.mem (s.r 31 + 12) 4))),  -- ldr w1, [sp, #12]
  (0x6c, "0000271e", fun s => s.vec 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- fmov s0, w0
  (0x70, "2100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 1))),  -- fmov s1, w1
  (0x74, "2028201e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd s0, s1, s0
  (0x78, "e10340b9", fun s => s.keep 4 1 (wide (ld s.mem (s.r 31) 4))),  -- ldr w1, [sp]
  (0x7c, "2100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 1))),  -- fmov s1, w1
  (0x80, "2028201e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd s0, s1, s0
  (0x84, "0000261e", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- fmov w0, s0
  (0x88, "e00300b9", fun s => s.store4 4 (s.r 31) (low (s.r 0))),  -- str w0, [sp]
  (0x8c, "bf0004eb", fun s => s.cmp 4 (s.r 5) (s.r 4)),  -- cmp x5, x4
  (0x90, "e0279f9a", fun s => s.keep 4 0 (if s.less then 1 else 0)),  -- cset x0, lo
  (0x94, "a00100b4", fun s => (s.cmp 0 (s.r 0) 0).jump 4 200 fun a b => a == b),  -- cbz x0, #52
  (0x98, "407865b8", fun s => s.keep 4 0 (wide (ld s.mem (s.r 2 + s.r 5 * 4) 4))),  -- ldr w0, [x2, x5, lsl #2]
  (0x9c, "617865b8", fun s => s.keep 4 1 (wide (ld s.mem (s.r 3 + s.r 5 * 4) 4))),  -- ldr w1, [x3, x5, lsl #2]
  (0xa0, "0000271e", fun s => s.vec 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- fmov s0, w0
  (0xa4, "2100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 1))),  -- fmov s1, w1
  (0xa8, "2008201e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fmul s0, s1, s0
  (0xac, "e10340b9", fun s => s.keep 4 1 (wide (ld s.mem (s.r 31) 4))),  -- ldr w1, [sp]
  (0xb0, "2100271e", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 1))),  -- fmov s1, w1
  (0xb4, "2028201e", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd s0, s1, s0
  (0xb8, "0000261e", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- fmov w0, s0
  (0xbc, "e00300b9", fun s => s.store4 4 (s.r 31) (low (s.r 0))),  -- str w0, [sp]
  (0xc0, "a5040091", fun s => s.keep 4 5 (s.r 5 + 1)),  -- add x5, x5, #1
  (0xc4, "f2ffff17", fun s => { s with pc := 140 }),  -- b #-56
  (0xc8, "e00340b9", fun s => s.keep 4 0 (wide (ld s.mem (s.r 31) 4))),  -- ldr w0, [sp]
  (0xcc, "e10741f8", fun s => (s.keep 0 1 (ld s.mem (s.r 31) 8)).keep 4 31 (s.r 31 + 16))]  -- ldr x1, [sp], #16

theorem f32a_bytes (E : Env) : (f32a E).fits 0 208 = true ∧ ((Ki.Code.ops.find? (·.name = "arm dot-f32")).map (·.code)) = some (f32a E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm dot-f32")).map (·.code)) = some (f32a ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

theorem f32a_first (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (f32a E) s t ∧ t.pc = 0x18 ∧ t.r 5 = 0 ∧ t.r 6 = BitVec.ofNat 64 (4 * ((s.r 4).toNat / 4)) ∧ t.r 31 = (s.r 31 + 0xfffffffffffffff0) ∧ (∀ q, q ∉ [0, 1, 5, 6, 7, 31] → t.r q = s.r q) ∧ Out (s.r 31 + 0xfffffffffffffff0) s.mem t.mem ∧ ∀ k < 4, lane 32 (t.v 3) k = 0 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [mask _ _ 2 (by decide)]; congr 1; try dsimp only
    omega
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact (Out.st8 _ _ _ _ (by bv_omega)).trans (Out.st8 _ _ _ _ (by bv_omega))
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]

theorem f32a_one (E : Env) (s : State) (hp : s.pc = 0x18) : ∃ t, Go (f32a E) s t ∧ t.pc = (if (s.r 5).ult (s.r 6) then 0x24 else 0x44) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ t.v = s.v ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  cases h : (r 5).ult (r 6)
  · refine ⟨?ta, ?ga, ?pa⟩
    case ga =>
      iterate 3 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · refine ⟨?tb, ?gb, ?pb⟩
    case gb =>
      iterate 3 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]

theorem f32a_two (E : Env) (s : State) (hp : s.pc = 0x8c) : ∃ t, Go (f32a E) s t ∧ t.pc = (if (s.r 5).ult (s.r 4) then 0x98 else 0xc8) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ t.v = s.v ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  cases h : (r 5).ult (r 4)
  · refine ⟨?ta, ?ga, ?pa⟩
    case ga =>
      iterate 3 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · refine ⟨?tb, ?gb, ?pb⟩
    case gb =>
      iterate 3 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]

theorem f32a_store (E : Env) (s : State) (hp : s.pc = 0x44) : ∃ t, Go (f32a E) s t ∧ t.pc = 0x48 ∧ (∀ q, t.r q = s.r q) ∧ Out (s.r 31) s.mem t.mem ∧ ld t.mem (s.r 31) 4 = lane 32 (s.v 3) 0 ∧ ld t.mem (s.r 31 + 4) 4 = lane 32 (s.v 3) 1 ∧ ld t.mem (s.r 31 + 8) 4 = lane 32 (s.v 3) 2 ∧ ld t.mem (s.r 31 + 12) 4 = lane 32 (s.v 3) 3 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q; rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact (Out.st8 _ _ _ _ (by bv_omega)).trans (Out.st8 _ _ _ _ (by bv_omega))
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [ld_st8_other _ _ _ _ (by bv_omega) (by bv_omega), ld_st8_same _ _ _ _ 0 (by bv_omega) (by omega), half_lane _ _ _ (by omega)]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [ld_st8_other _ _ _ _ (by bv_omega) (by bv_omega), ld_st8_same _ _ _ _ 1 (by bv_omega) (by omega), half_lane _ _ _ (by omega)]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [ld_st8_same _ _ _ _ 0 (by bv_omega) (by omega), half_lane _ _ _ (by omega)]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [ld_st8_same _ _ _ _ 1 (by bv_omega) (by omega), half_lane _ _ _ (by omega)]

theorem f32a_h1 (E : Env) (s : State) (hp : s.pc = 0x48) : ∃ t, Go (f32a E) s t ∧ t.pc = 0x64 ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ Out (s.r 31) s.mem t.mem ∧ ld t.mem (s.r 31) 4 = E.add32 (ld s.mem (s.r 31 + 4) 4) (ld s.mem (s.r 31) 4) ∧ ld t.mem (s.r 31 + 8) 4 = ld s.mem (s.r 31 + 8) 4 ∧ ld t.mem (s.r 31 + 12) 4 = ld s.mem (s.r 31 + 12) 4 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_other]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_other]

theorem f32a_h2 (E : Env) (s : State) (hp : s.pc = 0x64) : ∃ t, Go (f32a E) s t ∧ t.pc = 0x8c ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ Out (s.r 31) s.mem t.mem ∧ ld t.mem (s.r 31) 4 = E.add32 (ld s.mem (s.r 31) 4) (E.add32 (ld s.mem (s.r 31 + 12) 4) (ld s.mem (s.r 31 + 8) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]

theorem f32a_t (E : Env) (s : State) (hp : s.pc = 0x98) : ∃ t, Go (f32a E) s t ∧ t.pc = 0x8c ∧ t.r 5 = s.r 5 + 1 ∧ (∀ q, q ∉ [0, 1, 5, 6, 7] → t.r q = s.r q) ∧ Out (s.r 31) s.mem t.mem ∧ ld t.mem (s.r 31) 4 = E.add32 (ld s.mem (s.r 31) 4) (E.mul32 (ld s.mem (s.r 3 + s.r 5 * 4) 4) (ld s.mem (s.r 2 + s.r 5 * 4) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 12 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]

theorem f32a_fin (E : Env) (s : State) (hp : s.pc = 0xc8) : ∃ t, Go (f32a E) s t ∧ t.pc = 208 ∧ t.r 0 = wide (ld s.mem (s.r 31) 4) ∧ t.r 31 = s.r 31 + 16 ∧ (∀ q, q ∉ [0, 1, 5, 6, 7, 31] → t.r q = s.r q) ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

theorem f32a_round (E : Env) (s : State) (hp : s.pc = 0x24) : ∃ t, Go (f32a E) s t ∧ t.pc = 0x18 ∧ t.r 5 = s.r 5 + 4 ∧ t.r 6 = s.r 6 ∧ t.r 31 = s.r 31 ∧ (∀ q, q ∉ [5, 7] → t.r q = s.r q) ∧ Out (s.r 31) s.mem t.mem ∧ ∀ k < 4, lane 32 (t.v 3) k = E.add32 (lane 32 (s.v 3) k) (E.mul32 (ld s.mem (s.r 2 + s.r 5 * 4 + BitVec.ofNat 64 (4 * k)) 4) (ld s.mem (s.r 3 + s.r 5 * 4 + BitVec.ofNat 64 (4 * k)) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact Out.refl _ _
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

/-- The 16 bytes under the stack pointer, where the loop keeps its sums, are none of the elements of a. -/
abbrev f32a_free (s : State) (a : W) : Prop := ∀ i < 4 * (s.r 4).toNat, 16 ≤ (a + BitVec.ofNat 64 i - (s.r 31 + 0xfffffffffffffff0)).toNat

/-- What holds all the time: s is where all began, i the counter. -/
structure f32a_K (s : State) (i : Nat) (u : State) : Prop where
  cnt : u.r 5 = BitVec.ofNat 64 i
  sp : u.r 31 = (s.r 31 + 0xfffffffffffffff0)
  regs : ∀ q, q ∉ [0, 1, 5, 6, 7, 31] → u.r q = s.r q
  out : Out (s.r 31 + 0xfffffffffffffff0) s.mem u.mem

structure f32a_I (E : Env) (s : State) (q : Nat) (u : State) : Prop extends f32a_K s (4 * q) u where
  pc : u.pc = 0x18
  lim : u.r 6 = BitVec.ofNat 64 (4 * ((s.r 4).toNat / 4))
  acc : ∀ k < 4, lane 32 (u.v 3) k = lanes E.add32 0 (fun j => E.mul32 (elem32 s.mem (s.r 2) j) (elem32 s.mem (s.r 3) j)) 4 k (q)

theorem f32a_loop (E : Env) (s : State) (ha : f32a_free s (s.r 2)) (hb : f32a_free s (s.r 3)) (q : Nat) (u : State) (hq : 4 * q < 4 * ((s.r 4).toNat / 4)) (h : f32a_I E s q u) :
    ∃ t, Go (f32a E) u t ∧ f32a_I E s (q + 1) t := by
  have hn := (s.r 4).isLt
  have hlt : (u.r 5).ult (u.r 6) = true := by rw [h.cnt, h.lim, ult_ofNat (by omega) (by omega)]; simpa using hq
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := f32a_one E u h.pc
  rw [hlt] at p0
  obtain ⟨t1, g1, p1, c1, l1, s1, r1, o1, a1⟩ := f32a_round E t0 p0
  have e0 := r0 5 (by decide); have eL := r0 6 (by decide); have eS := r0 31 (by decide); have eA := r0 2 (by decide); have eB := r0 3 (by decide)
  have o1' : Out (s.r 31 + 0xfffffffffffffff0) u.mem t1.mem := by rw [← m0, ← h.sp, ← eS]; exact o1
  refine ⟨t1, g0.trans g1, ⟨?_, ?_, fun x hx => ?_, h.out.trans o1'⟩, p1, ?_, fun k hk => ?_⟩
  · rw [c1, e0, h.cnt]; bv_omega
  · rw [s1, eS, h.sp]
  · rw [r1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), r0 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), h.regs x hx]
  · rw [l1, eL, h.lim]
  · have w1 : s.r 2 + BitVec.ofNat 64 (4 * q) * 4 + BitVec.ofNat 64 (4 * k) = s.r 2 + BitVec.ofNat 64 (4 * (4 * q + k)) := by bv_omega
    have w2 : s.r 3 + BitVec.ofNat 64 (4 * q) * 4 + BitVec.ofNat 64 (4 * k) = s.r 3 + BitVec.ofNat 64 (4 * (4 * q + k)) := by bv_omega
    rw [a1 k hk, v0, h.acc k hk, e0, h.cnt, eA, eB, h.regs 2 (by decide), h.regs 3 (by decide), w1, w2, m0]
    show E.add32 _ (E.mul32 (elem32 u.mem _ _) (elem32 u.mem _ _)) = _
    rw [h.out.elem ha (by omega), h.out.elem hb (by omega)]
    rfl

/-- After j elements of what is left, from element i on, x being the sum before. -/
structure f32a_J (E : Env) (s : State) (i : Nat) (x : BitVec 32) (j : Nat) (u : State) : Prop extends f32a_K s (i + j) u where
  pc : u.pc = 0x8c
  acc : ld u.mem (s.r 31 + 0xfffffffffffffff0) 4 = rest E.add32 x (fun j => (fun x y => E.mul32 y x) (elem32 s.mem (s.r 2) j) (elem32 s.mem (s.r 3) j)) i j

theorem f32a_left (E : Env) (s : State) (ha : f32a_free s (s.r 2)) (hb : f32a_free s (s.r 3)) (i : Nat) (x : BitVec 32) (q : Nat) (u : State) (hq : q < (s.r 4).toNat - i) (h : f32a_J E s i x q u) :
    ∃ t, Go (f32a E) u t ∧ f32a_J E s i x (q + 1) t := by
  have hn := (s.r 4).isLt
  have hlt : (u.r 5).ult (u.r 4) = true := by
    rw [h.cnt, h.regs 4 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := f32a_two E u h.pc
  rw [hlt] at p0
  obtain ⟨t1, g1, p1, c1, r1, o1, a1⟩ := f32a_t E t0 p0
  have e0 := (r0 5 (by decide)).trans h.cnt; have eS := (r0 31 (by decide)).trans h.sp
  have eA := (r0 2 (by decide)).trans (h.regs 2 (by decide)); have eB := (r0 3 (by decide)).trans (h.regs 3 (by decide))
  rw [eS, m0] at o1 a1
  refine ⟨t1, g0.trans g1, ⟨?_, ?_, fun x hx => ?_, h.out.trans o1⟩, p1, ?_⟩
  · rw [c1, e0]; bv_omega
  · rw [r1 31 (by decide), eS]
  · rw [r1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), r0 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), h.regs x hx]
  · have w1 : s.r 2 + BitVec.ofNat 64 (i + q) * 4 = s.r 2 + BitVec.ofNat 64 (4 * (i + q)) := by bv_omega
    have w2 : s.r 3 + BitVec.ofNat 64 (i + q) * 4 = s.r 3 + BitVec.ofNat 64 (4 * (i + q)) := by bv_omega
    rw [a1, h.acc, e0, eA, eB, w1, w2]
    show E.add32 _ (E.mul32 (elem32 u.mem _ _) (elem32 u.mem _ _)) = _
    rw [h.out.elem ha (by omega), h.out.elem hb (by omega)]
    rfl

/-- The loop of `dot` over f32 on AArch64, wherever it is run from: x2 and x3 hold where the elements of a and b begin, x4 how many there are; none of them lies in the
16 bytes under the stack pointer. It comes to its end; x0 is `dot32` of them, whatever the operations on numbers with a point give; of the memory only those 16 bytes may
have changed, of the registers x0, x1, x5, x6, x7 and the vectors. -/
theorem dot_f32_arm (E : Env) (s : State) (hp : s.pc = 0) (ha : f32a_free s (s.r 2)) (hb : f32a_free s (s.r 3)) :
    ∃ t, Go (f32a E) s t ∧ t.pc = 208 ∧ t.r 0 = wide (dot32 E.add32 E.mul32 (fun x y => E.mul32 y x) s.mem (s.r 2) (s.r 3) (s.r 4).toNat) ∧
      Out (s.r 31 + 0xfffffffffffffff0) s.mem t.mem ∧ ∀ q, q ∉ [0, 1, 5, 6, 7] → t.r q = s.r q := by
  have hn := (s.r 4).isLt
  obtain ⟨t0, g0, p0, c0, l0, s0, r0, o0, a0⟩ := f32a_first E s hp
  have h0 : f32a_I E s 0 t0 := ⟨⟨c0, s0, r0, o0⟩, p0, l0, fun k hk => by rw [a0 k hk]; rfl⟩
  obtain ⟨t1, g1, h1⟩ := loop (f32a_I E s) _ (fun q u hq h => f32a_loop E s ha hb q u (by omega) h) ((s.r 4).toNat / 4) (Nat.le_refl _) t0 h0
  have hlt : (t1.r 5).ult (t1.r 6) = false := by rw [h1.cnt, h1.lim]; simp [BitVec.ult]
  obtain ⟨t2, g2, p2, r2, v2, m2⟩ := f32a_one E t1 h1.pc
  rw [hlt] at p2
  have S2 := (r2 31 (by decide)).trans h1.sp
  obtain ⟨t3, g3, p3, r3, o3, z0, z1, z2, z3⟩ := f32a_store E t2 p2
  rw [S2, m2] at o3
  rw [S2] at z0 z1 z2 z3
  have S3 := (r3 _).trans S2
  obtain ⟨t4, g4, p4, r4, o4, w0, w2, w3⟩ := f32a_h1 E t3 p3
  have S4 := (r4 31 (by decide)).trans S3
  obtain ⟨t5, g5, p5, r5, o5, x0⟩ := f32a_h2 E t4 p4
  rw [S3] at o4 w0 w2 w3
  rw [S4] at o5 x0
  have S5 := (r5 31 (by decide)).trans S4
  have R5 : ∀ q, q ∉ [0, 1] → t5.r q = t1.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r5 q (by simp [hq]), r4 q (by simp [hq]), r3 q, r2 q (by simp [hq])]
  rw [w0, w2, w3] at x0
  rw [z0, z1, z2, z3, v2, h1.acc 0 (by omega), h1.acc 1 (by omega), h1.acc 2 (by omega), h1.acc 3 (by omega)] at x0
  obtain ⟨t6, g6, h6⟩ := loop (f32a_J E s (4 * ((s.r 4).toNat / 4)) _) _ (fun q u hq h => f32a_left E s ha hb _ _ q u hq h) ((s.r 4).toNat - 4 * ((s.r 4).toNat / 4)) (Nat.le_refl _) t5
    ⟨⟨(R5 5 (by decide)).trans (h1.cnt.trans (by simp)), S5, fun q hq => (R5 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega)).trans (h1.regs q hq), ((h1.out.trans o3).trans o4).trans o5⟩, p5, x0⟩
  have hlt6 : (t6.r 5).ult (t6.r 4) = false := by
    rw [h6.cnt, h6.regs 4 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t7, g7, p7, r7, v7, m7⟩ := f32a_two E t6 h6.pc
  rw [hlt6] at p7
  obtain ⟨t8, g8, p8, x8, s8, r8, m8⟩ := f32a_fin E t7 p7
  have S7 := (r7 31 (by decide)).trans h6.sp
  refine ⟨t8, (((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8, p8, ?_, ?_, fun q hq => ?_⟩
  · rw [x8, S7, m7, h6.acc]; rfl
  · rw [m8, m7]; exact h6.out
  · by_cases e : q = 31
    · subst e; rw [s8, S7]; bv_omega
    · rw [r8 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega), r7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega), h6.regs q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega)]

end Ki.Vec
