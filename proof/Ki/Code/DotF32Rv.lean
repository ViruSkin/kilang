import Ki.Code.Lanes
/-! The loop of `dot` over f32, RISC-V: the instructions, then what they come to (`dot_f32_rv`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def f32r (E : Env) : Code := [
  (0x0, "1378c7ff", fun s => s.keep 4 16 (s.r 14 &&& 0xfffffffffffffffc)),  -- andi a6, a4, -4
  (0x4, "130101ff", fun s => s.keep 4 2 (s.r 2 + 0xfffffffffffffff0)),  -- addi sp, sp, -16
  (0x8, "23300100", fun s => s.store8 4 (s.r 2) (0)),  -- sd zero, 0(sp)
  (0xc, "23340100", fun s => s.store8 4 (s.r 2 + 8) (0)),  -- sd zero, 8(sp)
  (0x10, "93070000", fun s => s.keep 4 15 0),  -- li a5, 0
  (0x14, "33b50701", fun s => s.keep 4 10 (if (s.r 15).ult (s.r 16) then 1 else 0)),  -- sltu a0, a5, a6
  (0x18, "63140500", fun s => (s.cmp 0 (s.r 10) 0).jump 4 32 fun a b => a != b),  -- bnez a0, 8
  (0x1c, "6f00c003", fun s => { s with pc := 88 }),  -- j 60
  (0x20, "93952700", fun s => s.keep 4 11 (s.r 15 * 4)),  -- slli a1, a5, 2
  (0x24, "3305b600", fun s => s.keep 4 10 (s.r 12 + s.r 11)),  -- add a0, a2, a1
  (0x28, "07200500", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- flw ft0, 0(a0)
  (0x2c, "3385b600", fun s => s.keep 4 10 (s.r 13 + s.r 11)),  -- add a0, a3, a1
  (0x30, "87200500", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- flw ft1, 0(a0)
  (0x34, "53f00010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fmul.s ft0, ft1, ft0
  (0x38, "13f53700", fun s => s.keep 4 10 (s.r 15 &&& 0x3)),  -- andi a0, a5, 3
  (0x3c, "13152500", fun s => s.keep 4 10 (s.r 10 * 4)),  -- slli a0, a0, 2
  (0x40, "3305a100", fun s => s.keep 4 10 (s.r 2 + s.r 10)),  -- add a0, sp, a0
  (0x44, "87200500", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- flw ft1, 0(a0)
  (0x48, "53f00000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft0, ft1, ft0
  (0x4c, "27200500", fun s => s.store4 4 (s.r 10) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(a0)
  (0x50, "93871700", fun s => s.keep 4 15 (s.r 15 + 1)),  -- addi a5, a5, 1
  (0x54, "6ff01ffc", fun s => { s with pc := 20 }),  -- j -64
  (0x58, "07200100", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- flw ft0, 0(sp)
  (0x5c, "87204100", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 2 + 4) 4)),  -- flw ft1, 4(sp)
  (0x60, "53f00000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft0, ft1, ft0
  (0x64, "27200100", fun s => s.store4 4 (s.r 2) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(sp)
  (0x68, "07208100", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 2 + 8) 4)),  -- flw ft0, 8(sp)
  (0x6c, "8720c100", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 2 + 12) 4)),  -- flw ft1, 12(sp)
  (0x70, "53f00000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft0, ft1, ft0
  (0x74, "87200100", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- flw ft1, 0(sp)
  (0x78, "53f00000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft0, ft1, ft0
  (0x7c, "27200100", fun s => s.store4 4 (s.r 2) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(sp)
  (0x80, "33b5e700", fun s => s.keep 4 10 (if (s.r 15).ult (s.r 14) then 1 else 0)),  -- sltu a0, a5, a4
  (0x84, "63140500", fun s => (s.cmp 0 (s.r 10) 0).jump 4 140 fun a b => a != b),  -- bnez a0, 8
  (0x88, "6f000003", fun s => { s with pc := 184 }),  -- j 48
  (0x8c, "93952700", fun s => s.keep 4 11 (s.r 15 * 4)),  -- slli a1, a5, 2
  (0x90, "3305b600", fun s => s.keep 4 10 (s.r 12 + s.r 11)),  -- add a0, a2, a1
  (0x94, "07200500", fun s => s.vec 4 0 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- flw ft0, 0(a0)
  (0x98, "3385b600", fun s => s.keep 4 10 (s.r 13 + s.r 11)),  -- add a0, a3, a1
  (0x9c, "87200500", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- flw ft1, 0(a0)
  (0xa0, "53f00010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fmul.s ft0, ft1, ft0
  (0xa4, "87200100", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- flw ft1, 0(sp)
  (0xa8, "53f00000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft0, ft1, ft0
  (0xac, "27200100", fun s => s.store4 4 (s.r 2) (lane 32 (s.v 0) 0)),  -- fsw ft0, 0(sp)
  (0xb0, "93871700", fun s => s.keep 4 15 (s.r 15 + 1)),  -- addi a5, a5, 1
  (0xb4, "6ff0dffc", fun s => { s with pc := 128 }),  -- j -52
  (0xb8, "03650100", fun s => s.keep 4 10 (wide (ld s.mem (s.r 2) 4))),  -- lwu a0, 0(sp)
  (0xbc, "13010101", fun s => s.keep 4 2 (s.r 2 + 16))]  -- addi sp, sp, 16

theorem f32r_bytes (E : Env) : (f32r E).fits 0 192 = true ∧ ((Ki.Code.ops.find? (·.name = "rv dot-f32")).map (·.code)) = some (f32r E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv dot-f32")).map (·.code)) = some (f32r ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

theorem f32r_first (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (f32r E) s t ∧ t.pc = 0x14 ∧ t.r 15 = 0 ∧ t.r 16 = BitVec.ofNat 64 (4 * ((s.r 14).toNat / 4)) ∧ t.r 2 = (s.r 2 + 0xfffffffffffffff0) ∧ (∀ q, q ∉ [10, 11, 15, 16, 2] → t.r q = s.r q) ∧ Out (s.r 2 + 0xfffffffffffffff0) s.mem t.mem ∧ ∀ k < 4, ld t.mem ((s.r 2 + 0xfffffffffffffff0) + BitVec.ofNat 64 (4 * k)) 4 = 0 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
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
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    · rw [ld_st8_other _ _ _ _ (by bv_omega) (by bv_omega), ld_st8_same _ _ _ _ 0 (by bv_omega) (by omega)]; rfl
    · rw [ld_st8_other _ _ _ _ (by bv_omega) (by bv_omega), ld_st8_same _ _ _ _ 1 (by bv_omega) (by omega)]; rfl
    · rw [ld_st8_same _ _ _ _ 0 (by bv_omega) (by omega)]; rfl
    · rw [ld_st8_same _ _ _ _ 1 (by bv_omega) (by omega)]; rfl

theorem f32r_one (E : Env) (s : State) (hp : s.pc = 0x14) : ∃ t, Go (f32r E) s t ∧ t.pc = (if (s.r 15).ult (s.r 16) then 0x20 else 0x58) ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ t.v = s.v ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  cases h : (r 15).ult (r 16)
  · refine ⟨?t, ?g, ?p⟩
    case g =>
      refine .step rfl (.step rfl (.at 0x1c (by simp [State.cmp, State.jump, State.keep, put, h]) rfl ?_))
      exact .refl _
    refine ⟨rfl, ?_, rfl, rfl⟩
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .step rfl (.step rfl ?_)
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp [State.cmp, State.jump, State.keep, put, h]
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]

theorem f32r_two (E : Env) (s : State) (hp : s.pc = 0x80) : ∃ t, Go (f32r E) s t ∧ t.pc = (if (s.r 15).ult (s.r 14) then 0x8c else 0xb8) ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ t.v = s.v ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  cases h : (r 15).ult (r 14)
  · refine ⟨?t, ?g, ?p⟩
    case g =>
      refine .step rfl (.step rfl (.at 0x88 (by simp [State.cmp, State.jump, State.keep, put, h]) rfl ?_))
      exact .refl _
    refine ⟨rfl, ?_, rfl, rfl⟩
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .step rfl (.step rfl ?_)
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp [State.cmp, State.jump, State.keep, put, h]
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]

theorem f32r_h1 (E : Env) (s : State) (hp : s.pc = 0x58) : ∃ t, Go (f32r E) s t ∧ t.pc = 0x68 ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ Out (s.r 2) s.mem t.mem ∧ ld t.mem (s.r 2) 4 = E.add32 (ld s.mem (s.r 2 + 4) 4) (ld s.mem (s.r 2) 4) ∧ ld t.mem (s.r 2 + 8) 4 = ld s.mem (s.r 2 + 8) 4 ∧ ld t.mem (s.r 2 + 12) 4 = ld s.mem (s.r 2 + 12) 4 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_other]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_other]

theorem f32r_h2 (E : Env) (s : State) (hp : s.pc = 0x68) : ∃ t, Go (f32r E) s t ∧ t.pc = 0x80 ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ Out (s.r 2) s.mem t.mem ∧ ld t.mem (s.r 2) 4 = E.add32 (ld s.mem (s.r 2) 4) (E.add32 (ld s.mem (s.r 2 + 12) 4) (ld s.mem (s.r 2 + 8) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]

theorem f32r_t (E : Env) (s : State) (hp : s.pc = 0x8c) : ∃ t, Go (f32r E) s t ∧ t.pc = 0x80 ∧ t.r 15 = s.r 15 + 1 ∧ (∀ q, q ∉ [10, 11, 15, 16] → t.r q = s.r q) ∧ Out (s.r 2) s.mem t.mem ∧ ld t.mem (s.r 2) 4 = E.add32 (ld s.mem (s.r 2) 4) (E.mul32 (ld s.mem (s.r 13 + s.r 15 * 4) 4) (ld s.mem (s.r 12 + s.r 15 * 4) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 11 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]

theorem f32r_fin (E : Env) (s : State) (hp : s.pc = 0xb8) : ∃ t, Go (f32r E) s t ∧ t.pc = 192 ∧ t.r 10 = wide (ld s.mem (s.r 2) 4) ∧ t.r 2 = s.r 2 + 16 ∧ (∀ q, q ∉ [10, 11, 15, 16, 2] → t.r q = s.r q) ∧ t.mem = s.mem := by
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

theorem f32r_round (E : Env) (s : State) (i : Nat) (hi : s.r 15 = BitVec.ofNat 64 i) (hin : i < 2 ^ 64) (hp : s.pc = 0x20) : ∃ t, Go (f32r E) s t ∧ t.pc = 0x14 ∧ t.r 15 = s.r 15 + 1 ∧ t.r 16 = s.r 16 ∧ t.r 2 = s.r 2 ∧ (∀ q, q ∉ [10, 11, 15] → t.r q = s.r q) ∧ Out (s.r 2) s.mem t.mem ∧ ∀ k < 4, ld t.mem (s.r 2 + BitVec.ofNat 64 (4 * k)) 4 = if k = i % 4 then E.add32 (ld s.mem (s.r 2 + BitVec.ofNat 64 (4 * k)) 4) (E.mul32 (ld s.mem (s.r 13 + BitVec.ofNat 64 (4 * i)) 4) (ld s.mem (s.r 12 + BitVec.ofNat 64 (4 * i)) 4)) else ld s.mem (s.r 2 + BitVec.ofNat 64 (4 * k)) 4 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only at hi
  have hj : (r 15 &&& 3) * 4 = BitVec.ofNat 64 (4 * (i % 4)) := by
    have : (r 15 &&& 3).toNat = i % 4 := by
      rw [hi, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hin]
      exact Nat.and_two_pow_sub_one_eq_mod i 2
    bv_omega
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 14 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by rw [hj]; bv_omega)
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rw [hj]
    have w1 : r 13 + r 15 * 4 = r 13 + BitVec.ofNat 64 (4 * i) := by rw [hi]; bv_omega
    have w2 : r 12 + r 15 * 4 = r 12 + BitVec.ofNat 64 (4 * i) := by rw [hi]; bv_omega
    rw [w1, w2]
    split
    · rename_i e; subst e; rw [ld_st4_same]
    · rw [ld_st4_other _ _ _ _ (by bv_omega) (by bv_omega)]

/-- The 16 bytes under the stack pointer, where the loop keeps its sums, are none of the elements of a. -/
abbrev f32r_free (s : State) (a : W) : Prop := ∀ i < 4 * (s.r 14).toNat, 16 ≤ (a + BitVec.ofNat 64 i - (s.r 2 + 0xfffffffffffffff0)).toNat

/-- What holds all the time: s is where all began, i the counter. -/
structure f32r_K (s : State) (i : Nat) (u : State) : Prop where
  cnt : u.r 15 = BitVec.ofNat 64 i
  sp : u.r 2 = (s.r 2 + 0xfffffffffffffff0)
  regs : ∀ q, q ∉ [10, 11, 15, 16, 2] → u.r q = s.r q
  out : Out (s.r 2 + 0xfffffffffffffff0) s.mem u.mem

structure f32r_I (E : Env) (s : State) (q : Nat) (u : State) : Prop extends f32r_K s (1 * q) u where
  pc : u.pc = 0x14
  lim : u.r 16 = BitVec.ofNat 64 (4 * ((s.r 14).toNat / 4))
  acc : ∀ k < 4, ld u.mem ((s.r 2 + 0xfffffffffffffff0) + BitVec.ofNat 64 (4 * k)) 4 = lanes E.add32 0 (fun j => (fun x y => E.mul32 y x) (elem32 s.mem (s.r 12) j) (elem32 s.mem (s.r 13) j)) 4 k ((1 * q + 3 - k) / 4)

theorem f32r_loop (E : Env) (s : State) (ha : f32r_free s (s.r 12)) (hb : f32r_free s (s.r 13)) (q : Nat) (u : State) (hq : 1 * q < 4 * ((s.r 14).toNat / 4)) (h : f32r_I E s q u) :
    ∃ t, Go (f32r E) u t ∧ f32r_I E s (q + 1) t := by
  have hn := (s.r 14).isLt
  have hlt : (u.r 15).ult (u.r 16) = true := by rw [h.cnt, h.lim, ult_ofNat (by omega) (by omega)]; simpa using hq
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := f32r_one E u h.pc
  rw [hlt] at p0
  obtain ⟨t1, g1, p1, c1, l1, s1, r1, o1, a1⟩ := f32r_round E t0 (1 * q) (by rw [r0 15 (by decide), h.cnt]) (by omega) p0
  have e0 := r0 15 (by decide); have eL := r0 16 (by decide); have eS := r0 2 (by decide); have eA := r0 12 (by decide); have eB := r0 13 (by decide)
  have o1' : Out (s.r 2 + 0xfffffffffffffff0) u.mem t1.mem := by rw [← m0, ← h.sp, ← eS]; exact o1
  refine ⟨t1, g0.trans g1, ⟨?_, ?_, fun x hx => ?_, h.out.trans o1'⟩, p1, ?_, fun k hk => ?_⟩
  · rw [c1, e0, h.cnt]; bv_omega
  · rw [s1, eS, h.sp]
  · rw [r1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), r0 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), h.regs x hx]
  · rw [l1, eL, h.lim]
  · have a1 := a1 k hk
    rw [eS, h.sp, m0, h.acc k hk, eA, eB, h.regs 12 (by decide), h.regs 13 (by decide)] at a1
    rw [a1]
    split
    · rename_i e
      have e1 : (1 * (q + 1) + 3 - k) / 4 = (1 * q + 3 - k) / 4 + 1 := by omega
      have e2 : 4 * ((1 * q + 3 - k) / 4) + k = 1 * q := by omega
      rw [e1]
      show E.add32 _ (E.mul32 (elem32 u.mem _ _) (elem32 u.mem _ _)) = _
      rw [h.out.elem ha (by omega), h.out.elem hb (by omega)]
      simp only [lanes, e2]
    · rename_i e
      have e1 : (1 * (q + 1) + 3 - k) / 4 = (1 * q + 3 - k) / 4 := by omega
      rw [e1]

/-- After j elements of what is left, from element i on, x being the sum before. -/
structure f32r_J (E : Env) (s : State) (i : Nat) (x : BitVec 32) (j : Nat) (u : State) : Prop extends f32r_K s (i + j) u where
  pc : u.pc = 0x80
  acc : ld u.mem (s.r 2 + 0xfffffffffffffff0) 4 = rest E.add32 x (fun j => (fun x y => E.mul32 y x) (elem32 s.mem (s.r 12) j) (elem32 s.mem (s.r 13) j)) i j

theorem f32r_left (E : Env) (s : State) (ha : f32r_free s (s.r 12)) (hb : f32r_free s (s.r 13)) (i : Nat) (x : BitVec 32) (q : Nat) (u : State) (hq : q < (s.r 14).toNat - i) (h : f32r_J E s i x q u) :
    ∃ t, Go (f32r E) u t ∧ f32r_J E s i x (q + 1) t := by
  have hn := (s.r 14).isLt
  have hlt : (u.r 15).ult (u.r 14) = true := by
    rw [h.cnt, h.regs 14 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := f32r_two E u h.pc
  rw [hlt] at p0
  obtain ⟨t1, g1, p1, c1, r1, o1, a1⟩ := f32r_t E t0 p0
  have e0 := (r0 15 (by decide)).trans h.cnt; have eS := (r0 2 (by decide)).trans h.sp
  have eA := (r0 12 (by decide)).trans (h.regs 12 (by decide)); have eB := (r0 13 (by decide)).trans (h.regs 13 (by decide))
  rw [eS, m0] at o1 a1
  refine ⟨t1, g0.trans g1, ⟨?_, ?_, fun x hx => ?_, h.out.trans o1⟩, p1, ?_⟩
  · rw [c1, e0]; bv_omega
  · rw [r1 2 (by decide), eS]
  · rw [r1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), r0 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), h.regs x hx]
  · have w1 : s.r 12 + BitVec.ofNat 64 (i + q) * 4 = s.r 12 + BitVec.ofNat 64 (4 * (i + q)) := by bv_omega
    have w2 : s.r 13 + BitVec.ofNat 64 (i + q) * 4 = s.r 13 + BitVec.ofNat 64 (4 * (i + q)) := by bv_omega
    rw [a1, h.acc, e0, eA, eB, w1, w2]
    show E.add32 _ (E.mul32 (elem32 u.mem _ _) (elem32 u.mem _ _)) = _
    rw [h.out.elem ha (by omega), h.out.elem hb (by omega)]
    rfl

/-- The loop of `dot` over f32 on RISC-V, wherever it is run from: a2 and a3 hold where the elements of a and b begin, a4 how many there are; none of them lies in the
16 bytes under the stack pointer. It comes to its end; a0 is `dot32` of them, whatever the operations on numbers with a point give; of the memory only those 16 bytes may
have changed, of the registers a0, a1, a5, a6 and those for numbers with a point. -/
theorem dot_f32_rv (E : Env) (s : State) (hp : s.pc = 0) (ha : f32r_free s (s.r 12)) (hb : f32r_free s (s.r 13)) :
    ∃ t, Go (f32r E) s t ∧ t.pc = 192 ∧ t.r 10 = wide (dot32 E.add32 (fun x y => E.mul32 y x) (fun x y => E.mul32 y x) s.mem (s.r 12) (s.r 13) (s.r 14).toNat) ∧
      Out (s.r 2 + 0xfffffffffffffff0) s.mem t.mem ∧ ∀ q, q ∉ [10, 11, 15, 16] → t.r q = s.r q := by
  have hn := (s.r 14).isLt
  obtain ⟨t0, g0, p0, c0, l0, s0, r0, o0, a0⟩ := f32r_first E s hp
  have h0 : f32r_I E s 0 t0 := ⟨⟨c0, s0, r0, o0⟩, p0, l0, fun k hk => by rw [a0 k hk]; rw [show (1 * 0 + 3 - k) / 4 = 0 by omega]; rfl⟩
  obtain ⟨t1, g1, h1⟩ := loop (f32r_I E s) _ (fun q u hq h => f32r_loop E s ha hb q u (by omega) h) (4 * ((s.r 14).toNat / 4)) (Nat.le_refl _) t0 h0
  have hlt : (t1.r 15).ult (t1.r 16) = false := by rw [h1.cnt, h1.lim]; simp [BitVec.ult]
  obtain ⟨t2, g2, p2, r2, v2, m2⟩ := f32r_one E t1 h1.pc
  rw [hlt] at p2
  have S2 := (r2 2 (by decide)).trans h1.sp
  let t3 := t2
  have p3 : t3.pc = 0x58 := p2
  have g3 : Go (f32r E) t2 t3 := .refl _
  have r3 : ∀ q, t3.r q = t2.r q := fun _ => rfl
  have S3 : t3.r 2 = (s.r 2 + 0xfffffffffffffff0) := S2
  have o3 : Out (s.r 2 + 0xfffffffffffffff0) t1.mem t3.mem := by show Out _ _ t2.mem; rw [m2]; exact Out.refl _ _
  have z : ∀ k < 4, ld t3.mem ((s.r 2 + 0xfffffffffffffff0) + BitVec.ofNat 64 (4 * k)) 4 = lanes E.add32 0 (fun j => (fun x y => E.mul32 y x) (elem32 s.mem (s.r 12) j) (elem32 s.mem (s.r 13) j)) 4 k ((s.r 14).toNat / 4) := fun k hk => by
    show ld t2.mem _ 4 = _
    rw [m2, h1.acc k hk]; congr 1; omega
  obtain ⟨t4, g4, p4, r4, o4, w0, w2, w3⟩ := f32r_h1 E t3 p3
  have S4 := (r4 2 (by decide)).trans S3
  obtain ⟨t5, g5, p5, r5, o5, x0⟩ := f32r_h2 E t4 p4
  rw [S3] at o4 w0 w2 w3
  rw [S4] at o5 x0
  have S5 := (r5 2 (by decide)).trans S4
  have R5 : ∀ q, q ∉ [10] → t5.r q = t1.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r5 q (by simp [hq]), r4 q (by simp [hq]), r3 q, r2 q (by simp [hq])]
  rw [w0, w2, w3] at x0
  have z0 := z 0 (by omega); have z1 := z 1 (by omega); have z2 := z 2 (by omega); have z3 := z 3 (by omega)
  rw [show ((s.r 2 + 0xfffffffffffffff0) : W) + BitVec.ofNat 64 (4 * 0) = (s.r 2 + 0xfffffffffffffff0) from BitVec.add_zero _] at z0
  rw [show ((s.r 2 + 0xfffffffffffffff0) : W) + BitVec.ofNat 64 (4 * 1) = (s.r 2 + 0xfffffffffffffff0) + 4 from rfl] at z1
  rw [show ((s.r 2 + 0xfffffffffffffff0) : W) + BitVec.ofNat 64 (4 * 2) = (s.r 2 + 0xfffffffffffffff0) + 8 from rfl] at z2
  rw [show ((s.r 2 + 0xfffffffffffffff0) : W) + BitVec.ofNat 64 (4 * 3) = (s.r 2 + 0xfffffffffffffff0) + 12 from rfl] at z3
  rw [z0, z1, z2, z3] at x0
  obtain ⟨t6, g6, h6⟩ := loop (f32r_J E s (4 * ((s.r 14).toNat / 4)) _) _ (fun q u hq h => f32r_left E s ha hb _ _ q u hq h) ((s.r 14).toNat - 4 * ((s.r 14).toNat / 4)) (Nat.le_refl _) t5
    ⟨⟨(R5 15 (by decide)).trans (h1.cnt.trans (by simp)), S5, fun q hq => (R5 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega)).trans (h1.regs q hq), ((h1.out.trans o3).trans o4).trans o5⟩, p5, x0⟩
  have hlt6 : (t6.r 15).ult (t6.r 14) = false := by
    rw [h6.cnt, h6.regs 14 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t7, g7, p7, r7, v7, m7⟩ := f32r_two E t6 h6.pc
  rw [hlt6] at p7
  obtain ⟨t8, g8, p8, x8, s8, r8, m8⟩ := f32r_fin E t7 p7
  have S7 := (r7 2 (by decide)).trans h6.sp
  refine ⟨t8, (((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8, p8, ?_, ?_, fun q hq => ?_⟩
  · rw [x8, S7, m7, h6.acc]; rfl
  · rw [m8, m7]; exact h6.out
  · by_cases e : q = 2
    · subst e; rw [s8, S7]; bv_omega
    · rw [r8 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega), r7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega), h6.regs q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega)]

end Ki.Vec
