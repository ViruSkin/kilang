import Ki.Code.Blocks
/-! The loop of `dot` over blocks of 4 bits, RISC-V: the instructions, then what they come to (`dot_q4_rv`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def q4r (E : Env) : Code := [
  (0x0, "d30100f0", fun s => s.vec 4 3 (mk 32 1 fun _ => low (0))),  -- fmv.w.x ft3, zero
  (0x4, "638a0706", fun s => (s.cmp 0 (s.r 15) 0).jump 4 120 fun a b => a == b),  -- beqz a5, 116
  (0x8, "13080001", fun s => s.keep 4 16 16),  -- li a6, 16
  (0xc, "13050000", fun s => s.keep 4 10 0),  -- li a0, 0
  (0x10, "83480600", fun s => s.keep 4 17 ((s.mem (s.r 12)).setWidth 64)),  -- lbu a7, 0(a2)
  (0x14, "93f2f800", fun s => s.keep 4 5 (s.r 17 &&& 0xf)),  -- andi t0, a7, 15
  (0x18, "938282ff", fun s => s.keep 4 5 (s.r 5 + 0xfffffffffffffff8)),  -- addi t0, t0, -8
  (0x1c, "83830600", fun s => s.keep 4 7 ((s.mem (s.r 13)).signExtend 64)),  -- lb t2, 0(a3)
  (0x20, "b3827202", fun s => s.keep 4 5 (s.r 5 * s.r 7)),  -- mul t0, t0, t2
  (0x24, "3b055500", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 5)).signExtend 64)),  -- addw a0, a0, t0
  (0x28, "93d84800", fun s => s.keep 4 17 (s.r 17 >>> 4)),  -- srli a7, a7, 4
  (0x2c, "938888ff", fun s => s.keep 4 17 (s.r 17 + 0xfffffffffffffff8)),  -- addi a7, a7, -8
  (0x30, "83830601", fun s => s.keep 4 7 ((s.mem (s.r 13 + 16)).signExtend 64)),  -- lb t2, 16(a3)
  (0x34, "b3887802", fun s => s.keep 4 17 (s.r 17 * s.r 7)),  -- mul a7, a7, t2
  (0x38, "3b051501", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 17)).signExtend 64)),  -- addw a0, a0, a7
  (0x3c, "13061600", fun s => s.keep 4 12 (s.r 12 + 1)),  -- addi a2, a2, 1
  (0x40, "93861600", fun s => s.keep 4 13 (s.r 13 + 1)),  -- addi a3, a3, 1
  (0x44, "1308f8ff", fun s => s.keep 4 16 (s.r 16 + 0xffffffffffffffff)),  -- addi a6, a6, -1
  (0x48, "e31408fc", fun s => (s.cmp 0 (s.r 16) 0).jump 4 16 fun a b => a != b),  -- bnez a6, -56
  (0x4c, "93860601", fun s => s.keep 4 13 (s.r 13 + 16)),  -- addi a3, a3, 16
  (0x50, "537005d0", fun s => s.vec 4 0 (mk 32 1 fun _ => E.itof (low (s.r 10)))),  -- fcvt.s.w ft0, a0
  (0x54, "87200f00", fun s => s.vec 4 1 (mk 32 1 fun _ => ld s.mem (s.r 30) 4)),  -- flw ft1, 0(t5)
  (0x58, "07210300", fun s => s.vec 4 2 (mk 32 1 fun _ => ld s.mem (s.r 6) 4)),  -- flw ft2, 0(t1)
  (0x5c, "d3f02010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 2) 0))),  -- fmul.s ft1, ft1, ft2
  (0x60, "53f00010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fmul.s ft0, ft1, ft0
  (0x64, "d3f10100", fun s => s.vec 4 3 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 3) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft3, ft3, ft0
  (0x68, "130f4f00", fun s => s.keep 4 30 (s.r 30 + 4)),  -- addi t5, t5, 4
  (0x6c, "13034300", fun s => s.keep 4 6 (s.r 6 + 4)),  -- addi t1, t1, 4
  (0x70, "9387f7ff", fun s => s.keep 4 15 (s.r 15 + 0xffffffffffffffff)),  -- addi a5, a5, -1
  (0x74, "6ff01ff9", fun s => { s with pc := 4 }),  -- j -112
  (0x78, "538501e0", fun s => s.keep 4 10 ((lane 32 (s.v 3) 0).signExtend 64)),  -- fmv.x.w a0, ft3
  (0x7c, "13150502", fun s => s.keep 4 10 (s.r 10 * 4294967296)),  -- slli a0, a0, 32
  (0x80, "13550502", fun s => s.keep 4 10 (s.r 10 >>> 32))]  -- srli a0, a0, 32

theorem q4r_bytes (E : Env) : (q4r E).fits 0 132 = true ∧ ((Ki.Code.ops.find? (·.name = "rv dot-q4")).map (·.code)) = some (q4r E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv dot-q4")).map (·.code)) = some (q4r Env.any).bytes)

theorem q4r_st (E : Env) (s : State) (hp : s.pc = 0x4) : ∃ t, Go (q4r E) s t ∧ (t.pc = if s.r 15 = 0 then 0x78 else 0x8) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : r 15 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem q4r_i0 (E : Env) (s : State) (hp : s.pc = 0x8) : ∃ t, Go (q4r E) s t ∧ (t.pc = 0x10) ∧ (t.r 16 = 16) ∧ (t.r 10 = 0) ∧ (∀ q, q ∉ [10, 16] → t.r q = s.r q) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q4r_i1 (E : Env) (s : State) (hp : s.pc = 0x10) : ∃ t, Go (q4r E) s t ∧ (t.pc = if s.r 16 - 1 = 0 then 0x4c else 0x10) ∧ (t.r 16 = s.r 16 - 1) ∧ (t.r 12 = s.r 12 + 1 ∧ t.r 13 = s.r 13 + 1) ∧ (∀ q, q ∉ [5, 7, 10, 12, 13, 16, 17] → t.r q = s.r q) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 10 = (low (s.r 10) + ((s.mem (s.r 12) &&& 15#8).setWidth 32 - (8 : BitVec 32)) * (s.mem (s.r 13)).signExtend 32 + ((s.mem (s.r 12) >>> 4).setWidth 32 - (8 : BitVec 32)) * (s.mem (s.r 13 + 16)).signExtend 32).signExtend 64) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 15 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : r 16 + 18446744073709551615#64 = r 16 - 1#64 := by bv_omega
    by_cases h : r 16 - 1#64 = 0#64 <;> simp [State.jump, State.cmp, State.keep, put, e, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    bv_omega
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    simp only [low, low_mul, lowb, low_sext (Nat.le_refl 32), nibl64, nibh64, BitVec.signExtend_eq]

structure q4r_I (s : State) (j : Nat) (u : State) : Prop where
  pc : u.pc = if j = 16 then 0x4c else 0x10
  cnt : u.r 16 = BitVec.ofNat 64 (16 - j)
  a : u.r 12 = s.r 12 + BitVec.ofNat 64 j
  b : u.r 13 = s.r 13 + BitVec.ofNat 64 j
  same : Same [5, 7, 10, 12, 13, 16, 17] s u
  v : u.v = s.v
  acc : u.r 10 = (both (fun t => (w4 8) s.mem (s.r 12) t * w8 s.mem (s.r 13) t) j).signExtend 64

theorem q4r_ints (E : Env) (s : State) (hp : s.pc = 8) : ∃ t, Go (q4r E) s t ∧ q4r_I s 16 t := by
  obtain ⟨t0, g0, p0, n0, z0, r0, v0, m0⟩ := q4r_i0 E s hp
  obtain ⟨t, g, h⟩ := loop (q4r_I s) 16 (fun j u hj hu => by
    obtain ⟨t, g, p, c, d, r, v, m, a⟩ := q4r_i1 E u (by rw [hu.pc, ite_eq_right (by omega)])
    have e : u.r 16 - 1 = BitVec.ofNat 64 (16 - (j + 1)) := by rw [hu.cnt]; bv_omega
    have ez : (BitVec.ofNat 64 (16 - (j + 1)) = (0 : W)) ↔ j + 1 = 16 := by
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [h]; rfl
    refine ⟨t, g, ?_, by rw [c, e], by rw [d.1, hu.a]; bv_omega, by rw [d.2, hu.b]; bv_omega, hu.same.trans ⟨m, r⟩, v.trans hu.v, ?_⟩
    · rw [p, e]; simp only [ez]
    · rw [a, hu.acc, hu.a, hu.b, hu.same.mem, low, low_sext (Nat.le_refl 32), BitVec.signExtend_eq]
      have h1 : ¬ j + 16 < 16 := by omega
      simp only [both, isum, w4, w8, hj, h1, ↓reduceIte, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
      try rfl) 16 (Nat.le_refl _) t0
    ⟨p0, n0, by rw [r0 12 (by decide)]; simp, by rw [r0 13 (by decide)]; simp, ⟨m0, fun q hq => r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, v0, by rw [z0]; rfl⟩
  exact ⟨t, g0.trans g, h⟩

theorem q4r_i2 (E : Env) (s : State) (hp : s.pc = 0x4c) : ∃ t, Go (q4r E) s t ∧ (t.pc = 0x50) ∧ (t.r 13 = s.r 13 + 16) ∧ (∀ q, q ∉ [13] → t.r q = s.r q) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q4r_f (E : Env) (s : State) (hp : s.pc = 0x50) : ∃ t, Go (q4r E) s t ∧ (t.pc = 0x4) ∧ (t.r 15 = s.r 15 - 1) ∧ (t.r 30 = s.r 30 + 4 ∧ t.r 6 = s.r 6 + 4) ∧ (∀ q, q ∉ [6, 15, 30] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 3) 0 = E.add32 (lane 32 (s.v 3) 0) (E.mul32 (E.mul32 (ld s.mem (s.r 30) 4) (ld s.mem (s.r 6) 4)) (E.itof (low (s.r 10))))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    bv_omega
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q4r_body (E : Env) : Body (q4r E) E 0x8 0x78 15 3 [(12, 16), (13, 32), (30, 4), (6, 4)] [5, 6, 7, 10, 12, 13, 15, 16, 17, 30] (fun _ => True) (fun m r => E.mul32 (E.mul32 (ld m (r 30) 4) (ld m (r 6) 4)) (E.itof (bsum (w4 8) m (r 12) (r 13)))) := by
  intro s hp _
  obtain ⟨t1, g1, h1⟩ := q4r_ints E s hp
  obtain ⟨t2, g2, p2, x2, r2, v2, m2⟩ := q4r_i2 E t1 h1.pc
  have g1 := g1.trans g2
  have m2 := m2.trans h1.same.mem
  have a2 : t2.r 12 = s.r 12 + 16 := (r2 12 (by decide)).trans h1.a
  have b2 : t2.r 13 = s.r 13 + 32 := by rw [x2, h1.b]; bv_omega
  have c2 := (r2 10 (by decide)).trans h1.acc
  have k2 : ∀ q, q ∉ [5, 7, 10, 12, 13, 16, 17] → t2.r q = s.r q := fun q hq => (r2 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])).trans (h1.same.r q hq)
  have v2 := v2.trans h1.v
  obtain ⟨t3, g3, p3, c3, d3, r3, m3, a3⟩ := q4r_f E t2 p2
  obtain ⟨t4, g4, p4, r4, v4, m4⟩ := q4r_st E t3 p3
  refine ⟨t4, (g1.trans g3).trans g4, by rw [p4, c3, k2 15 (by decide)], by rw [r4, c3, k2 15 (by decide)], fun p hp => ?_, ⟨(m4.trans m3).trans m2, fun q hq => ?_⟩, trivial, ?_⟩
  · rw [r4]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [r3 12 (by decide)]; exact a2
    · rw [r3 13 (by decide)]; exact b2
    · rw [d3.1, k2 30 (by decide)]
    · rw [d3.2, k2 6 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4, r3 q (by simp [hq]), k2 q (by simp [hq])]
  rw [v4, a3, v2, k2 30 (by decide), k2 6 (by decide), m2, c2, low, low_sext (Nat.le_refl 32), BitVec.signExtend_eq]
  rw [both, halves]; rfl

theorem q4r_first (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q4r E) s t ∧ (t.pc = 0x4) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 3) 0 = 0) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl

theorem q4r_fin (E : Env) (s : State) (hp : s.pc = 0x78) : ∃ t, Go (q4r E) s t ∧ (t.pc = 132) ∧ (t.r 10 = wide (lane 32 (s.v 3) 0)) ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, up_down]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

/-- The loop of `dot` over blocks of 4 bits on RISC-V, wherever it is run from: a2 and a3 hold where the first blocks of a and b begin, t5 and t1 where their
scales, a5 how many blocks there are. It comes to its end; a0 is `dotq` of them, whatever the operations on numbers with a point give; the memory is as it was, and
all registers but those of the list and the vectors. -/
theorem dot_q4_rv (E : Env) (s : State) (hp : s.pc = 0) :
    ∃ t, Go (q4r E) s t ∧ t.pc = 132 ∧ t.r 10 = wide (dotq E E.mul32 (w4 8) 16 s.mem (s.r 12) (s.r 13) (s.r 30) (s.r 6) (s.r 15).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [5, 6, 7, 10, 12, 13, 15, 16, 17, 30] → t.r q = s.r q := by
  have hv : ∀ (m : W → BitVec 8) (r r' : Nat → W), (∀ p ∈ ([(12, 16), (13, 32), (30, 4), (6, 4)] : Moves), r p.1 = r' p.1) → E.mul32 (E.mul32 (ld m (r 30) 4) (ld m (r 6) 4)) (E.itof (bsum (w4 8) m (r 12) (r 13))) = E.mul32 (E.mul32 (ld m (r' 30) 4) (ld m (r' 6) 4)) (E.itof (bsum (w4 8) m (r' 12) (r' 13))) := fun m r r' h => by
    have a := h (12, 16) (by simp); have b := h (13, 32) (by simp); have c := h (30, 4) (by simp); have d := h (6, 4) (by simp)
    simp only at a b c d
    rw [a, b, c, d]
  have hmv : ∀ p ∈ ([(12, 16), (13, 32), (30, 4), (6, 4)] : Moves), ([(12, 16), (13, 32), (30, 4), (6, 4)] : Moves).lookup p.1 = some p.2 := by decide
  obtain ⟨u0, g0, p0, r0, m0, z0⟩ := q4r_first E s hp
  obtain ⟨u, g1, p1, r1, v1, m1⟩ := q4r_st E u0 p0
  have e := r1.trans r0
  obtain ⟨w, g2, p2, k2, z2⟩ := outer (q4r_body E) hv hmv u (by rw [p1, r1]) trivial
  obtain ⟨z, g3, p3, x3, r3, m3⟩ := q4r_fin E w p2
  refine ⟨z, ((g0.trans g1).trans g2).trans g3, p3, ?_, by rw [m3, k2.mem, m1, m0], fun q hq => ?_⟩
  · rw [x3, z2, v1, z0, e, m1, m0]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), e]

end Ki.Vec
