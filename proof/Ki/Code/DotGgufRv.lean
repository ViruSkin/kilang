import Ki.Code.Gguf
/-! The loop of `dot` over blocks of a GGUF file, RISC-V: the instructions, then what they come to (`dot_gguf_rv`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 2000
namespace Ki.Vec

def ggr (E : Env) : Code := [
  (0x0, "d30100f0", fun s => s.vec 4 3 (mk 32 1 fun _ => low (0))),  -- fmv.w.x ft3, zero
  (0x4, "37088077", fun s => s.keep 4 16 0x77800000),  -- lui a6, 489472
  (0x8, "530208f0", fun s => s.vec 4 4 (mk 32 1 fun _ => low (s.r 16))),  -- fmv.w.x ft4, a6
  (0xc, "638c0716", fun s => (s.cmp 0 (s.r 15) 0).jump 4 388 fun a b => a == b),  -- beqz a5, 376
  (0x10, "03480600", fun s => s.keep 4 16 ((s.mem (s.r 12)).setWidth 64)),  -- lbu a6, 0(a2)
  (0x14, "83081600", fun s => s.keep 4 17 ((s.mem (s.r 12 + 1)).signExtend 64)),  -- lb a7, 1(a2)
  (0x18, "93988800", fun s => s.keep 4 17 (s.r 17 * 256)),  -- slli a7, a7, 8
  (0x1c, "b3e80801", fun s => s.keep 4 17 (s.r 17 ||| s.r 16)),  -- or a7, a7, a6
  (0x20, "13981803", fun s => s.keep 4 16 (s.r 17 * 562949953421312)),  -- slli a6, a7, 49
  (0x24, "13584802", fun s => s.keep 4 16 (s.r 16 >>> 36)),  -- srli a6, a6, 36
  (0x28, "d30008f0", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 16))),  -- fmv.w.x ft1, a6
  (0x2c, "d3f04010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 4) 0))),  -- fmul.s ft1, ft1, ft4
  (0x30, "b702800f", fun s => s.keep 4 5 0xf800000),  -- lui t0, 63488
  (0x34, "63685800", fun s => (s.cmp 0 (s.r 16) (s.r 5)).jump 4 68 fun a b => a.ult b),  -- bltu a6, t0, 16
  (0x38, "b702807f", fun s => s.keep 4 5 0x7f800000),  -- lui t0, 522240
  (0x3c, "33685800", fun s => s.keep 4 16 (s.r 16 ||| s.r 5)),  -- or a6, a6, t0
  (0x40, "d30008f0", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 16))),  -- fmv.w.x ft1, a6
  (0x44, "538108f0", fun s => s.vec 4 2 (mk 32 1 fun _ => low (s.r 17))),  -- fmv.w.x ft2, a7
  (0x48, "d3802020", fun s => s.vec 4 1 (mk 32 1 fun _ => lane 32 (s.v 1) 0 &&& 0x7fffffff ||| lane 32 (s.v 2) 0 &&& 0x80000000)),  -- fsgnj.s ft1, ft1, ft2
  (0x4c, "13050000", fun s => s.keep 4 10 0),  -- li a0, 0
  (0x50, "93028000", fun s => s.keep 4 5 8),  -- li t0, 8
  (0x54, "63825e06", fun s => (s.cmp 0 (s.r 29) (s.r 5)).jump 4 184 fun a b => a == b),  -- beq t4, t0, 100
  (0x58, "b305e601", fun s => s.keep 4 11 (s.r 12 + s.r 30)),  -- add a1, a2, t5
  (0x5c, "938505ff", fun s => s.keep 4 11 (s.r 11 + 0xfffffffffffffff0)),  -- addi a1, a1, -16
  (0x60, "13080001", fun s => s.keep 4 16 16),  -- li a6, 16
  (0x64, "130e8000", fun s => s.keep 4 28 8),  -- li t3, 8
  (0x68, "93022000", fun s => s.keep 4 5 2),  -- li t0, 2
  (0x6c, "63845e00", fun s => (s.cmp 0 (s.r 29) (s.r 5)).jump 4 116 fun a b => a == b),  -- beq t4, t0, 8
  (0x70, "130e0000", fun s => s.keep 4 28 0),  -- li t3, 0
  (0x74, "83c80500", fun s => s.keep 4 17 ((s.mem (s.r 11)).setWidth 64)),  -- lbu a7, 0(a1)
  (0x78, "93f2f800", fun s => s.keep 4 5 (s.r 17 &&& 0xf)),  -- andi t0, a7, 15
  (0x7c, "b382c241", fun s => s.keep 4 5 (s.r 5 - s.r 28)),  -- sub t0, t0, t3
  (0x80, "83830600", fun s => s.keep 4 7 ((s.mem (s.r 13)).signExtend 64)),  -- lb t2, 0(a3)
  (0x84, "b3827202", fun s => s.keep 4 5 (s.r 5 * s.r 7)),  -- mul t0, t0, t2
  (0x88, "3b055500", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 5)).signExtend 64)),  -- addw a0, a0, t0
  (0x8c, "93d84800", fun s => s.keep 4 17 (s.r 17 >>> 4)),  -- srli a7, a7, 4
  (0x90, "b388c841", fun s => s.keep 4 17 (s.r 17 - s.r 28)),  -- sub a7, a7, t3
  (0x94, "83830601", fun s => s.keep 4 7 ((s.mem (s.r 13 + 16)).signExtend 64)),  -- lb t2, 16(a3)
  (0x98, "b3887802", fun s => s.keep 4 17 (s.r 17 * s.r 7)),  -- mul a7, a7, t2
  (0x9c, "3b051501", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 17)).signExtend 64)),  -- addw a0, a0, a7
  (0xa0, "93851500", fun s => s.keep 4 11 (s.r 11 + 1)),  -- addi a1, a1, 1
  (0xa4, "93861600", fun s => s.keep 4 13 (s.r 13 + 1)),  -- addi a3, a3, 1
  (0xa8, "1308f8ff", fun s => s.keep 4 16 (s.r 16 + 0xffffffffffffffff)),  -- addi a6, a6, -1
  (0xac, "e31408fc", fun s => (s.cmp 0 (s.r 16) 0).jump 4 116 fun a b => a != b),  -- bnez a6, -56
  (0xb0, "93860601", fun s => s.keep 4 13 (s.r 13 + 16)),  -- addi a3, a3, 16
  (0xb4, "6f00c002", fun s => { s with pc := 224 }),  -- j 44
  (0xb8, "93052600", fun s => s.keep 4 11 (s.r 12 + 2)),  -- addi a1, a2, 2
  (0xbc, "13080002", fun s => s.keep 4 16 32),  -- li a6, 32
  (0xc0, "83880500", fun s => s.keep 4 17 ((s.mem (s.r 11)).signExtend 64)),  -- lb a7, 0(a1)
  (0xc4, "83820600", fun s => s.keep 4 5 ((s.mem (s.r 13)).signExtend 64)),  -- lb t0, 0(a3)
  (0xc8, "b3885802", fun s => s.keep 4 17 (s.r 17 * s.r 5)),  -- mul a7, a7, t0
  (0xcc, "3b051501", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 17)).signExtend 64)),  -- addw a0, a0, a7
  (0xd0, "93851500", fun s => s.keep 4 11 (s.r 11 + 1)),  -- addi a1, a1, 1
  (0xd4, "93861600", fun s => s.keep 4 13 (s.r 13 + 1)),  -- addi a3, a3, 1
  (0xd8, "1308f8ff", fun s => s.keep 4 16 (s.r 16 + 0xffffffffffffffff)),  -- addi a6, a6, -1
  (0xdc, "e31208fe", fun s => (s.cmp 0 (s.r 16) 0).jump 4 192 fun a b => a != b),  -- bnez a6, -28
  (0xe0, "537005d0", fun s => s.vec 4 0 (mk 32 1 fun _ => E.itof (low (s.r 10)))),  -- fcvt.s.w ft0, a0
  (0xe4, "07210300", fun s => s.vec 4 2 (mk 32 1 fun _ => ld s.mem (s.r 6) 4)),  -- flw ft2, 0(t1)
  (0xe8, "93023000", fun s => s.keep 4 5 3),  -- li t0, 3
  (0xec, "63805e02", fun s => (s.cmp 0 (s.r 29) (s.r 5)).jump 4 268 fun a b => a == b),  -- beq t4, t0, 32
  (0xf0, "d3f02010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 2) 0))),  -- fmul.s ft1, ft1, ft2
  (0xf4, "53f00010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fmul.s ft0, ft1, ft0
  (0xf8, "d3f10100", fun s => s.vec 4 3 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 3) 0) (lane 32 (s.v 0) 0))),  -- fadd.s ft3, ft3, ft0
  (0xfc, "3306e601", fun s => s.keep 4 12 (s.r 12 + s.r 30)),  -- add a2, a2, t5
  (0x100, "13034300", fun s => s.keep 4 6 (s.r 6 + 4)),  -- addi t1, t1, 4
  (0x104, "9387f7ff", fun s => s.keep 4 15 (s.r 15 + 0xffffffffffffffff)),  -- addi a5, a5, -1
  (0x108, "6ff05ff0", fun s => { s with pc := 12 }),  -- j -252
  (0x10c, "53f00010", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0))),  -- fmul.s ft0, ft1, ft0
  (0x110, "13050000", fun s => s.keep 4 10 0),  -- li a0, 0
  (0x114, "13080002", fun s => s.keep 4 16 32),  -- li a6, 32
  (0x118, "9386f6ff", fun s => s.keep 4 13 (s.r 13 + 0xffffffffffffffff)),  -- addi a3, a3, -1
  (0x11c, "83820600", fun s => s.keep 4 5 ((s.mem (s.r 13)).signExtend 64)),  -- lb t0, 0(a3)
  (0x120, "3b055500", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 5)).signExtend 64)),  -- addw a0, a0, t0
  (0x124, "1308f8ff", fun s => s.keep 4 16 (s.r 16 + 0xffffffffffffffff)),  -- addi a6, a6, -1
  (0x128, "e31808fe", fun s => (s.cmp 0 (s.r 16) 0).jump 4 280 fun a b => a != b),  -- bnez a6, -16
  (0x12c, "93860602", fun s => s.keep 4 13 (s.r 13 + 32)),  -- addi a3, a3, 32
  (0x130, "03482600", fun s => s.keep 4 16 ((s.mem (s.r 12 + 2)).setWidth 64)),  -- lbu a6, 2(a2)
  (0x134, "83083600", fun s => s.keep 4 17 ((s.mem (s.r 12 + 3)).signExtend 64)),  -- lb a7, 3(a2)
  (0x138, "93988800", fun s => s.keep 4 17 (s.r 17 * 256)),  -- slli a7, a7, 8
  (0x13c, "b3e80801", fun s => s.keep 4 17 (s.r 17 ||| s.r 16)),  -- or a7, a7, a6
  (0x140, "13981803", fun s => s.keep 4 16 (s.r 17 * 562949953421312)),  -- slli a6, a7, 49
  (0x144, "13584802", fun s => s.keep 4 16 (s.r 16 >>> 36)),  -- srli a6, a6, 36
  (0x148, "d30008f0", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 16))),  -- fmv.w.x ft1, a6
  (0x14c, "d3f04010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 4) 0))),  -- fmul.s ft1, ft1, ft4
  (0x150, "b702800f", fun s => s.keep 4 5 0xf800000),  -- lui t0, 63488
  (0x154, "63685800", fun s => (s.cmp 0 (s.r 16) (s.r 5)).jump 4 356 fun a b => a.ult b),  -- bltu a6, t0, 16
  (0x158, "b702807f", fun s => s.keep 4 5 0x7f800000),  -- lui t0, 522240
  (0x15c, "33685800", fun s => s.keep 4 16 (s.r 16 ||| s.r 5)),  -- or a6, a6, t0
  (0x160, "d30008f0", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 16))),  -- fmv.w.x ft1, a6
  (0x164, "93980801", fun s => s.keep 4 17 (s.r 17 * 65536)),  -- slli a7, a7, 16
  (0x168, "d38208f0", fun s => s.vec 4 5 (mk 32 1 fun _ => low (s.r 17))),  -- fmv.w.x ft5, a7
  (0x16c, "d3805020", fun s => s.vec 4 1 (mk 32 1 fun _ => lane 32 (s.v 1) 0 &&& 0x7fffffff ||| lane 32 (s.v 5) 0 &&& 0x80000000)),  -- fsgnj.s ft1, ft1, ft5
  (0x170, "d37205d0", fun s => s.vec 4 5 (mk 32 1 fun _ => E.itof (low (s.r 10)))),  -- fcvt.s.w ft5, a0
  (0x174, "d3f05010", fun s => s.vec 4 1 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 5) 0))),  -- fmul.s ft1, ft1, ft5
  (0x178, "53701000", fun s => s.vec 4 0 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0))),  -- fadd.s ft0, ft0, ft1
  (0x17c, "53700110", fun s => s.vec 4 0 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 2) 0) (lane 32 (s.v 0) 0))),  -- fmul.s ft0, ft2, ft0
  (0x180, "6ff09ff7", fun s => { s with pc := 248 }),  -- j -136
  (0x184, "538501e0", fun s => s.keep 4 10 ((lane 32 (s.v 3) 0).signExtend 64)),  -- fmv.x.w a0, ft3
  (0x188, "13150502", fun s => s.keep 4 10 (s.r 10 * 4294967296)),  -- slli a0, a0, 32
  (0x18c, "13550502", fun s => s.keep 4 10 (s.r 10 >>> 32))]  -- srli a0, a0, 32

theorem ggr_bytes (E : Env) : (ggr E).fits 0 400 = true ∧ ((Ki.Code.ops.find? (·.name = "rv dot-gguf")).map (·.code)) = some (ggr E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv dot-gguf")).map (·.code)) = some (ggr Env.any).bytes)

theorem ggr_i (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0xc) ∧ (∀ q, q ∉ [16] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 3) 0 = 0) ∧ (lane 32 (t.v 4) 0 = 0x77800000#32) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl

theorem ggr_st (E : Env) (s : State) (hp : s.pc = 0xc) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 15 = 0 then 0x184 else 0x10) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem ggr_c1 (E : Env) (s : State) (h4 : lane 32 (s.v 4) 0 = 0x77800000#32) (hp : s.pc = 0x10) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x30) ∧ (t.r 16 = wide (((ld s.mem (s.r 12) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (t.r 17 = (ld s.mem (s.r 12) 2).signExtend 64) ∧ (∀ q, q ∉ [16, 17] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 2, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 1) 0 = E.mul32 (((ld s.mem (s.r 12) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · have e := half_sext m (r 12)
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e, up49]
  · have e := half_sext m (r 12)
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · have e := half_sext m (r 12)
    simp only at h4
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e, up49, h4, low_wide']

theorem ggr_c2 (E : Env) (s : State) (hp : s.pc = 0x30) : ∃ t, Go (ggr E) s t ∧ (t.pc = if (s.r 16).ult 0xf800000#64 = true then 0x44 else 0x38) ∧ (∀ q, q ∉ [5] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (r 16).ult 0xf800000#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_c3 (E : Env) (s : State) (hp : s.pc = 0x38) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x44) ∧ (∀ q, q ∉ [5, 16] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 2, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 1) 0 = low (s.r 16) ||| 0x7f800000#32) := by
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
    simp only [low, BitVec.setWidth_or]
    rfl

theorem ggr_c4 (E : Env) (s : State) (hp : s.pc = 0x44) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x4c) ∧ (∀ q, q ∉ [17] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 1) 0 = lane 32 (s.v 1) 0 &&& 0x7fffffff#32 ||| low (s.r 17) &&& 0x80000000#32) := by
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
    rfl

theorem ggr_c (E : Env) (s : State) (h4 : lane 32 (s.v 4) 0 = 0x77800000#32) (hp : s.pc = 0x10) : ∃ t, Go (ggr E) s t ∧ t.pc = 0x4c ∧ (∀ q, q ∉ [5, 16, 17] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 3, 4], t.v q = s.v q) ∧ lane 32 (t.v 1) 0 = soft' E (ld s.mem (s.r 12) 2) := by
  obtain ⟨t1, g1, p1, a1, b1, r1, m1, v1, c1⟩ := ggr_c1 E s h4 hp
  obtain ⟨t2, g2, p2, r2, m2, v2⟩ := ggr_c2 E t1 p1
  have wk : ∀ q, q ∈ [0, 3, 4] → q ∈ [0, 2, 3, 4] := by decide
  rw [a1, show (wide (((ld s.mem (s.r 12) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)).ult 0xf800000#64 = (((ld s.mem (s.r 12) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from wide_ult (((ld s.mem (s.r 12) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p2
  by_cases c : (((ld s.mem (s.r 12) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t4, g4, p4, r4, m4, v4, c4⟩ := ggr_c4 E t2 (by rw [p2, ite_eq_left c])
    refine ⟨t4, (g1.trans g2).trans g4, p4, fun q hq => ?_, (m4.trans m2).trans m1, fun q hq => by rw [v4 q hq, v2, v1 q (wk q hq)], ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c4, r2 17 (by decide), b1, v2, c1, sgn0]; exact soft_eq' E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := ggr_c3 E t2 (by rw [p2, ite_eq_right c])
    obtain ⟨t4, g4, p4, r4, m4, v4, c4⟩ := ggr_c4 E t3 p3
    refine ⟨t4, ((g1.trans g2).trans g3).trans g4, p4, fun q hq => ?_, ((m4.trans m3).trans m2).trans m1, fun q hq => by rw [v4 q hq, v3 q (wk q hq), v2, v1 q (wk q hq)], ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4 q (by simp [hq]), r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c4, r3 17 (by decide), r2 17 (by decide), b1, c3, r2 16 (by decide), a1, low_wide', sgn0]; exact soft_eq' E _ _ (by rw [ite_eq_right c])

theorem ggr_d1 (E : Env) (s : State) (h4 : lane 32 (s.v 4) 0 = 0x77800000#32) (hp : s.pc = 0x130) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x150) ∧ (t.r 16 = wide (((ld s.mem (s.r 12 + 2) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (t.r 17 = (ld s.mem (s.r 12 + 2) 2).signExtend 64) ∧ (∀ q, q ∉ [16, 17] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 2, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 1) 0 = E.mul32 (((ld s.mem (s.r 12 + 2) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · have e := half_sext m (r 12 + 2)
    have e3 : r 12 + 2 + 1 = r 12 + 3 := by bv_omega
    rw [e3] at e
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e, up49]
  · have e := half_sext m (r 12 + 2)
    have e3 : r 12 + 2 + 1 = r 12 + 3 := by bv_omega
    rw [e3] at e
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · have e := half_sext m (r 12 + 2)
    have e3 : r 12 + 2 + 1 = r 12 + 3 := by bv_omega
    rw [e3] at e
    simp only at h4
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e, up49, h4, low_wide']

theorem ggr_d2 (E : Env) (s : State) (hp : s.pc = 0x150) : ∃ t, Go (ggr E) s t ∧ (t.pc = if (s.r 16).ult 0xf800000#64 = true then 0x164 else 0x158) ∧ (∀ q, q ∉ [5] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (r 16).ult 0xf800000#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_d3 (E : Env) (s : State) (hp : s.pc = 0x158) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x164) ∧ (∀ q, q ∉ [5, 16] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 2, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 1) 0 = low (s.r 16) ||| 0x7f800000#32) := by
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
    simp only [low, BitVec.setWidth_or]
    rfl

theorem ggr_d4 (E : Env) (s : State) (hp : s.pc = 0x164) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x170) ∧ (∀ q, q ∉ [17] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 2, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 1) 0 = lane 32 (s.v 1) 0 &&& 0x7fffffff#32 ||| low (s.r 17 * (65536 : BitVec 64)) &&& 0x80000000#32) := by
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

theorem ggr_d (E : Env) (s : State) (h4 : lane 32 (s.v 4) 0 = 0x77800000#32) (hp : s.pc = 0x130) : ∃ t, Go (ggr E) s t ∧ t.pc = 0x170 ∧ (∀ q, q ∉ [5, 16, 17] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 2, 3, 4], t.v q = s.v q) ∧ lane 32 (t.v 1) 0 = soft' E (ld s.mem (s.r 12 + 2) 2) := by
  obtain ⟨t1, g1, p1, a1, b1, r1, m1, v1, c1⟩ := ggr_d1 E s h4 hp
  obtain ⟨t2, g2, p2, r2, m2, v2⟩ := ggr_d2 E t1 p1
  have wk : ∀ q, q ∈ [0, 2, 3, 4] → q ∈ [0, 2, 3, 4] := by decide
  rw [a1, show (wide (((ld s.mem (s.r 12 + 2) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)).ult 0xf800000#64 = (((ld s.mem (s.r 12 + 2) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from wide_ult (((ld s.mem (s.r 12 + 2) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p2
  by_cases c : (((ld s.mem (s.r 12 + 2) 2) &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t4, g4, p4, r4, m4, v4, c4⟩ := ggr_d4 E t2 (by rw [p2, ite_eq_left c])
    refine ⟨t4, (g1.trans g2).trans g4, p4, fun q hq => ?_, (m4.trans m2).trans m1, fun q hq => by rw [v4 q hq, v2, v1 q (wk q hq)], ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c4, r2 17 (by decide), b1, v2, c1, sgn16]; exact soft_eq' E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := ggr_d3 E t2 (by rw [p2, ite_eq_right c])
    obtain ⟨t4, g4, p4, r4, m4, v4, c4⟩ := ggr_d4 E t3 p3
    refine ⟨t4, ((g1.trans g2).trans g3).trans g4, p4, fun q hq => ?_, ((m4.trans m3).trans m2).trans m1, fun q hq => by rw [v4 q hq, v3 q (wk q hq), v2, v1 q (wk q hq)], ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4 q (by simp [hq]), r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c4, r3 17 (by decide), r2 17 (by decide), b1, c3, r2 16 (by decide), a1, low_wide', sgn16]; exact soft_eq' E _ _ (by rw [ite_eq_right c])

theorem ggr_w (E : Env) (s : State) (hp : s.pc = 0x4c) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 29 = 8 then 0xb8 else 0x58) ∧ (t.r 10 = 0) ∧ (∀ q, q ∉ [5, 10] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 29 = 8 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_n1 (E : Env) (s : State) (hp : s.pc = 0x58) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 29 = 2 then 0x74 else 0x70) ∧ (t.r 11 = s.r 12 + s.r 30 + 0xfffffffffffffff0 ∧ t.r 16 = 16 ∧ t.r 28 = 8) ∧ (∀ q, q ∉ [5, 11, 16, 28] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 29 = 2 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_n2 (E : Env) (s : State) (hp : s.pc = 0x70) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x74) ∧ (t.r 28 = 0) ∧ (∀ q, q ∉ [28] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem ggr_e1 (E : Env) (s : State) (hp : s.pc = 0xb8) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0xc0) ∧ (t.r 11 = s.r 12 + 2 ∧ t.r 16 = 32) ∧ (∀ q, q ∉ [11, 16] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_n (E : Env) (s : State) (hp : s.pc = 0x74) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 16 - 1 = 0 then 0xb0 else 0x74) ∧ (t.r 16 = s.r 16 - 1) ∧ (t.r 11 = s.r 11 + 1 ∧ t.r 13 = s.r 13 + 1) ∧ (∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17] → t.r q = s.r q) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 10 = (low (s.r 10) + ((s.mem (s.r 11) &&& 15#8).setWidth 32 - low (s.r 28)) * (s.mem (s.r 13)).signExtend 32 + ((s.mem (s.r 11) >>> 4).setWidth 32 - low (s.r 28)) * (s.mem (s.r 13 + 16)).signExtend 32).signExtend 64) := by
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
    try simp only [low_s32, low_s8, low_mul', low_sub, lowl, lowh]

structure ggr_nI (z : BitVec 32) (s : State) (j : Nat) (u : State) : Prop where
  pc : u.pc = if j = 16 then 0xb0 else 0x74
  cnt : u.r 16 = BitVec.ofNat 64 (16 - j)
  p : u.r 11 = s.r 11 + BitVec.ofNat 64 j ∧ u.r 13 = s.r 13 + BitVec.ofNat 64 j
  same : Same [5, 7, 10, 11, 13, 16, 17] s u
  v : u.v = s.v
  acc : u.r 10 = (both (fun t => w4 z s.mem (s.r 11) t * w8 s.mem (s.r 13) t) j).signExtend 64
theorem ggr_ns (E : Env) (s : State) (h16 : s.r 16 = 16) (h10 : s.r 10 = 0) (z : BitVec 32) (h28 : low (s.r 28) = z) (hp : s.pc = 0x74) : ∃ t, Go (ggr E) s t ∧ ggr_nI z s 16 t := by
  refine loop (ggr_nI z s) 16 (fun j u hj hu => ?_) 16 (Nat.le_refl _) s ⟨hp, h16, by simp, Same.refl _ s, rfl, by rw [h10]; rfl⟩
  obtain ⟨t, g, p, c, d, r, v, m, a⟩ := ggr_n E u (by rw [hu.pc, ite_eq_right (by omega)])
  have e : u.r 16 - 1 = BitVec.ofNat 64 (16 - (j + 1)) := by rw [hu.cnt]; bv_omega
  have ez : (BitVec.ofNat 64 (16 - (j + 1)) = (0 : W)) ↔ j + 1 = 16 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]; rfl
  have hq := hu.p
  refine ⟨t, g, ?_, by rw [c, e], ?_, hu.same.trans ⟨m, r⟩, v.trans hu.v, ?_⟩
  · rw [p, e]; simp only [ez]
  · refine ⟨?_, ?_⟩ <;> bv_omega
  · rw [a, hu.acc, hq.1, hq.2, hu.same.mem, hu.same.r 28 (by decide), h28, low_s32]
    have h1 : ¬ j + 16 < 16 := by omega
    simp only [both, isum, w4, w8, hj, h1, ↓reduceIte, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
    try rfl

theorem ggr_b (E : Env) (s : State) (hp : s.pc = 0xc0) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 16 - 1 = 0 then 0xe0 else 0xc0) ∧ (t.r 16 = s.r 16 - 1) ∧ (t.r 11 = s.r 11 + 1 ∧ t.r 13 = s.r 13 + 1) ∧ (∀ q, q ∉ [5, 10, 11, 13, 16, 17] → t.r q = s.r q) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 10 = (low (s.r 10) + (s.mem (s.r 11)).signExtend 32 * (s.mem (s.r 13)).signExtend 32).signExtend 64) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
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
    try simp only [low_s32, low_s8, low_mul', low_sub, lowl, lowh]

structure ggr_bI (s : State) (j : Nat) (u : State) : Prop where
  pc : u.pc = if j = 32 then 0xe0 else 0xc0
  cnt : u.r 16 = BitVec.ofNat 64 (32 - j)
  p : u.r 11 = s.r 11 + BitVec.ofNat 64 j ∧ u.r 13 = s.r 13 + BitVec.ofNat 64 j
  same : Same [5, 10, 11, 13, 16, 17] s u
  v : u.v = s.v
  acc : u.r 10 = (isum (fun t => w8 s.mem (s.r 11) t * w8 s.mem (s.r 13) t) j).signExtend 64
theorem ggr_bs (E : Env) (s : State) (h16 : s.r 16 = 32) (h10 : s.r 10 = 0) (hp : s.pc = 0xc0) : ∃ t, Go (ggr E) s t ∧ ggr_bI s 32 t := by
  refine loop (ggr_bI s) 32 (fun j u hj hu => ?_) 32 (Nat.le_refl _) s ⟨hp, h16, by simp, Same.refl _ s, rfl, by rw [h10]; rfl⟩
  obtain ⟨t, g, p, c, d, r, v, m, a⟩ := ggr_b E u (by rw [hu.pc, ite_eq_right (by omega)])
  have e : u.r 16 - 1 = BitVec.ofNat 64 (32 - (j + 1)) := by rw [hu.cnt]; bv_omega
  have ez : (BitVec.ofNat 64 (32 - (j + 1)) = (0 : W)) ↔ j + 1 = 32 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]; rfl
  have hq := hu.p
  refine ⟨t, g, ?_, by rw [c, e], ?_, hu.same.trans ⟨m, r⟩, v.trans hu.v, ?_⟩
  · rw [p, e]; simp only [ez]
  · refine ⟨?_, ?_⟩ <;> bv_omega
  · rw [a, hu.acc, hq.1, hq.2, hu.same.mem, low_s32]; rfl

theorem ggr_u (E : Env) (s : State) (hp : s.pc = 0x118) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 16 - 1 = 0 then 0x12c else 0x118) ∧ (t.r 16 = s.r 16 - 1) ∧ (t.r 13 = s.r 13 - 1) ∧ (∀ q, q ∉ [5, 10, 13, 16] → t.r q = s.r q) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 10 = (low (s.r 10) + (s.mem (s.r 13 - 1)).signExtend 32).signExtend 64) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : r 16 + 18446744073709551615#64 = r 16 - 1#64 := by bv_omega
    by_cases h : r 16 - 1#64 = 0#64 <;> simp [State.jump, State.cmp, State.keep, put, e, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    bv_omega
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    bv_omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl
  · have e : r 13 + 0xffffffffffffffff = r 13 - 1 := by bv_omega
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, e]
    try simp only [low_s32, low_s8, low_mul', low_sub, lowl, lowh]

structure ggr_uI (s : State) (j : Nat) (u : State) : Prop where
  pc : u.pc = if j = 32 then 0x12c else 0x118
  cnt : u.r 16 = BitVec.ofNat 64 (32 - j)
  p : u.r 13 = s.r 13 - BitVec.ofNat 64 j
  same : Same [5, 10, 13, 16] s u
  v : u.v = s.v
  acc : u.r 10 = (isum (fun t => w8 s.mem (s.r 13 - 32) (31 - t)) j).signExtend 64
theorem ggr_us (E : Env) (s : State) (h16 : s.r 16 = 32) (h10 : s.r 10 = 0) (hp : s.pc = 0x118) : ∃ t, Go (ggr E) s t ∧ ggr_uI s 32 t := by
  refine loop (ggr_uI s) 32 (fun j u hj hu => ?_) 32 (Nat.le_refl _) s ⟨hp, h16, by simp, Same.refl _ s, rfl, by rw [h10]; rfl⟩
  obtain ⟨t, g, p, c, d, r, v, m, a⟩ := ggr_u E u (by rw [hu.pc, ite_eq_right (by omega)])
  have e : u.r 16 - 1 = BitVec.ofNat 64 (32 - (j + 1)) := by rw [hu.cnt]; bv_omega
  have ez : (BitVec.ofNat 64 (32 - (j + 1)) = (0 : W)) ↔ j + 1 = 32 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]; rfl
  have hq := hu.p
  refine ⟨t, g, ?_, by rw [c, e], ?_, hu.same.trans ⟨m, r⟩, v.trans hu.v, ?_⟩
  · rw [p, e]; simp only [ez]
  · skip <;> bv_omega
  · rw [a, hu.acc, hq, hu.same.mem, low_s32]
    have e : s.r 13 - BitVec.ofNat 64 j - 1 = s.r 13 - 32 + BitVec.ofNat 64 (31 - j) := by bv_omega
    rw [e]; rfl

theorem ggr_n3 (E : Env) (s : State) (hp : s.pc = 0xb0) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0xe0) ∧ (t.r 13 = s.r 13 + 16) ∧ (∀ q, q ∉ [13] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_s2 (E : Env) (s : State) (h29 : s.r 29 = 2) (h30 : s.r 30 = 18) (hp : s.pc = 0x4c) : ∃ t, Go (ggr E) s t ∧ t.pc = 0xe0 ∧ low (t.r 10) = bsum (w4 8) s.mem (s.r 12 + 2) (s.r 13) ∧ t.r 13 = s.r 13 + 32 ∧ (∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17, 28] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := by
  obtain ⟨t0, g0, p0, a0, r0, m0, v0⟩ := ggr_w E s hp
  obtain ⟨t1, g1, p1, c1, r1, m1, v1⟩ := ggr_n1 E t0 (by rw [p0, h29]; rfl)
  let t1' := t1
  have g1' : Go (ggr E) t1 t1' := .refl _
  have p1' : t1'.pc = 0x74 := by show t1.pc = _; rw [p1, r0 29 (by decide), h29]; rfl
  have r1' : ∀ q, q ∉ [28] → t1'.r q = t1.r q := fun _ _ => rfl
  have m1' : t1'.mem = t1.mem := rfl
  have v1' : t1'.v = t1.v := rfl
  have e28 : low (t1'.r 28) = 8 := by show low (t1.r 28) = _; rw [c1.2.2]; rfl
  obtain ⟨t2, g2, h2⟩ := ggr_ns E t1' (by rw [r1' 16 (by decide)]; exact c1.2.1) (by rw [r1' 10 (by decide), r1 10 (by decide)]; exact a0) 8 e28 p1'
  obtain ⟨t3, g3, p3, c3, r3, m3, v3⟩ := ggr_n3 E t2 h2.pc
  have m := (m1'.trans m1).trans m0
  have e11 : t1'.r 11 = s.r 12 + 2 := by rw [r1' 11 (by decide), c1.1, r0 12 (by decide), r0 30 (by decide), h30]; bv_omega
  have e13 : t1'.r 13 = s.r 13 := by rw [r1' 13 (by decide), r1 13 (by decide), r0 13 (by decide)]
  refine ⟨t3, (((g0.trans g1).trans g1').trans g2).trans g3, p3, ?_, ?_, fun q hq => ?_, (m3.trans h2.same.mem).trans m, (((v3.trans h2.v).trans v1').trans v1).trans v0⟩
  · rw [r3 10 (by decide), h2.acc, m, e11, e13, low_s32]; exact halves (fun t => (w4 8) s.mem (s.r 12 + 2) t * w8 s.mem (s.r 13) t)
  · rw [c3, h2.p.2, e13]; bv_omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), h2.same.r q (by simp [hq]), r1' q (by simp [hq]), r1 q (by simp [hq]), r0 q (by simp [hq])]

theorem ggr_s3 (E : Env) (s : State) (h29 : s.r 29 = 3) (h30 : s.r 30 = 20) (hp : s.pc = 0x4c) : ∃ t, Go (ggr E) s t ∧ t.pc = 0xe0 ∧ low (t.r 10) = bsum (w4 0) s.mem (s.r 12 + 4) (s.r 13) ∧ t.r 13 = s.r 13 + 32 ∧ (∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17, 28] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := by
  obtain ⟨t0, g0, p0, a0, r0, m0, v0⟩ := ggr_w E s hp
  obtain ⟨t1, g1, p1, c1, r1, m1, v1⟩ := ggr_n1 E t0 (by rw [p0, h29]; rfl)
  obtain ⟨t1', g1', p1', c1', r1', m1', v1'⟩ := ggr_n2 E t1 (by rw [p1, r0 29 (by decide), h29]; rfl)
  have e28 : low (t1'.r 28) = 0 := by rw [c1']; rfl
  obtain ⟨t2, g2, h2⟩ := ggr_ns E t1' (by rw [r1' 16 (by decide)]; exact c1.2.1) (by rw [r1' 10 (by decide), r1 10 (by decide)]; exact a0) 0 e28 p1'
  obtain ⟨t3, g3, p3, c3, r3, m3, v3⟩ := ggr_n3 E t2 h2.pc
  have m := (m1'.trans m1).trans m0
  have e11 : t1'.r 11 = s.r 12 + 4 := by rw [r1' 11 (by decide), c1.1, r0 12 (by decide), r0 30 (by decide), h30]; bv_omega
  have e13 : t1'.r 13 = s.r 13 := by rw [r1' 13 (by decide), r1 13 (by decide), r0 13 (by decide)]
  refine ⟨t3, (((g0.trans g1).trans g1').trans g2).trans g3, p3, ?_, ?_, fun q hq => ?_, (m3.trans h2.same.mem).trans m, (((v3.trans h2.v).trans v1').trans v1).trans v0⟩
  · rw [r3 10 (by decide), h2.acc, m, e11, e13, low_s32]; exact halves (fun t => (w4 0) s.mem (s.r 12 + 4) t * w8 s.mem (s.r 13) t)
  · rw [c3, h2.p.2, e13]; bv_omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), h2.same.r q (by simp [hq]), r1' q (by simp [hq]), r1 q (by simp [hq]), r0 q (by simp [hq])]

theorem ggr_s8 (E : Env) (s : State) (h29 : s.r 29 = 8) (h30 : s.r 30 = 34) (hp : s.pc = 0x4c) : ∃ t, Go (ggr E) s t ∧ t.pc = 0xe0 ∧ low (t.r 10) = bsum w8 s.mem (s.r 12 + 2) (s.r 13) ∧ t.r 13 = s.r 13 + 32 ∧ (∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17, 28] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := by
  obtain ⟨t0, g0, p0, a0, r0, m0, v0⟩ := ggr_w E s hp
  obtain ⟨t1, g1, p1, c1, r1, m1, v1⟩ := ggr_e1 E t0 (by rw [p0, h29]; rfl)
  obtain ⟨t2, g2, h2⟩ := ggr_bs E t1 c1.2 (by rw [r1 10 (by decide)]; exact a0) p1
  have m := m1.trans m0
  have e11 : t1.r 11 = s.r 12 + 2 := by rw [c1.1, r0 12 (by decide)]
  have e13 : t1.r 13 = s.r 13 := by rw [r1 13 (by decide), r0 13 (by decide)]
  refine ⟨t2, (g0.trans g1).trans g2, h2.pc, ?_, by rw [h2.p.2, e13]; rfl, fun q hq => ?_, h2.same.mem.trans m, (h2.v.trans v1).trans v0⟩
  · rw [h2.acc, m, e11, e13, low_s32]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [h2.same.r q (by simp [hq]), r1 q (by simp [hq]), r0 q (by simp [hq])]

theorem ggr_f (E : Env) (s : State) (hp : s.pc = 0xe0) : ∃ t, Go (ggr E) s t ∧ (t.pc = if s.r 29 = 3 then 0x10c else 0xf0) ∧ (∀ q, q ∉ [5] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [1, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.itof (low (s.r 10))) ∧ (lane 32 (t.v 2) 0 = ld s.mem (s.r 6) 4) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 29 = 3 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggr_ta (E : Env) (s : State) (hp : s.pc = 0xf0) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0xfc) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [4], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.add32 (lane 32 (s.v 3) 0) (E.mul32 (E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 2) 0)) (lane 32 (s.v 0) 0))) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggr_tb (E : Env) (s : State) (hp : s.pc = 0x10c) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x118) ∧ (t.r 10 = 0 ∧ t.r 16 = 32) ∧ (∀ q, q ∉ [10, 16] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [2, 3, 4], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 0) 0)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggr_tc (E : Env) (s : State) (hp : s.pc = 0x12c) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0x130) ∧ (t.r 13 = s.r 13 + 32) ∧ (∀ q, q ∉ [13] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem ggr_td (E : Env) (s : State) (hp : s.pc = 0x170) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0xfc) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [4], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.add32 (lane 32 (s.v 3) 0) (E.mul32 (lane 32 (s.v 2) 0) (E.add32 (lane 32 (s.v 0) 0) (E.mul32 (lane 32 (s.v 1) 0) (E.itof (low (s.r 10))))))) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem ggr_z (E : Env) (s : State) (hp : s.pc = 0xfc) : ∃ t, Go (ggr E) s t ∧ (t.pc = 0xc) ∧ (t.r 15 = s.r 15 - 1 ∧ t.r 12 = s.r 12 + s.r 30 ∧ t.r 6 = s.r 6 + 4) ∧ (∀ q, q ∉ [6, 12, 15] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero] <;> try bv_omega
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem ggr_body2 (E : Env) : Body (ggr E) E 0x10 0x184 15 3 [(12, 18), (13, 32), (6, 4)] [5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 28] (fun s => s.r 29 = 2 ∧ s.r 30 = 18 ∧ lane 32 (s.v 4) 0 = 0x77800000#32) (fun m r => gval E (soft' E) E.mul32 2 m (r 12) (r 13) (r 6)) := by
  intro s hp ⟨k29, k30, k4s⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggr_c E s k4s hp
  have h29 : t0.r 29 = 2 := by rw [r0 29 (by decide)]; exact k29
  have h30 : t0.r 30 = 18 := by rw [r0 30 (by decide)]; exact k30
  obtain ⟨t1, g1, p1, a1, c1, r1, m1, v1⟩ := ggr_s2 E t0 h29 h30 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, x2, y2⟩ := ggr_f E t1 p1
  have em := (m2.trans m1).trans m0
  have k1 : lane 32 (t2.v 1) 0 = soft' E (ld s.mem (s.r 12) 2) := by rw [v2 1 (by decide), v1]; exact a0
  have k3 : lane 32 (t2.v 3) 0 = lane 32 (s.v 3) 0 := by rw [v2 3 (by decide), v1, v0 3 (by decide)]
  have k4 : lane 32 (t2.v 4) 0 = 0x77800000#32 := by rw [v2 4 (by decide), v1, v0 4 (by decide)]; exact k4s
  rw [a1, m0, r0 12 (by decide), r0 13 (by decide)] at x2
  rw [m1, m0, r1 6 (by decide), r0 6 (by decide)] at y2
  obtain ⟨t4, g4, p4, r4', m4, v4, a4⟩ := ggr_ta E t2 (by rw [p2, r1 29 (by decide), h29]; rfl)
  have r4 : ∀ q, q ∉ [5, 10, 16, 17] → t4.r q = t2.r q := fun q _ => by rw [r4']
  have fin : lane 32 (t4.v 3) 0 = E.add32 (lane 32 (s.v 3) 0) (gval E (soft' E) E.mul32 2 s.mem (s.r 12) (s.r 13) (s.r 6)) := by
    rw [a4, k3, k1, y2, x2]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := ggr_z E t4 p4
  obtain ⟨t7, g7, p7, r7, m7, v7⟩ := ggr_st E t6 p6
  have q4 : ∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17, 28] → t4.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq]), r0 q (by simp [hq])]
  have q13 : t4.r 13 = s.r 13 + 32 := by rw [r4 13 (by decide), r2 13 (by decide), c1, r0 13 (by decide)]
  refine ⟨t7, ((((g0.trans g1).trans g2).trans g4).trans g6).trans g7, by rw [p7, c6.1, q4 15 (by decide)], by rw [r7, c6.1, q4 15 (by decide)], fun p hp => ?_, ⟨((m7.trans m6).trans m4).trans em, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2.1, q4 12 (by decide), q4 30 (by decide), k30]
    · rw [r7, r6 13 (by decide)]; exact q13
    · rw [r7, c6.2.2, q4 6 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 29 = 2 ∧ t7.r 30 = 18 ∧ lane 32 (t7.v 4) 0 = 0x77800000#32
    rw [r7, r6 29 (by decide), r6 30 (by decide), q4 29 (by decide), q4 30 (by decide), v7, v6, v4 4 (by decide)]
    exact ⟨k29, k30, k4⟩
  · rw [v7, v6]; exact fin

theorem ggr_body3 (E : Env) : Body (ggr E) E 0x10 0x184 15 3 [(12, 20), (13, 32), (6, 4)] [5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 28] (fun s => s.r 29 = 3 ∧ s.r 30 = 20 ∧ lane 32 (s.v 4) 0 = 0x77800000#32) (fun m r => gval E (soft' E) E.mul32 3 m (r 12) (r 13) (r 6)) := by
  intro s hp ⟨k29, k30, k4s⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggr_c E s k4s hp
  have h29 : t0.r 29 = 3 := by rw [r0 29 (by decide)]; exact k29
  have h30 : t0.r 30 = 20 := by rw [r0 30 (by decide)]; exact k30
  obtain ⟨t1, g1, p1, a1, c1, r1, m1, v1⟩ := ggr_s3 E t0 h29 h30 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, x2, y2⟩ := ggr_f E t1 p1
  have em := (m2.trans m1).trans m0
  have k1 : lane 32 (t2.v 1) 0 = soft' E (ld s.mem (s.r 12) 2) := by rw [v2 1 (by decide), v1]; exact a0
  have k3 : lane 32 (t2.v 3) 0 = lane 32 (s.v 3) 0 := by rw [v2 3 (by decide), v1, v0 3 (by decide)]
  have k4 : lane 32 (t2.v 4) 0 = 0x77800000#32 := by rw [v2 4 (by decide), v1, v0 4 (by decide)]; exact k4s
  rw [a1, m0, r0 12 (by decide), r0 13 (by decide)] at x2
  rw [m1, m0, r1 6 (by decide), r0 6 (by decide)] at y2
  obtain ⟨u1, h1, q1, x1, y1, n1, w1, z1⟩ := ggr_tb E t2 (by rw [p2, r1 29 (by decide), h29]; rfl)
  obtain ⟨u2, h2, i2⟩ := ggr_us E u1 x1.2 x1.1 q1
  obtain ⟨u3, h3, q3, x3, y3, n3, w3⟩ := ggr_tc E u2 i2.pc
  have w31 : ∀ q ∈ [2, 3, 4], u3.v q = t2.v q := fun q hq => by rw [w3, i2.v, w1 q hq]
  obtain ⟨u4, h4, q4, y4, n4, w4', z4⟩ := ggr_d E u3 (by rw [w31 4 (by decide)]; exact k4) q3
  obtain ⟨t4, h5, p4, y5, n5, v5, z5⟩ := ggr_td E u4 q4
  have g4 := (((h1.trans h2).trans h3).trans h4).trans h5
  have y3' : ∀ q, q ∉ [5, 10, 16] → u3.r q = t2.r q := fun q hq => by
    by_cases hc : q = 13
    · subst hc; rw [x3, i2.p, y1 13 (by decide)]; bv_omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [y3 q (by simp [hc]), i2.same.r q (by simp [hq, hc]), y1 q (by simp [hq])]
  have r4 : ∀ q, q ∉ [5, 10, 16, 17] → t4.r q = t2.r q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [y5, y4 q (by simp [hq]), y3' q (by simp [hq])]
  have n3' : u3.mem = t2.mem := (n3.trans i2.same.mem).trans n1
  have m4 : t4.mem = t2.mem := (n5.trans n4).trans n3'
  have v4 : ∀ q ∈ [4], t4.v q = t2.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rw [v5 4 (by decide), w4' 4 (by decide), w31 4 (by decide)]
  have U : low (u4.r 10) = isum (w8 s.mem (s.r 13)) 32 := by
    have e : u1.r 13 - 32 = s.r 13 := by rw [y1 13 (by decide), r2 13 (by decide), c1, r0 13 (by decide)]; bv_omega
    rw [y4 10 (by decide), y3 10 (by decide), i2.acc, low_s32, n1, em, e]
    exact back (w8 s.mem (s.r 13))
  have fin : lane 32 (t4.v 3) 0 = E.add32 (lane 32 (s.v 3) 0) (gval E (soft' E) E.mul32 3 s.mem (s.r 12) (s.r 13) (s.r 6)) := by
    rw [z5, w4' 3 (by decide), w31 3 (by decide), k3, w4' 2 (by decide), w31 2 (by decide), y2, w4' 0 (by decide), w3, i2.v, z1, k1, x2, z4, n3', em, y3' 12 (by decide), r2 12 (by decide), r1 12 (by decide), r0 12 (by decide), U]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := ggr_z E t4 p4
  obtain ⟨t7, g7, p7, r7, m7, v7⟩ := ggr_st E t6 p6
  have q4 : ∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17, 28] → t4.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq]), r0 q (by simp [hq])]
  have q13 : t4.r 13 = s.r 13 + 32 := by rw [r4 13 (by decide), r2 13 (by decide), c1, r0 13 (by decide)]
  refine ⟨t7, ((((g0.trans g1).trans g2).trans g4).trans g6).trans g7, by rw [p7, c6.1, q4 15 (by decide)], by rw [r7, c6.1, q4 15 (by decide)], fun p hp => ?_, ⟨((m7.trans m6).trans m4).trans em, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2.1, q4 12 (by decide), q4 30 (by decide), k30]
    · rw [r7, r6 13 (by decide)]; exact q13
    · rw [r7, c6.2.2, q4 6 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 29 = 3 ∧ t7.r 30 = 20 ∧ lane 32 (t7.v 4) 0 = 0x77800000#32
    rw [r7, r6 29 (by decide), r6 30 (by decide), q4 29 (by decide), q4 30 (by decide), v7, v6, v4 4 (by decide)]
    exact ⟨k29, k30, k4⟩
  · rw [v7, v6]; exact fin

theorem ggr_body8 (E : Env) : Body (ggr E) E 0x10 0x184 15 3 [(12, 34), (13, 32), (6, 4)] [5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 28] (fun s => s.r 29 = 8 ∧ s.r 30 = 34 ∧ lane 32 (s.v 4) 0 = 0x77800000#32) (fun m r => gval E (soft' E) E.mul32 8 m (r 12) (r 13) (r 6)) := by
  intro s hp ⟨k29, k30, k4s⟩
  obtain ⟨t0, g0, p0, r0, m0, v0, a0⟩ := ggr_c E s k4s hp
  have h29 : t0.r 29 = 8 := by rw [r0 29 (by decide)]; exact k29
  have h30 : t0.r 30 = 34 := by rw [r0 30 (by decide)]; exact k30
  obtain ⟨t1, g1, p1, a1, c1, r1, m1, v1⟩ := ggr_s8 E t0 h29 h30 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, x2, y2⟩ := ggr_f E t1 p1
  have em := (m2.trans m1).trans m0
  have k1 : lane 32 (t2.v 1) 0 = soft' E (ld s.mem (s.r 12) 2) := by rw [v2 1 (by decide), v1]; exact a0
  have k3 : lane 32 (t2.v 3) 0 = lane 32 (s.v 3) 0 := by rw [v2 3 (by decide), v1, v0 3 (by decide)]
  have k4 : lane 32 (t2.v 4) 0 = 0x77800000#32 := by rw [v2 4 (by decide), v1, v0 4 (by decide)]; exact k4s
  rw [a1, m0, r0 12 (by decide), r0 13 (by decide)] at x2
  rw [m1, m0, r1 6 (by decide), r0 6 (by decide)] at y2
  obtain ⟨t4, g4, p4, r4', m4, v4, a4⟩ := ggr_ta E t2 (by rw [p2, r1 29 (by decide), h29]; rfl)
  have r4 : ∀ q, q ∉ [5, 10, 16, 17] → t4.r q = t2.r q := fun q _ => by rw [r4']
  have fin : lane 32 (t4.v 3) 0 = E.add32 (lane 32 (s.v 3) 0) (gval E (soft' E) E.mul32 8 s.mem (s.r 12) (s.r 13) (s.r 6)) := by
    rw [a4, k3, k1, y2, x2]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := ggr_z E t4 p4
  obtain ⟨t7, g7, p7, r7, m7, v7⟩ := ggr_st E t6 p6
  have q4 : ∀ q, q ∉ [5, 7, 10, 11, 13, 16, 17, 28] → t4.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq]), r0 q (by simp [hq])]
  have q13 : t4.r 13 = s.r 13 + 32 := by rw [r4 13 (by decide), r2 13 (by decide), c1, r0 13 (by decide)]
  refine ⟨t7, ((((g0.trans g1).trans g2).trans g4).trans g6).trans g7, by rw [p7, c6.1, q4 15 (by decide)], by rw [r7, c6.1, q4 15 (by decide)], fun p hp => ?_, ⟨((m7.trans m6).trans m4).trans em, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2.1, q4 12 (by decide), q4 30 (by decide), k30]
    · rw [r7, r6 13 (by decide)]; exact q13
    · rw [r7, c6.2.2, q4 6 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 29 = 8 ∧ t7.r 30 = 34 ∧ lane 32 (t7.v 4) 0 = 0x77800000#32
    rw [r7, r6 29 (by decide), r6 30 (by decide), q4 29 (by decide), q4 30 (by decide), v7, v6, v4 4 (by decide)]
    exact ⟨k29, k30, k4⟩
  · rw [v7, v6]; exact fin

theorem ggr_fin (E : Env) (s : State) (hp : s.pc = 0x184) : ∃ t, Go (ggr E) s t ∧ (t.pc = 400) ∧ (t.r 10 = wide (lane 32 (s.v 3) 0)) ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

/-- The loop of `dot` over the blocks of a GGUF file on RISC-V, wherever it is run from: a2 holds where the first block is, a3 where the numbers of b are, t1 their scales,
a5 how many blocks there are, t4 the type (2 Q4_0, 3 Q4_1, 8 Q8_0) and t5 the size of its blocks. It comes to its end; a0 is `dotg` of them, whatever the operations on numbers
with a point give (a multiplication makes 32 bits of 16: `soft'`); the memory is as it was, and all registers but those of the list and the vectors. -/
theorem dot_gguf_rv (E : Env) (ty : Nat) (ht : ty = 2 ∨ ty = 3 ∨ ty = 8) (s : State) (hp : s.pc = 0) (h29 : s.r 29 = BitVec.ofNat 64 ty) (h30 : s.r 30 = gsize ty) :
    ∃ t, Go (ggr E) s t ∧ t.pc = 400 ∧ t.r 10 = wide (dotg E (soft' E) E.mul32 ty s.mem (s.r 12) (s.r 13) (s.r 6) (s.r 15).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 28] → t.r q = s.r q := by
  obtain ⟨u0, g0, p0, r0, m0, z0, c0⟩ := ggr_i E s hp
  obtain ⟨u, g1, p1, r1, m1, v1⟩ := ggr_st E u0 p0
  have e : ∀ q, q ∉ [16] → u.r q = s.r q := fun q hq => by rw [r1, r0 q hq]
  have all : ∃ w, Go (ggr E) u w ∧ w.pc = 0x184 ∧ Same [5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 28] u w ∧ lane 32 (w.v 3) 0 = blocks E.add32 (lane 32 (u.v 3) 0) (fun k => gval E (soft' E) E.mul32 ty u.mem (u.r 12 + BitVec.ofNat 64 k * gsize ty) (u.r 13 + BitVec.ofNat 64 k * 32) (u.r 6 + BitVec.ofNat 64 k * 4)) (u.r 15).toNat := by
    rcases ht with rfl | rfl | rfl
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggr_body2 E) (fun m r r' h => by
        have a := h (12, 18) (by simp); have b := h (13, 32) (by simp); have d := h (6, 4) (by simp)
        simp only at a b d
        rw [a, b, d]) (by decide) u (by rw [p1, r1]) ⟨by rw [e 29 (by decide), h29]; rfl, by rw [e 30 (by decide), h30]; rfl, by rw [v1]; exact c0⟩
      exact ⟨w, g2, p2, k2, z2⟩
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggr_body3 E) (fun m r r' h => by
        have a := h (12, 20) (by simp); have b := h (13, 32) (by simp); have d := h (6, 4) (by simp)
        simp only at a b d
        rw [a, b, d]) (by decide) u (by rw [p1, r1]) ⟨by rw [e 29 (by decide), h29]; rfl, by rw [e 30 (by decide), h30]; rfl, by rw [v1]; exact c0⟩
      exact ⟨w, g2, p2, k2, z2⟩
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (ggr_body8 E) (fun m r r' h => by
        have a := h (12, 34) (by simp); have b := h (13, 32) (by simp); have d := h (6, 4) (by simp)
        simp only at a b d
        rw [a, b, d]) (by decide) u (by rw [p1, r1]) ⟨by rw [e 29 (by decide), h29]; rfl, by rw [e 30 (by decide), h30]; rfl, by rw [v1]; exact c0⟩
      exact ⟨w, g2, p2, k2, z2⟩
  obtain ⟨w, g2, p2, k2, z2⟩ := all
  obtain ⟨z, g3, p3, x3, r3, m3⟩ := ggr_fin E w p2
  refine ⟨z, ((g0.trans g1).trans g2).trans g3, p3, ?_, by rw [m3, k2.mem, m1, m0], fun q hq => ?_⟩
  · rw [x3, z2, v1, z0, m1, m0, e 12 (by decide), e 13 (by decide), e 6 (by decide), e 15 (by decide)]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), e q (by simp [hq])]

end Ki.Vec
