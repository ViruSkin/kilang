import Ki.Code.Gguf
/-! The loop of `dot` over blocks of a GGUF file, AArch64: the instructions, then what they come to (`dot_gguf_arm`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def gga (E : Env) : Code := [
  (0x0, "10e5004f", fun s => s.vec 4 16 (mk 8 16 fun _ => 8#8)),  -- movi v16.16b, #8
  (0x4, "bf0900f1", fun s => s.cmp 4 (s.r 13) (2)),  -- cmp x13, #2
  (0x8, "40000054", fun s => s.jump 4 16 fun a b => a == b),  -- b.eq #8
  (0xc, "10e4004f", fun s => s.vec 4 16 (mk 8 16 fun _ => 0#8)),  -- movi v16.16b, #0
  (0x10, "f1e5004f", fun s => s.vec 4 17 (mk 8 16 fun _ => 15#8)),  -- movi v17.16b, #15
  (0x14, "e703271e", fun s => s.vec 4 7 (mk 32 1 fun _ => 0)),  -- fmov s7, wzr
  (0x18, "a50500b4", fun s => (s.cmp 0 (s.r 5) 0).jump 4 204 fun a b => a == b),  -- cbz x5, #180
  (0x1c, "6210c1ac", fun s => ((s.vec 0 2 (mk 8 16 fun i => s.mem (s.r 3 + BitVec.ofNat 64 (0 + i)))).vec 0 4 (mk 8 16 fun i => s.mem (s.r 3 + BitVec.ofNat 64 (16 + i)))).keep 4 3 (s.r 3 + 32)),  -- ldp q2, q4, [x3], #32
  (0x20, "bf2100f1", fun s => s.cmp 4 (s.r 13) (8)),  -- cmp x13, #8
  (0x24, "00010054", fun s => s.jump 4 68 fun a b => a == b),  -- b.eq #32
  (0x28, "46000e8b", fun s => s.keep 4 6 (s.r 2 + s.r 14)),  -- add x6, x2, x14
  (0x2c, "c000df3c", fun s => s.vec 4 0 (mk 8 16 fun i => s.mem (s.r 6 + 0xfffffffffffffff0 + BitVec.ofNat 64 i))),  -- ldur q0, [x6, #-16]
  (0x30, "011c314e", fun s => s.vec 4 1 (mk 8 16 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 17) i)),  -- and v1.16b, v0.16b, v17.16b
  (0x34, "00040c6f", fun s => s.vec 4 0 (mk 8 16 fun i => lane 8 (s.v 0) i >>> 4)),  -- ushr v0.16b, v0.16b, #4
  (0x38, "2184306e", fun s => s.vec 4 1 (mk 8 16 fun i => lane 8 (s.v 1) i - lane 8 (s.v 16) i)),  -- sub v1.16b, v1.16b, v16.16b
  (0x3c, "0084306e", fun s => s.vec 4 0 (mk 8 16 fun i => lane 8 (s.v 0) i - lane 8 (s.v 16) i)),  -- sub v0.16b, v0.16b, v16.16b
  (0x40, "03000014", fun s => { s with pc := 76 }),  -- b #12
  (0x44, "4120c03c", fun s => s.vec 4 1 (mk 8 16 fun i => s.mem (s.r 2 + 0x2 + BitVec.ofNat 64 i))),  -- ldur q1, [x2, #2]
  (0x48, "4020c13c", fun s => s.vec 4 0 (mk 8 16 fun i => s.mem (s.r 2 + 0x12 + BitVec.ofNat 64 i))),  -- ldur q0, [x2, #18]
  (0x4c, "25c0220e", fun s => s.vec 4 5 (mk 16 8 fun i => (lane 8 (s.v 1) (i)).signExtend 16 * (lane 8 (s.v 2) (i)).signExtend 16)),  -- smull v5.8h, v1.8b, v2.8b
  (0x50, "26c0224e", fun s => s.vec 4 6 (mk 16 8 fun i => (lane 8 (s.v 1) (8 + i)).signExtend 16 * (lane 8 (s.v 2) (8 + i)).signExtend 16)),  -- smull2 v6.8h, v1.16b, v2.16b
  (0x54, "a328604e", fun s => s.vec 4 3 (mk 32 4 fun i => (lane 16 (s.v 5) (2 * i)).signExtend 32 + (lane 16 (s.v 5) (2 * i + 1)).signExtend 32)),  -- saddlp v3.4s, v5.8h
  (0x58, "c368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 6) (2 * i)).signExtend 32 + (lane 16 (s.v 6) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v6.8h
  (0x5c, "05c0240e", fun s => s.vec 4 5 (mk 16 8 fun i => (lane 8 (s.v 0) (i)).signExtend 16 * (lane 8 (s.v 4) (i)).signExtend 16)),  -- smull v5.8h, v0.8b, v4.8b
  (0x60, "06c0244e", fun s => s.vec 4 6 (mk 16 8 fun i => (lane 8 (s.v 0) (8 + i)).signExtend 16 * (lane 8 (s.v 4) (8 + i)).signExtend 16)),  -- smull2 v6.8h, v0.16b, v4.16b
  (0x64, "a368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 5) (2 * i)).signExtend 32 + (lane 16 (s.v 5) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v5.8h
  (0x68, "c368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 6) (2 * i)).signExtend 32 + (lane 16 (s.v 6) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v6.8h
  (0x6c, "63b8b14e", fun s => s.vec 4 3 (mk 32 1 fun _ => lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)),  -- addv s3, v3.4s
  (0x70, "63d8215e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.itof (lane 32 (s.v 3) 0))),  -- scvtf s3, s3
  (0x74, "4500407d", fun s => s.vec 4 5 (mk 16 1 fun _ => ld s.mem (s.r 2) 2)),  -- ldr h5, [x2]
  (0x78, "a540e21e", fun s => s.vec 4 5 (mk 32 1 fun _ => E.htof (lane 16 (s.v 5) 0))),  -- fcvt s5, h5
  (0x7c, "464540bc", fun s => (s.vec 0 6 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)).keep 4 10 (s.r 10 + 4)),  -- ldr s6, [x10], #4
  (0x80, "bf0d00f1", fun s => s.cmp 4 (s.r 13) (3)),  -- cmp x13, #3
  (0x84, "e0000054", fun s => s.jump 4 160 fun a b => a == b),  -- b.eq #28
  (0x88, "a508261e", fun s => s.vec 4 5 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0))),  -- fmul s5, s5, s6
  (0x8c, "a308231e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 3) 0))),  -- fmul s3, s5, s3
  (0x90, "e728231e", fun s => s.vec 4 7 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 3) 0))),  -- fadd s7, s7, s3
  (0x94, "42000e8b", fun s => s.keep 4 2 (s.r 2 + s.r 14)),  -- add x2, x2, x14
  (0x98, "a50400d1", fun s => s.keep 4 5 (s.r 5 - 1)),  -- sub x5, x5, #1
  (0x9c, "dfffff17", fun s => { s with pc := 24 }),  -- b #-132
  (0xa0, "a308231e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 3) 0))),  -- fmul s3, s5, s3
  (0xa4, "4228204e", fun s => s.vec 4 2 (mk 16 8 fun i => (lane 8 (s.v 2) (2 * i)).signExtend 16 + (lane 8 (s.v 2) (2 * i + 1)).signExtend 16)),  -- saddlp v2.8h, v2.16b
  (0xa8, "8268204e", fun s => s.vec 4 2 (mk 16 8 fun i => lane 16 (s.v 2) i + ((lane 8 (s.v 4) (2 * i)).signExtend 16 + (lane 8 (s.v 4) (2 * i + 1)).signExtend 16))),  -- sadalp v2.8h, v4.16b
  (0xac, "4238704e", fun s => s.vec 4 2 (mk 32 1 fun _ => isum (fun j => (lane 16 (s.v 2) j).signExtend 32) 8)),  -- saddlv s2, v2.8h
  (0xb0, "42d8215e", fun s => s.vec 4 2 (mk 32 1 fun _ => E.itof (lane 32 (s.v 2) 0))),  -- scvtf s2, s2
  (0xb4, "4504407d", fun s => s.vec 4 5 (mk 16 1 fun _ => ld s.mem (s.r 2 + 2) 2)),  -- ldr h5, [x2, #2]
  (0xb8, "a540e21e", fun s => s.vec 4 5 (mk 32 1 fun _ => E.htof (lane 16 (s.v 5) 0))),  -- fcvt s5, h5
  (0xbc, "a508221e", fun s => s.vec 4 5 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 2) 0))),  -- fmul s5, s5, s2
  (0xc0, "6328251e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0))),  -- fadd s3, s3, s5
  (0xc4, "c308231e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 6) 0) (lane 32 (s.v 3) 0))),  -- fmul s3, s6, s3
  (0xc8, "f2ffff17", fun s => { s with pc := 144 }),  -- b #-56
  (0xcc, "e000261e", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- fmov w0, s7

theorem gga_bytes (E : Env) : (gga E).fits 0 208 = true ∧ ((Ki.Code.ops.find? (·.name = "arm dot-gguf")).map (·.code)) = some (gga E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm dot-gguf")).map (·.code)) = some (gga Env.any).bytes)

theorem gga_p0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (gga E) s t ∧ (t.pc = if s.r 13 = 2 then 0x10 else 0xc) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ i < 16, lane 8 (t.v 16) i = 8#8) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : r 13 = 2 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem gga_p1 (E : Env) (s : State) (hp : s.pc = 0xc) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x10) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ i < 16, lane 8 (t.v 16) i = 0#8) := by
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
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem gga_p2 (E : Env) (s : State) (hp : s.pc = 0x10) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x18) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [16], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 17) i = 15#8) ∧ (lane 32 (t.v 7) 0 = 0) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl

theorem gga_st (E : Env) (s : State) (hp : s.pc = 0x18) : ∃ t, Go (gga E) s t ∧ (t.pc = if s.r 5 = 0 then 0xcc else 0x1c) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : r 5 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem gga_b (E : Env) (s : State) (hp : s.pc = 0x1c) : ∃ t, Go (gga E) s t ∧ (t.pc = if s.r 13 = 8 then 0x44 else 0x28) ∧ (t.r 3 = s.r 3 + 32) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 16, 17], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 2) i = s.mem (s.r 3 + BitVec.ofNat 64 (0 + i)) ∧ lane 8 (t.v 4) i = s.mem (s.r 3 + BitVec.ofNat 64 (16 + i))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 13 = 8 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem gga_n (E : Env) (s : State) (h17 : ∀ i < 16, lane 8 (s.v 17) i = 15#8) (hp : s.pc = 0x28) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x4c) ∧ (∀ q, q ∉ [6] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [2, 4, 7, 16, 17], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 1) i = (s.mem (s.r 2 + s.r 14 + 0xfffffffffffffff0 + BitVec.ofNat 64 i) &&& 15#8) - lane 8 (s.v 16) i ∧ lane 8 (t.v 0) i = (s.mem (s.r 2 + s.r 14 + 0xfffffffffffffff0 + BitVec.ofNat 64 i) >>> 4) - lane 8 (s.v 16) i) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp only at h17
    constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h17 i hi]

theorem gga_e (E : Env) (s : State) (hp : s.pc = 0x44) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x4c) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [2, 4, 7, 16, 17], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 2 + 2 + BitVec.ofNat 64 i) ∧ lane 8 (t.v 0) i = s.mem (s.r 2 + 2 + BitVec.ofNat 64 (16 + i))) := by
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
    constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc] <;> first | rfl | (congr 1; bv_omega)

theorem gga_m (E : Env) (s : State) (hp : s.pc = 0x4c) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x6c) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [2, 4, 7, 16, 17], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = ((lane 8 (s.v 1) (2 * k)).signExtend 32 * (lane 8 (s.v 2) (2 * k)).signExtend 32 + (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 2) ((2 * k + 1))).signExtend 32) + ((lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 2) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 2) (8 + (2 * k + 1))).signExtend 32) + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 4) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 4) ((2 * k + 1))).signExtend 32) + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 4) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 4) (8 + (2 * k + 1))).signExtend 32)) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, mul_8]

theorem gga_x (E : Env) (s : State) (hp : s.pc = 0x6c) : ∃ t, Go (gga E) s t ∧ (t.pc = if s.r 13 = 3 then 0xa0 else 0x88) ∧ (t.r 10 = s.r 10 + 4) ∧ (∀ q, q ∉ [10] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [2, 4, 7, 16, 17], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.itof (lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)) ∧ (lane 32 (t.v 5) 0 = E.htof (ld s.mem (s.r 2) 2)) ∧ (lane 32 (t.v 6) 0 = ld s.mem (s.r 10) 4) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 13 = 3 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem gga_ta (E : Env) (s : State) (hp : s.pc = 0x88) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x94) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [16, 17], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0)) (lane 32 (s.v 3) 0))) := by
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
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem gga_tb (E : Env) (s : State) (hp : s.pc = 0xa0) : ∃ t, Go (gga E) s t ∧ (t.pc = 0xb4) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [6, 7, 16, 17], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 3) 0)) ∧ (lane 32 (t.v 2) 0 = E.itof (isum (fun j => (lane 8 (s.v 2) (2 * j)).signExtend 32 + (lane 8 (s.v 2) (2 * j + 1)).signExtend 32 + ((lane 8 (s.v 4) (2 * j)).signExtend 32 + (lane 8 (s.v 4) (2 * j + 1)).signExtend 32)) 8)) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    congr 1
    refine isum_congr fun j hj => ?_
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, four16]

theorem gga_tc (E : Env) (s : State) (hp : s.pc = 0xb4) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x94) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [16, 17], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (lane 32 (s.v 6) 0) (E.add32 (lane 32 (s.v 3) 0) (E.mul32 (E.htof (ld s.mem (s.r 2 + 2) 2)) (lane 32 (s.v 2) 0))))) := by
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
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem gga_z (E : Env) (s : State) (hp : s.pc = 0x94) : ∃ t, Go (gga E) s t ∧ (t.pc = 0x18) ∧ (t.r 5 = s.r 5 - 1 ∧ t.r 2 = s.r 2 + s.r 14) ∧ (∀ q, q ∉ [2, 5] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem gga_body2 (E : Env) : Body (gga E) E 0x1c 0xcc 5 7 [(2, 18), (3, 32), (10, 4)] [2, 3, 5, 6, 10] (fun s => s.r 13 = 2 ∧ s.r 14 = 18 ∧ (∀ i < 16, lane 8 (s.v 17) i = 15#8) ∧ ∀ i < 16, lane 8 (s.v 16) i = 8#8) (fun m r => gval E E.htof E.mul32 2 m (r 2) (r 3) (r 10)) := by
  intro s hp ⟨k13, k14, k17, k16⟩
  obtain ⟨t0, g0, p0, c0, r0, m0, v0, b0⟩ := gga_b E s hp
  obtain ⟨t1, g1, p1, r1', m1, v1, a1⟩ := gga_n E t0 (by rw [v0 17 (by decide)]; exact k17) (by rw [p0, k13]; rfl)
  have r1 : ∀ q, q ∉ [3, 6] → t1.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r1' q (by simp [hq]), r0 q (by simp [hq])]
  have r13 : t1.r 3 = s.r 3 + 32 := by rw [r1' 3 (by decide)]; exact c0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := gga_m E t1 p1
  obtain ⟨t3, g3, p3, c3, r3, m3, v3, x3, y3, z3⟩ := gga_x E t2 p2
  have A := nibs 8 8#8 (by simp) s.mem (s.r 2 + 2) (lane 8 (t1.v 1)) (lane 8 (t1.v 0)) fun i hi => by
    have e : s.r 2 + s.r 14 + 0xfffffffffffffff0 = s.r 2 + 2 := by rw [k14]; bv_omega
    have a := a1 i hi
    rw [v0 16 (by decide), k16 i hi, m0, r0 2 (by decide), r0 14 (by decide), e] at a
    exact a
  have B : ∀ i < 16, (lane 8 (t0.v 2) i).signExtend 32 = w8 s.mem (s.r 3) i := fun i hi => by rw [(b0 i hi).1, Nat.zero_add]; rfl
  have B' : ∀ i < 16, (lane 8 (t0.v 4) i).signExtend 32 = w8 s.mem (s.r 3) (16 + i) := fun i hi => by rw [(b0 i hi).2]; rfl
  have S : lane 32 (t2.v 3) 0 + lane 32 (t2.v 3) 1 + lane 32 (t2.v 3) 2 + lane 32 (t2.v 3) 3 = bsum (w4 8) s.mem (s.r 2 + 2) (s.r 3) := by
    refine sum4 ((w4 8) s.mem (s.r 2 + 2)) (w8 s.mem (s.r 3)) (fun k => lane 32 (t2.v 3) k) fun k hk => ?_
    show lane 32 (t2.v 3) k = _
    rw [a2 k hk, v1 2 (by decide), v1 4 (by decide)]
    rw [(A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).2, (A _ (by omega)).2, (A _ (by omega)).2, (A _ (by omega)).2]
    rw [B _ (by omega), B _ (by omega), B _ (by omega), B _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega)]
  have v7 : lane 32 (t3.v 7) 0 = lane 32 (s.v 7) 0 := by rw [v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), v0 7 (by decide)]
  rw [m2, m1, m0, r2, r1 2 (by decide)] at y3
  rw [m2, m1, m0, r2, r1 10 (by decide)] at z3
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := gga_ta E t3 (by rw [p3, r2, r1 13 (by decide), k13]; rfl)
  have fin : lane 32 (t4.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (gval E E.htof E.mul32 2 s.mem (s.r 2) (s.r 3) (s.r 10)) := by
    rw [a4, v7, x3, y3, z3, S]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := gga_z E t4 p4
  obtain ⟨t7, g7, p7, r7, v7', m7⟩ := gga_st E t6 p6
  have q4 : ∀ q, q ∉ [3, 6, 10] → t4.r q = s.r q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4, r3 q (by simp [hq]), r2, r1 q (by simp [hq])]
  have q3 : t4.r 3 = s.r 3 + 32 := by rw [r4, r3 3 (by decide), r2]; exact r13
  have q10 : t4.r 10 = s.r 10 + 4 := by rw [r4, c3, r2, r1 10 (by decide)]
  have ev : ∀ q ∈ [16, 17], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7', v6, v4 q (by simp [hq]), v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp; omega), v0 q (by simp; omega)]
  refine ⟨t7, (((((g0.trans g1).trans g2).trans g3).trans g4).trans g6).trans g7, by rw [p7, c6.1, q4 5 (by decide)], by rw [r7, c6.1, q4 5 (by decide)], fun p hp => ?_, ⟨by rw [m7, m6, m4, m3, m2, m1, m0], fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2, q4 2 (by decide), q4 14 (by decide), k14]
    · rw [r7, r6 3 (by decide)]; exact q3
    · rw [r7, r6 10 (by decide)]; exact q10
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 13 = 2 ∧ t7.r 14 = 18 ∧ (∀ i < 16, lane 8 (t7.v 17) i = 15#8) ∧ ∀ i < 16, lane 8 (t7.v 16) i = 8#8
    rw [r7, r6 13 (by decide), r6 14 (by decide), q4 13 (by decide), q4 14 (by decide), ev 16 (by decide), ev 17 (by decide)]
    exact ⟨k13, k14, k17, k16⟩
  · rw [v7', v6]; exact fin

theorem gga_body3 (E : Env) : Body (gga E) E 0x1c 0xcc 5 7 [(2, 20), (3, 32), (10, 4)] [2, 3, 5, 6, 10] (fun s => s.r 13 = 3 ∧ s.r 14 = 20 ∧ (∀ i < 16, lane 8 (s.v 17) i = 15#8) ∧ ∀ i < 16, lane 8 (s.v 16) i = 0#8) (fun m r => gval E E.htof E.mul32 3 m (r 2) (r 3) (r 10)) := by
  intro s hp ⟨k13, k14, k17, k16⟩
  obtain ⟨t0, g0, p0, c0, r0, m0, v0, b0⟩ := gga_b E s hp
  obtain ⟨t1, g1, p1, r1', m1, v1, a1⟩ := gga_n E t0 (by rw [v0 17 (by decide)]; exact k17) (by rw [p0, k13]; rfl)
  have r1 : ∀ q, q ∉ [3, 6] → t1.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r1' q (by simp [hq]), r0 q (by simp [hq])]
  have r13 : t1.r 3 = s.r 3 + 32 := by rw [r1' 3 (by decide)]; exact c0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := gga_m E t1 p1
  obtain ⟨t3, g3, p3, c3, r3, m3, v3, x3, y3, z3⟩ := gga_x E t2 p2
  have A := nibs 0 0#8 (by simp) s.mem (s.r 2 + 4) (lane 8 (t1.v 1)) (lane 8 (t1.v 0)) fun i hi => by
    have e : s.r 2 + s.r 14 + 0xfffffffffffffff0 = s.r 2 + 4 := by rw [k14]; bv_omega
    have a := a1 i hi
    rw [v0 16 (by decide), k16 i hi, m0, r0 2 (by decide), r0 14 (by decide), e] at a
    exact a
  have B : ∀ i < 16, (lane 8 (t0.v 2) i).signExtend 32 = w8 s.mem (s.r 3) i := fun i hi => by rw [(b0 i hi).1, Nat.zero_add]; rfl
  have B' : ∀ i < 16, (lane 8 (t0.v 4) i).signExtend 32 = w8 s.mem (s.r 3) (16 + i) := fun i hi => by rw [(b0 i hi).2]; rfl
  have S : lane 32 (t2.v 3) 0 + lane 32 (t2.v 3) 1 + lane 32 (t2.v 3) 2 + lane 32 (t2.v 3) 3 = bsum (w4 0) s.mem (s.r 2 + 4) (s.r 3) := by
    refine sum4 ((w4 0) s.mem (s.r 2 + 4)) (w8 s.mem (s.r 3)) (fun k => lane 32 (t2.v 3) k) fun k hk => ?_
    show lane 32 (t2.v 3) k = _
    rw [a2 k hk, v1 2 (by decide), v1 4 (by decide)]
    rw [(A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).2, (A _ (by omega)).2, (A _ (by omega)).2, (A _ (by omega)).2]
    rw [B _ (by omega), B _ (by omega), B _ (by omega), B _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega)]
  have v7 : lane 32 (t3.v 7) 0 = lane 32 (s.v 7) 0 := by rw [v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), v0 7 (by decide)]
  rw [m2, m1, m0, r2, r1 2 (by decide)] at y3
  rw [m2, m1, m0, r2, r1 10 (by decide)] at z3
  obtain ⟨t5, g5, p5, r5, m5, v5, a5, b5⟩ := gga_tb E t3 (by rw [p3, r2, r1 13 (by decide), k13]; rfl)
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := gga_tc E t5 p5
  have g4 := g5.trans g4
  have r4 := r4.trans r5
  have m4 := m4.trans m5
  have v4 : ∀ q ∈ [16, 17], t4.v q = t3.v q := fun q hq => (v4 q hq).trans (v5 q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega))
  have U : isum (fun j => (lane 8 (t3.v 2) (2 * j)).signExtend 32 + (lane 8 (t3.v 2) (2 * j + 1)).signExtend 32 + ((lane 8 (t3.v 4) (2 * j)).signExtend 32 + (lane 8 (t3.v 4) (2 * j + 1)).signExtend 32)) 8 = isum (w8 s.mem (s.r 3)) 32 := by
    rw [v3 2 (by decide), v3 4 (by decide), v2 2 (by decide), v2 4 (by decide), v1 2 (by decide), v1 4 (by decide)]
    rw [isum_congr (g := fun j => w8 s.mem (s.r 3) (2 * j) + w8 s.mem (s.r 3) (2 * j + 1) + (w8 s.mem (s.r 3) (16 + 2 * j) + w8 s.mem (s.r 3) (16 + (2 * j + 1)))) fun j hj => by rw [B _ (by omega), B _ (by omega), B' _ (by omega), B' _ (by omega)]]
    simp only [isum, Nat.reduceMul, Nat.reduceAdd]
    ac_rfl
  have fin : lane 32 (t4.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (gval E E.htof E.mul32 3 s.mem (s.r 2) (s.r 3) (s.r 10)) := by
    rw [a4, v5 7 (by decide), v7, a5, b5, U, v5 6 (by decide), x3, y3, z3, S, m5, r5, m3, m2, m1, m0, r3 2 (by decide), r2, r1 2 (by decide)]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := gga_z E t4 p4
  obtain ⟨t7, g7, p7, r7, v7', m7⟩ := gga_st E t6 p6
  have q4 : ∀ q, q ∉ [3, 6, 10] → t4.r q = s.r q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4, r3 q (by simp [hq]), r2, r1 q (by simp [hq])]
  have q3 : t4.r 3 = s.r 3 + 32 := by rw [r4, r3 3 (by decide), r2]; exact r13
  have q10 : t4.r 10 = s.r 10 + 4 := by rw [r4, c3, r2, r1 10 (by decide)]
  have ev : ∀ q ∈ [16, 17], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7', v6, v4 q (by simp [hq]), v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp; omega), v0 q (by simp; omega)]
  refine ⟨t7, (((((g0.trans g1).trans g2).trans g3).trans g4).trans g6).trans g7, by rw [p7, c6.1, q4 5 (by decide)], by rw [r7, c6.1, q4 5 (by decide)], fun p hp => ?_, ⟨by rw [m7, m6, m4, m3, m2, m1, m0], fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2, q4 2 (by decide), q4 14 (by decide), k14]
    · rw [r7, r6 3 (by decide)]; exact q3
    · rw [r7, r6 10 (by decide)]; exact q10
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 13 = 3 ∧ t7.r 14 = 20 ∧ (∀ i < 16, lane 8 (t7.v 17) i = 15#8) ∧ ∀ i < 16, lane 8 (t7.v 16) i = 0#8
    rw [r7, r6 13 (by decide), r6 14 (by decide), q4 13 (by decide), q4 14 (by decide), ev 16 (by decide), ev 17 (by decide)]
    exact ⟨k13, k14, k17, k16⟩
  · rw [v7', v6]; exact fin

theorem gga_body8 (E : Env) : Body (gga E) E 0x1c 0xcc 5 7 [(2, 34), (3, 32), (10, 4)] [2, 3, 5, 6, 10] (fun s => s.r 13 = 8 ∧ s.r 14 = 34) (fun m r => gval E E.htof E.mul32 8 m (r 2) (r 3) (r 10)) := by
  intro s hp ⟨k13, k14⟩
  obtain ⟨t0, g0, p0, c0, r0, m0, v0, b0⟩ := gga_b E s hp
  obtain ⟨t1, g1, p1, r1', m1, v1, a1⟩ := gga_e E t0 (by rw [p0, k13]; rfl)
  have r1 : ∀ q, q ∉ [3, 6] → t1.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r1', r0 q (by simp [hq])]
  have r13 : t1.r 3 = s.r 3 + 32 := by rw [r1']; exact c0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := gga_m E t1 p1
  obtain ⟨t3, g3, p3, c3, r3, m3, v3, x3, y3, z3⟩ := gga_x E t2 p2
  have A := wholes s.mem (s.r 2 + 2) (lane 8 (t1.v 1)) (lane 8 (t1.v 0)) fun i hi => by
    have a := a1 i hi
    rw [m0, r0 2 (by decide)] at a
    exact a
  have B : ∀ i < 16, (lane 8 (t0.v 2) i).signExtend 32 = w8 s.mem (s.r 3) i := fun i hi => by rw [(b0 i hi).1, Nat.zero_add]; rfl
  have B' : ∀ i < 16, (lane 8 (t0.v 4) i).signExtend 32 = w8 s.mem (s.r 3) (16 + i) := fun i hi => by rw [(b0 i hi).2]; rfl
  have S : lane 32 (t2.v 3) 0 + lane 32 (t2.v 3) 1 + lane 32 (t2.v 3) 2 + lane 32 (t2.v 3) 3 = bsum w8 s.mem (s.r 2 + 2) (s.r 3) := by
    refine sum4 (w8 s.mem (s.r 2 + 2)) (w8 s.mem (s.r 3)) (fun k => lane 32 (t2.v 3) k) fun k hk => ?_
    show lane 32 (t2.v 3) k = _
    rw [a2 k hk, v1 2 (by decide), v1 4 (by decide)]
    rw [(A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).1, (A _ (by omega)).2, (A _ (by omega)).2, (A _ (by omega)).2, (A _ (by omega)).2]
    rw [B _ (by omega), B _ (by omega), B _ (by omega), B _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega), B' _ (by omega)]
  have v7 : lane 32 (t3.v 7) 0 = lane 32 (s.v 7) 0 := by rw [v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), v0 7 (by decide)]
  rw [m2, m1, m0, r2, r1 2 (by decide)] at y3
  rw [m2, m1, m0, r2, r1 10 (by decide)] at z3
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := gga_ta E t3 (by rw [p3, r2, r1 13 (by decide), k13]; rfl)
  have fin : lane 32 (t4.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (gval E E.htof E.mul32 8 s.mem (s.r 2) (s.r 3) (s.r 10)) := by
    rw [a4, v7, x3, y3, z3, S]; rfl
  obtain ⟨t6, g6, p6, c6, r6, m6, v6⟩ := gga_z E t4 p4
  obtain ⟨t7, g7, p7, r7, v7', m7⟩ := gga_st E t6 p6
  have q4 : ∀ q, q ∉ [3, 6, 10] → t4.r q = s.r q := fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r4, r3 q (by simp [hq]), r2, r1 q (by simp [hq])]
  have q3 : t4.r 3 = s.r 3 + 32 := by rw [r4, r3 3 (by decide), r2]; exact r13
  have q10 : t4.r 10 = s.r 10 + 4 := by rw [r4, c3, r2, r1 10 (by decide)]
  have ev : ∀ q ∈ [16, 17], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7', v6, v4 q (by simp [hq]), v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp; omega), v0 q (by simp; omega)]
  refine ⟨t7, (((((g0.trans g1).trans g2).trans g3).trans g4).trans g6).trans g7, by rw [p7, c6.1, q4 5 (by decide)], by rw [r7, c6.1, q4 5 (by decide)], fun p hp => ?_, ⟨by rw [m7, m6, m4, m3, m2, m1, m0], fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [r7, c6.2, q4 2 (by decide), q4 14 (by decide), k14]
    · rw [r7, r6 3 (by decide)]; exact q3
    · rw [r7, r6 10 (by decide)]; exact q10
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7, r6 q (by simp [hq]), q4 q (by simp [hq])]
  · show t7.r 13 = 8 ∧ t7.r 14 = 34
    rw [r7, r6 13 (by decide), r6 14 (by decide), q4 13 (by decide), q4 14 (by decide)]
    exact ⟨k13, k14⟩
  · rw [v7', v6]; exact fin

theorem gga_fin (E : Env) (s : State) (hp : s.pc = 0xcc) : ∃ t, Go (gga E) s t ∧ (t.pc = 208) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

/-- The loop of `dot` over the blocks of a GGUF file on AArch64, wherever it is run from: x2 holds where the first block is, x3 where the numbers of b are, x10 their scales,
x5 how many blocks there are, x13 the type (2 Q4_0, 3 Q4_1, 8 Q8_0) and x14 the size of its blocks. It comes to its end; x0 is `dotg` of them, whatever the operations on numbers
with a point give; the memory is as it was, and all registers but those of the list and the vectors. -/
theorem dot_gguf_arm (E : Env) (ty : Nat) (ht : ty = 2 ∨ ty = 3 ∨ ty = 8) (s : State) (hp : s.pc = 0) (h13 : s.r 13 = BitVec.ofNat 64 ty) (h14 : s.r 14 = gsize ty) :
    ∃ t, Go (gga E) s t ∧ t.pc = 208 ∧ t.r 0 = wide (dotg E E.htof E.mul32 ty s.mem (s.r 2) (s.r 3) (s.r 10) (s.r 5).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 2, 3, 5, 6, 10] → t.r q = s.r q := by
  have start : ∃ t, Go (gga E) s t ∧ t.pc = 0x18 ∧ t.r = s.r ∧ t.mem = s.mem ∧ lane 32 (t.v 7) 0 = 0 ∧ (∀ i < 16, lane 8 (t.v 17) i = 15#8) ∧ ∀ i < 16, lane 8 (t.v 16) i = if ty = 2 then 8#8 else 0#8 := by
    obtain ⟨t0, g0, p0, r0, m0, a0⟩ := gga_p0 E s hp
    by_cases h : ty = 2
    · subst h
      obtain ⟨t2, g2, p2, r2, m2, v2, a2, b2⟩ := gga_p2 E t0 (by rw [p0, h13]; rfl)
      exact ⟨t2, g0.trans g2, p2, r2.trans r0, m2.trans m0, b2, a2, by rw [v2 16 (by decide)]; exact a0⟩
    · obtain ⟨t1, g1, p1, r1, m1, a1⟩ := gga_p1 E t0 (by rw [p0, h13]; rcases ht with rfl | rfl | rfl <;> first | contradiction | rfl)
      obtain ⟨t2, g2, p2, r2, m2, v2, a2, b2⟩ := gga_p2 E t1 p1
      exact ⟨t2, (g0.trans g1).trans g2, p2, (r2.trans r1).trans r0, (m2.trans m1).trans m0, b2, a2, by rw [v2 16 (by decide), ite_eq_right h]; exact a1⟩
  obtain ⟨u0, g0, p0, r0, m0, z0, c0, d0⟩ := start
  obtain ⟨u, g1, p1, r1, v1, m1⟩ := gga_st E u0 p0
  have e := r1.trans r0
  have all : ∃ w, Go (gga E) u w ∧ w.pc = 0xcc ∧ Same [2, 3, 5, 6, 10] u w ∧ lane 32 (w.v 7) 0 = blocks E.add32 (lane 32 (u.v 7) 0) (fun k => gval E E.htof E.mul32 ty u.mem (u.r 2 + BitVec.ofNat 64 k * gsize ty) (u.r 3 + BitVec.ofNat 64 k * 32) (u.r 10 + BitVec.ofNat 64 k * 4)) (u.r 5).toNat := by
    rcases ht with rfl | rfl | rfl
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (gga_body2 E) (fun m r r' h => by
        have a := h (2, 18) (by simp); have b := h (3, 32) (by simp); have d := h (10, 4) (by simp)
        simp only at a b d
        rw [a, b, d]) (by decide) u (by rw [p1, r1]) ⟨by rw [e, h13]; rfl, by rw [e, h14]; rfl, by rw [v1]; exact c0, by rw [v1]; exact d0⟩
      exact ⟨w, g2, p2, k2, z2⟩
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (gga_body3 E) (fun m r r' h => by
        have a := h (2, 20) (by simp); have b := h (3, 32) (by simp); have d := h (10, 4) (by simp)
        simp only at a b d
        rw [a, b, d]) (by decide) u (by rw [p1, r1]) ⟨by rw [e, h13]; rfl, by rw [e, h14]; rfl, by rw [v1]; exact c0, by rw [v1]; exact d0⟩
      exact ⟨w, g2, p2, k2, z2⟩
    · obtain ⟨w, g2, p2, k2, z2⟩ := outer (gga_body8 E) (fun m r r' h => by
        have a := h (2, 34) (by simp); have b := h (3, 32) (by simp); have d := h (10, 4) (by simp)
        simp only at a b d
        rw [a, b, d]) (by decide) u (by rw [p1, r1]) ⟨by rw [e, h13]; rfl, by rw [e, h14]; rfl⟩
      exact ⟨w, g2, p2, k2, z2⟩
  obtain ⟨w, g2, p2, k2, z2⟩ := all
  obtain ⟨z, g3, p3, x3, r3, m3⟩ := gga_fin E w p2
  refine ⟨z, ((g0.trans g1).trans g2).trans g3, p3, ?_, by rw [m3, k2.mem, m1, m0], fun q hq => ?_⟩
  · rw [x3, z2, v1, z0, e, m1, m0]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), e]

end Ki.Vec
