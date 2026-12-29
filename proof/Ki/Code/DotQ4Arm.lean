import Ki.Code.Blocks
/-! The loop of `dot` over blocks of 4 bits, AArch64: the instructions, then what they come to (`dot_q4_arm`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def q4a (E : Env) : Code := [
  (0x0, "e703271e", fun s => s.vec 4 7 (mk 32 1 fun _ => 0)),  -- fmov s7, wzr
  (0x4, "450300b4", fun s => (s.cmp 0 (s.r 5) 0).jump 4 108 fun a b => a == b),  -- cbz x5, #104
  (0x8, "4004c13c", fun s => (s.vec 0 0 (mk 8 16 fun i => s.mem (s.r 2 + BitVec.ofNat 64 i))).keep 4 2 (s.r 2 + 16)),  -- ldr q0, [x2], #16
  (0xc, "6210c1ac", fun s => ((s.vec 0 2 (mk 8 16 fun i => s.mem (s.r 3 + BitVec.ofNat 64 (0 + i)))).vec 0 4 (mk 8 16 fun i => s.mem (s.r 3 + BitVec.ofNat 64 (16 + i)))).keep 4 3 (s.r 3 + 32)),  -- ldp q2, q4, [x3], #32
  (0x10, "e5e5004f", fun s => s.vec 4 5 (mk 8 16 fun _ => 15#8)),  -- movi v5.16b, #15
  (0x14, "011c254e", fun s => s.vec 4 1 (mk 8 16 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 5) i)),  -- and v1.16b, v0.16b, v5.16b
  (0x18, "00040c6f", fun s => s.vec 4 0 (mk 8 16 fun i => lane 8 (s.v 0) i >>> 4)),  -- ushr v0.16b, v0.16b, #4
  (0x1c, "05e5004f", fun s => s.vec 4 5 (mk 8 16 fun _ => 8#8)),  -- movi v5.16b, #8
  (0x20, "2184256e", fun s => s.vec 4 1 (mk 8 16 fun i => lane 8 (s.v 1) i - lane 8 (s.v 5) i)),  -- sub v1.16b, v1.16b, v5.16b
  (0x24, "0084256e", fun s => s.vec 4 0 (mk 8 16 fun i => lane 8 (s.v 0) i - lane 8 (s.v 5) i)),  -- sub v0.16b, v0.16b, v5.16b
  (0x28, "25c0220e", fun s => s.vec 4 5 (mk 16 8 fun i => (lane 8 (s.v 1) (i)).signExtend 16 * (lane 8 (s.v 2) (i)).signExtend 16)),  -- smull v5.8h, v1.8b, v2.8b
  (0x2c, "26c0224e", fun s => s.vec 4 6 (mk 16 8 fun i => (lane 8 (s.v 1) (8 + i)).signExtend 16 * (lane 8 (s.v 2) (8 + i)).signExtend 16)),  -- smull2 v6.8h, v1.16b, v2.16b
  (0x30, "a328604e", fun s => s.vec 4 3 (mk 32 4 fun i => (lane 16 (s.v 5) (2 * i)).signExtend 32 + (lane 16 (s.v 5) (2 * i + 1)).signExtend 32)),  -- saddlp v3.4s, v5.8h
  (0x34, "c368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 6) (2 * i)).signExtend 32 + (lane 16 (s.v 6) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v6.8h
  (0x38, "05c0240e", fun s => s.vec 4 5 (mk 16 8 fun i => (lane 8 (s.v 0) (i)).signExtend 16 * (lane 8 (s.v 4) (i)).signExtend 16)),  -- smull v5.8h, v0.8b, v4.8b
  (0x3c, "06c0244e", fun s => s.vec 4 6 (mk 16 8 fun i => (lane 8 (s.v 0) (8 + i)).signExtend 16 * (lane 8 (s.v 4) (8 + i)).signExtend 16)),  -- smull2 v6.8h, v0.16b, v4.16b
  (0x40, "a368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 5) (2 * i)).signExtend 32 + (lane 16 (s.v 5) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v5.8h
  (0x44, "c368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 6) (2 * i)).signExtend 32 + (lane 16 (s.v 6) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v6.8h
  (0x48, "63b8b14e", fun s => s.vec 4 3 (mk 32 1 fun _ => lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)),  -- addv s3, v3.4s
  (0x4c, "63d8215e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.itof (lane 32 (s.v 3) 0))),  -- scvtf s3, s3
  (0x50, "c54540bc", fun s => (s.vec 0 5 (mk 32 1 fun _ => ld s.mem (s.r 14) 4)).keep 4 14 (s.r 14 + 4)),  -- ldr s5, [x14], #4
  (0x54, "464540bc", fun s => (s.vec 0 6 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)).keep 4 10 (s.r 10 + 4)),  -- ldr s6, [x10], #4
  (0x58, "a508261e", fun s => s.vec 4 5 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0))),  -- fmul s5, s5, s6
  (0x5c, "a308231e", fun s => s.vec 4 3 (mk 32 1 fun _ => E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 3) 0))),  -- fmul s3, s5, s3
  (0x60, "e728231e", fun s => s.vec 4 7 (mk 32 1 fun _ => E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 3) 0))),  -- fadd s7, s7, s3
  (0x64, "a50400d1", fun s => s.keep 4 5 (s.r 5 - 1)),  -- sub x5, x5, #1
  (0x68, "e7ffff17", fun s => { s with pc := 4 }),  -- b #-100
  (0x6c, "e000261e", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- fmov w0, s7

theorem q4a_bytes (E : Env) : (q4a E).fits 0 112 = true ∧ ((Ki.Code.ops.find? (·.name = "arm dot-q4")).map (·.code)) = some (q4a E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm dot-q4")).map (·.code)) = some (q4a Env.any).bytes)

theorem q4a_st (E : Env) (s : State) (hp : s.pc = 0x4) : ∃ t, Go (q4a E) s t ∧ (t.pc = if s.r 5 = 0 then 0x6c else 0x8) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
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

theorem q4a_a1 (E : Env) (s : State) (hp : s.pc = 0x8) : ∃ t, Go (q4a E) s t ∧ (t.pc = 0x28) ∧ (t.r 2 = s.r 2 + 16 ∧ t.r 3 = s.r 3 + 32) ∧ (∀ q, q ∉ [2, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 1) i = (s.mem (s.r 2 + BitVec.ofNat 64 i) &&& 15#8) - 8#8 ∧ lane 8 (t.v 0) i = (s.mem (s.r 2 + BitVec.ofNat 64 i) >>> 4) - 8#8 ∧ lane 8 (t.v 2) i = s.mem (s.r 3 + BitVec.ofNat 64 (0 + i)) ∧ lane 8 (t.v 4) i = s.mem (s.r 3 + BitVec.ofNat 64 (16 + i))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q4a_a2 (E : Env) (s : State) (hp : s.pc = 0x28) : ∃ t, Go (q4a E) s t ∧ (t.pc = 0x48) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = ((lane 8 (s.v 1) (2 * k)).signExtend 32 * (lane 8 (s.v 2) (2 * k)).signExtend 32 + (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 2) ((2 * k + 1))).signExtend 32) + ((lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 2) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 2) (8 + (2 * k + 1))).signExtend 32) + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 4) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 4) ((2 * k + 1))).signExtend 32) + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 4) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 4) (8 + (2 * k + 1))).signExtend 32)) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, mul_8]

theorem q4a_a3 (E : Env) (s : State) (hp : s.pc = 0x48) : ∃ t, Go (q4a E) s t ∧ (t.pc = 0x4) ∧ (t.r 5 = s.r 5 - 1) ∧ (t.r 14 = s.r 14 + 4 ∧ t.r 10 = s.r 10 + 4) ∧ (∀ q, q ∉ [5, 10, 14] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.mul32 (ld s.mem (s.r 14) 4) (ld s.mem (s.r 10) 4)) (E.itof (lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 9 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q4a_body (E : Env) : Body (q4a E) E 0x8 0x6c 5 7 [(2, 16), (3, 32), (14, 4), (10, 4)] [2, 3, 5, 10, 14] (fun _ => True) (fun m r => E.mul32 (E.mul32 (ld m (r 14) 4) (ld m (r 10) 4)) (E.itof (bsum (w4 8) m (r 2) (r 3)))) := by
  intro s hp _
  obtain ⟨t1, g1, p1, c1, r1, m1, v1, a1⟩ := q4a_a1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q4a_a2 E t1 p1
  obtain ⟨t3, g3, p3, c3, d3, r3, m3, a3⟩ := q4a_a3 E t2 p2
  obtain ⟨t4, g4, p4, r4, v4, m4⟩ := q4a_st E t3 p3
  have em := m2.trans m1
  rw [r2] at c3 d3 r3
  refine ⟨t4, ((g1.trans g2).trans g3).trans g4, by rw [p4, c3, r1 5 (by decide)], by rw [r4, c3, r1 5 (by decide)], fun p hp => ?_, ⟨(m4.trans m3).trans em, fun q hq => ?_⟩, trivial, ?_⟩
  · rw [r4]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [r3 2 (by decide)]; exact c1.1
    · rw [r3 3 (by decide)]; exact c1.2
    · rw [d3.1, r1 14 (by decide)]
    · rw [d3.2, r1 10 (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4, r3 q (by simp [hq]), r1 q (by simp [hq])]
  rw [v4, a3, v2 7 (by decide), v1 7 (by decide), r2, r1 14 (by decide), r1 10 (by decide), em]
  congr 3
  refine sum32 (fun t => (w4 8) s.mem (s.r 2) t * w8 s.mem (s.r 3) t) (fun k => lane 32 (t2.v 3) k) fun k hk => ?_
  show lane 32 (t2.v 3) k = _
  rw [a2 k hk]
  try simp only [Nat.zero_add]
  rw [(a1 _ (by omega)).1, (a1 _ (by omega)).1, (a1 _ (by omega)).1, (a1 _ (by omega)).1, (a1 _ (by omega)).2.1, (a1 _ (by omega)).2.1, (a1 _ (by omega)).2.1, (a1 _ (by omega)).2.1]
  rw [(a1 _ (by omega)).2.2.1, (a1 _ (by omega)).2.2.1, (a1 _ (by omega)).2.2.1, (a1 _ (by omega)).2.2.1, (a1 _ (by omega)).2.2.2, (a1 _ (by omega)).2.2.2, (a1 _ (by omega)).2.2.2, (a1 _ (by omega)).2.2.2]
  simp only [nib_low', nib_high']
  have l : ∀ i < 16, (s.mem (s.r 2 + BitVec.ofNat 64 i) &&& 15#8).setWidth 32 - 8 = w4 8 s.mem (s.r 2) i := fun i hi => by simp only [w4, hi, ↓reduceIte]
  have h : ∀ i < 16, (s.mem (s.r 2 + BitVec.ofNat 64 i) >>> 4).setWidth 32 - 8 = w4 8 s.mem (s.r 2) (16 + i) := fun i hi => by
    have h1 : ¬ 16 + i < 16 := by omega
    simp only [w4, h1, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [l _ (by omega), l _ (by omega), l _ (by omega), l _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  simp only [quad, w8, Nat.zero_add, Nat.mul_add, Nat.reduceMul, ← Nat.add_assoc, Nat.reduceAdd]
  try rfl

theorem q4a_first (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q4a E) s t ∧ (t.pc = 0x4) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) := by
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

theorem q4a_fin (E : Env) (s : State) (hp : s.pc = 0x6c) : ∃ t, Go (q4a E) s t ∧ (t.pc = 112) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

/-- The loop of `dot` over blocks of 4 bits on AArch64, wherever it is run from: x2 and x3 hold where the first blocks of a and b begin, x14 and x10 where their
scales, x5 how many blocks there are. It comes to its end; x0 is `dotq` of them, whatever the operations on numbers with a point give; the memory is as it was, and
all registers but those of the list and the vectors. -/
theorem dot_q4_arm (E : Env) (s : State) (hp : s.pc = 0) :
    ∃ t, Go (q4a E) s t ∧ t.pc = 112 ∧ t.r 0 = wide (dotq E E.mul32 (w4 8) 16 s.mem (s.r 2) (s.r 3) (s.r 14) (s.r 10) (s.r 5).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 2, 3, 5, 10, 14] → t.r q = s.r q := by
  have hv : ∀ (m : W → BitVec 8) (r r' : Nat → W), (∀ p ∈ ([(2, 16), (3, 32), (14, 4), (10, 4)] : Moves), r p.1 = r' p.1) → E.mul32 (E.mul32 (ld m (r 14) 4) (ld m (r 10) 4)) (E.itof (bsum (w4 8) m (r 2) (r 3))) = E.mul32 (E.mul32 (ld m (r' 14) 4) (ld m (r' 10) 4)) (E.itof (bsum (w4 8) m (r' 2) (r' 3))) := fun m r r' h => by
    have a := h (2, 16) (by simp); have b := h (3, 32) (by simp); have c := h (14, 4) (by simp); have d := h (10, 4) (by simp)
    simp only at a b c d
    rw [a, b, c, d]
  have hmv : ∀ p ∈ ([(2, 16), (3, 32), (14, 4), (10, 4)] : Moves), ([(2, 16), (3, 32), (14, 4), (10, 4)] : Moves).lookup p.1 = some p.2 := by decide
  obtain ⟨u0, g0, p0, r0, m0, z0⟩ := q4a_first E s hp
  obtain ⟨u, g1, p1, r1, v1, m1⟩ := q4a_st E u0 p0
  have e := r1.trans r0
  obtain ⟨w, g2, p2, k2, z2⟩ := outer (q4a_body E) hv hmv u (by rw [p1, r1]) trivial
  obtain ⟨z, g3, p3, x3, r3, m3⟩ := q4a_fin E w p2
  refine ⟨z, ((g0.trans g1).trans g2).trans g3, p3, ?_, by rw [m3, k2.mem, m1, m0], fun q hq => ?_⟩
  · rw [x3, z2, v1, z0, e, m1, m0]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), e]

end Ki.Vec
