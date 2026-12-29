import Ki.Code.Lanes
/-! The loop of `dot` over f32, x86-64: the instructions, then what they come to (`dot_f32_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def f32x (E : Env) : Code := [
  (0x0, "48c7c2fcffffff", fun s => s.keep 7 2 0xfffffffffffffffc),  -- mov rdx,0xfffffffffffffffc
  (0x7, "4c89c1", fun s => s.keep 3 1 (s.r 8)),  -- mov rcx,r8
  (0xa, "4821d1", fun s => s.set 3 1 (s.r 1 &&& s.r 2)),  -- and rcx,rdx
  (0xd, "4989ca", fun s => s.keep 3 10 (s.r 1)),  -- mov r10,rcx
  (0x10, "b800000000", fun s => s.keep 5 0 0x0),  -- mov eax,0x0
  (0x15, "488d6424f0", fun s => s.keep 5 4 (s.r 4 + 0xfffffffffffffff0)),  -- lea rsp,[rsp-0x10]
  (0x1a, "48890424", fun s => s.store8 4 (s.r 4) (s.r 0)),  -- mov QWORD PTR [rsp],rax
  (0x1e, "4889442408", fun s => s.store8 5 (s.r 4 + 0x8) (s.r 0)),  -- mov QWORD PTR [rsp+0x8],rax
  (0x23, "41b900000000", fun s => s.keep 6 9 0x0),  -- mov r9d,0x0
  (0x29, "0f57db", fun s => s.sse 3 3 0),  -- xorps xmm3,xmm3
  (0x2c, "4d39d1", fun s => s.cmp 3 (s.r 9) (s.r 10)),  -- cmp r9,r10
  (0x2f, "0f92c2", fun s => s.setb 3 2),  -- setb dl
  (0x32, "0fb6c2", fun s => s.keep 3 0 (((s.r 2).setWidth 8).setWidth 64)),  -- movzx eax,dl
  (0x35, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x38, "0f8421000000", fun s => s.jump 6 95 fun a b => a == b),  -- je 0x5f
  (0x3e, "4a8d0c8e", fun s => s.keep 4 1 (s.r 6 + s.r 9 * 4)),  -- lea rcx,[rsi+r9*4]
  (0x42, "0f1001", fun s => s.sse 3 0 (mk 32 4 fun i => ld s.mem (s.r 1 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm0,XMMWORD PTR [rcx]
  (0x45, "4a8d0c8f", fun s => s.keep 4 1 (s.r 7 + s.r 9 * 4)),  -- lea rcx,[rdi+r9*4]
  (0x49, "0f1009", fun s => s.sse 3 1 (mk 32 4 fun i => ld s.mem (s.r 1 + BitVec.ofNat 64 (4 * i)) 4)),  -- movups xmm1,XMMWORD PTR [rcx]
  (0x4c, "0f59c1", fun s => s.sse 3 0 (mk 32 4 fun i => E.mul32 (lane 32 (s.v 0) i) (lane 32 (s.v 1) i))),  -- mulps xmm0,xmm1
  (0x4f, "0f58d8", fun s => s.sse 3 3 (mk 32 4 fun i => E.add32 (lane 32 (s.v 3) i) (lane 32 (s.v 0) i))),  -- addps xmm3,xmm0
  (0x52, "4983c104", fun s => s.set 4 9 (s.r 9 + 0x4)),  -- add r9,0x4
  (0x56, "e9d1ffffff", fun s => { s with pc := 44 }),  -- jmp 0x2c
  (0x5b, "0f1f4000", fun s => { s with pc := s.pc + 4 }),  -- nop DWORD PTR [rax+0x0]
  (0x5f, "0f111c24", fun s => (s.store8 0 (s.r 4) (lane 64 (s.v 3) 0)).store8 4 (s.r 4 + 8) (lane 64 (s.v 3) 1)),  -- movups XMMWORD PTR [rsp],xmm3
  (0x63, "8b0424", fun s => s.keep 3 0 (wide (ld s.mem (s.r 4) 4))),  -- mov eax,DWORD PTR [rsp]
  (0x66, "8b5c2404", fun s => s.keep 4 3 (wide (ld s.mem (s.r 4 + 0x4) 4))),  -- mov ebx,DWORD PTR [rsp+0x4]
  (0x6a, "660f6ec0", fun s => s.sse 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm0,eax
  (0x6e, "660f6ecb", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm1,ebx
  (0x72, "0f28d1", fun s => s.sse 3 2 (s.v 1)),  -- movaps xmm2,xmm1
  (0x75, "f30f58d0", fun s => s.sse 4 2 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 2) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 2) i)),  -- addss xmm2,xmm0
  (0x79, "0f28c2", fun s => s.sse 3 0 (s.v 2)),  -- movaps xmm0,xmm2
  (0x7c, "660f7ec0", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- movd eax,xmm0
  (0x80, "890424", fun s => s.store4 3 (s.r 4) (low (s.r 0))),  -- mov DWORD PTR [rsp],eax
  (0x83, "8b442408", fun s => s.keep 4 0 (wide (ld s.mem (s.r 4 + 0x8) 4))),  -- mov eax,DWORD PTR [rsp+0x8]
  (0x87, "8b5c240c", fun s => s.keep 4 3 (wide (ld s.mem (s.r 4 + 0xc) 4))),  -- mov ebx,DWORD PTR [rsp+0xc]
  (0x8b, "660f6ec0", fun s => s.sse 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm0,eax
  (0x8f, "660f6ecb", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm1,ebx
  (0x93, "0f28d1", fun s => s.sse 3 2 (s.v 1)),  -- movaps xmm2,xmm1
  (0x96, "f30f58d0", fun s => s.sse 4 2 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 2) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 2) i)),  -- addss xmm2,xmm0
  (0x9a, "0f28c2", fun s => s.sse 3 0 (s.v 2)),  -- movaps xmm0,xmm2
  (0x9d, "8b1c24", fun s => s.keep 3 3 (wide (ld s.mem (s.r 4) 4))),  -- mov ebx,DWORD PTR [rsp]
  (0xa0, "660f6ecb", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm1,ebx
  (0xa4, "0f28d1", fun s => s.sse 3 2 (s.v 1)),  -- movaps xmm2,xmm1
  (0xa7, "f30f58d0", fun s => s.sse 4 2 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 2) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 2) i)),  -- addss xmm2,xmm0
  (0xab, "0f28c2", fun s => s.sse 3 0 (s.v 2)),  -- movaps xmm0,xmm2
  (0xae, "660f7ec0", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- movd eax,xmm0
  (0xb2, "890424", fun s => s.store4 3 (s.r 4) (low (s.r 0))),  -- mov DWORD PTR [rsp],eax
  (0xb5, "4d39c1", fun s => s.cmp 3 (s.r 9) (s.r 8)),  -- cmp r9,r8
  (0xb8, "0f92c2", fun s => s.setb 3 2),  -- setb dl
  (0xbb, "0fb6c2", fun s => s.keep 3 0 (((s.r 2).setWidth 8).setWidth 64)),  -- movzx eax,dl
  (0xbe, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0xc1, "0f843f000000", fun s => s.jump 6 262 fun a b => a == b),  -- je 0x106
  (0xc7, "428b048e", fun s => s.keep 4 0 (wide (ld s.mem (s.r 6 + s.r 9 * 4) 4))),  -- mov eax,DWORD PTR [rsi+r9*4]
  (0xcb, "428b1c8f", fun s => s.keep 4 3 (wide (ld s.mem (s.r 7 + s.r 9 * 4) 4))),  -- mov ebx,DWORD PTR [rdi+r9*4]
  (0xcf, "660f6ec0", fun s => s.sse 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm0,eax
  (0xd3, "660f6ecb", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm1,ebx
  (0xd7, "0f28d1", fun s => s.sse 3 2 (s.v 1)),  -- movaps xmm2,xmm1
  (0xda, "f30f59d0", fun s => s.sse 4 2 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 2) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 2) i)),  -- mulss xmm2,xmm0
  (0xde, "0f28c2", fun s => s.sse 3 0 (s.v 2)),  -- movaps xmm0,xmm2
  (0xe1, "8b1c24", fun s => s.keep 3 3 (wide (ld s.mem (s.r 4) 4))),  -- mov ebx,DWORD PTR [rsp]
  (0xe4, "660f6ecb", fun s => s.sse 4 1 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm1,ebx
  (0xe8, "0f28d1", fun s => s.sse 3 2 (s.v 1)),  -- movaps xmm2,xmm1
  (0xeb, "f30f58d0", fun s => s.sse 4 2 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 2) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 2) i)),  -- addss xmm2,xmm0
  (0xef, "0f28c2", fun s => s.sse 3 0 (s.v 2)),  -- movaps xmm0,xmm2
  (0xf2, "660f7ec0", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- movd eax,xmm0
  (0xf6, "890424", fun s => s.store4 3 (s.r 4) (low (s.r 0))),  -- mov DWORD PTR [rsp],eax
  (0xf9, "4983c101", fun s => s.set 4 9 (s.r 9 + 0x1)),  -- add r9,0x1
  (0xfd, "e9b3ffffff", fun s => { s with pc := 181 }),  -- jmp 0xb5
  (0x102, "0f1f4000", fun s => { s with pc := s.pc + 4 }),  -- nop DWORD PTR [rax+0x0]
  (0x106, "8b0424", fun s => s.keep 3 0 (wide (ld s.mem (s.r 4) 4))),  -- mov eax,DWORD PTR [rsp]
  (0x109, "488b1c24", fun s => s.keep 4 3 (ld s.mem (s.r 4) 8)),  -- mov rbx,QWORD PTR [rsp]
  (0x10d, "488d642410", fun s => s.keep 5 4 (s.r 4 + 0x10))]  -- lea rsp,[rsp+0x10]

theorem f32x_bytes (E : Env) : (f32x E).fits 0 274 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-f32")).map (·.code)) = some (f32x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-f32")).map (·.code)) = some (f32x ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

theorem f32x_first (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (f32x E) s t ∧ t.pc = 0x2c ∧ t.r 9 = 0 ∧ t.r 10 = BitVec.ofNat 64 (4 * ((s.r 8).toNat / 4)) ∧ t.r 4 = (s.r 4 + 0xfffffffffffffff0) ∧ (∀ q, q ∉ [0, 1, 2, 3, 9, 10, 4] → t.r q = s.r q) ∧ Out (s.r 4 + 0xfffffffffffffff0) s.mem t.mem ∧ ∀ k < 4, lane 32 (t.v 3) k = 0 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 10 refine .step rfl ?_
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

theorem f32x_one (E : Env) (s : State) (hp : s.pc = 0x2c) : ∃ t, Go (f32x E) s t ∧ t.pc = (if (s.r 9).ult (s.r 10) then 0x3e else 0x5f) ∧ (∀ q, q ∉ [0, 2] → t.r q = s.r q) ∧ t.v = s.v ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  cases h : (r 9).ult (r 10)
  · refine ⟨?ta, ?ga, ?pa⟩
    case ga =>
      iterate 5 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, State.setb, hq, not_false_eq_true]
  · refine ⟨?tb, ?gb, ?pb⟩
    case gb =>
      iterate 5 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, State.setb, hq, not_false_eq_true]

theorem f32x_two (E : Env) (s : State) (hp : s.pc = 0xb5) : ∃ t, Go (f32x E) s t ∧ t.pc = (if (s.r 9).ult (s.r 8) then 0xc7 else 0x106) ∧ (∀ q, q ∉ [0, 2] → t.r q = s.r q) ∧ t.v = s.v ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  cases h : (r 9).ult (r 8)
  · refine ⟨?ta, ?ga, ?pa⟩
    case ga =>
      iterate 5 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, State.setb, hq, not_false_eq_true]
  · refine ⟨?tb, ?gb, ?pb⟩
    case gb =>
      iterate 5 refine .step rfl ?_
      exact .refl _
    refine ⟨?_, ?_, rfl, rfl⟩
    · simp only [State.jump, State.cmp, State.keep, State.setb, State.less, put_same, h, ↓reduceIte, low8_0, low8_1, Bool.false_eq_true]
      try rfl
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, State.setb, hq, not_false_eq_true]

theorem f32x_store (E : Env) (s : State) (hp : s.pc = 0x5f) : ∃ t, Go (f32x E) s t ∧ t.pc = 0x63 ∧ (∀ q, t.r q = s.r q) ∧ Out (s.r 4) s.mem t.mem ∧ ld t.mem (s.r 4) 4 = lane 32 (s.v 3) 0 ∧ ld t.mem (s.r 4 + 4) 4 = lane 32 (s.v 3) 1 ∧ ld t.mem (s.r 4 + 8) 4 = lane 32 (s.v 3) 2 ∧ ld t.mem (s.r 4 + 12) 4 = lane 32 (s.v 3) 3 := by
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

theorem f32x_h1 (E : Env) (s : State) (hp : s.pc = 0x63) : ∃ t, Go (f32x E) s t ∧ t.pc = 0x83 ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ Out (s.r 4) s.mem t.mem ∧ ld t.mem (s.r 4) 4 = E.add32 (ld s.mem (s.r 4 + 4) 4) (ld s.mem (s.r 4) 4) ∧ ld t.mem (s.r 4 + 8) 4 = ld s.mem (s.r 4 + 8) 4 ∧ ld t.mem (s.r 4 + 12) 4 = ld s.mem (s.r 4 + 12) 4 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 9 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_other]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_other]

theorem f32x_h2 (E : Env) (s : State) (hp : s.pc = 0x83) : ∃ t, Go (f32x E) s t ∧ t.pc = 0xb5 ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ Out (s.r 4) s.mem t.mem ∧ ld t.mem (s.r 4) 4 = E.add32 (ld s.mem (s.r 4) 4) (E.add32 (ld s.mem (s.r 4 + 12) 4) (ld s.mem (s.r 4 + 8) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 14 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]

theorem f32x_t (E : Env) (s : State) (hp : s.pc = 0xc7) : ∃ t, Go (f32x E) s t ∧ t.pc = 0xb5 ∧ t.r 9 = s.r 9 + 1 ∧ (∀ q, q ∉ [0, 1, 2, 3, 9, 10] → t.r q = s.r q) ∧ Out (s.r 4) s.mem t.mem ∧ ld t.mem (s.r 4) 4 = E.add32 (ld s.mem (s.r 4) 4) (E.mul32 (ld s.mem (s.r 7 + s.r 9 * 4) 4) (ld s.mem (s.r 6 + s.r 9 * 4) 4)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 16 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact Out.st4 _ _ _ _ (by bv_omega)
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, ld_st4_same]

theorem f32x_fin (E : Env) (s : State) (hp : s.pc = 0x106) : ∃ t, Go (f32x E) s t ∧ t.pc = 274 ∧ t.r 0 = wide (ld s.mem (s.r 4) 4) ∧ t.r 4 = s.r 4 + 16 ∧ (∀ q, q ∉ [0, 1, 2, 3, 9, 10, 4] → t.r q = s.r q) ∧ t.mem = s.mem := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓jump_r, ↓store4_r, ↓store4_v, ↓store4_mem, ↓store8_r, ↓store8_v, ↓store8_mem, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl

theorem f32x_round (E : Env) (s : State) (hp : s.pc = 0x3e) : ∃ t, Go (f32x E) s t ∧ t.pc = 0x2c ∧ t.r 9 = s.r 9 + 4 ∧ t.r 10 = s.r 10 ∧ t.r 4 = s.r 4 ∧ (∀ q, q ∉ [0, 1, 9] → t.r q = s.r q) ∧ Out (s.r 4) s.mem t.mem ∧ ∀ k < 4, lane 32 (t.v 3) k = E.add32 (lane 32 (s.v 3) k) (E.mul32 (ld s.mem (s.r 6 + s.r 9 * 4 + BitVec.ofNat 64 (4 * k)) 4) (ld s.mem (s.r 7 + s.r 9 * 4 + BitVec.ofNat 64 (4 * k)) 4)) := by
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
abbrev f32x_free (s : State) (a : W) : Prop := ∀ i < 4 * (s.r 8).toNat, 16 ≤ (a + BitVec.ofNat 64 i - (s.r 4 + 0xfffffffffffffff0)).toNat

/-- What holds all the time: s is where all began, i the counter. -/
structure f32x_K (s : State) (i : Nat) (u : State) : Prop where
  cnt : u.r 9 = BitVec.ofNat 64 i
  sp : u.r 4 = (s.r 4 + 0xfffffffffffffff0)
  regs : ∀ q, q ∉ [0, 1, 2, 3, 9, 10, 4] → u.r q = s.r q
  out : Out (s.r 4 + 0xfffffffffffffff0) s.mem u.mem

structure f32x_I (E : Env) (s : State) (q : Nat) (u : State) : Prop extends f32x_K s (4 * q) u where
  pc : u.pc = 0x2c
  lim : u.r 10 = BitVec.ofNat 64 (4 * ((s.r 8).toNat / 4))
  acc : ∀ k < 4, lane 32 (u.v 3) k = lanes E.add32 0 (fun j => E.mul32 (elem32 s.mem (s.r 6) j) (elem32 s.mem (s.r 7) j)) 4 k (q)

theorem f32x_loop (E : Env) (s : State) (ha : f32x_free s (s.r 6)) (hb : f32x_free s (s.r 7)) (q : Nat) (u : State) (hq : 4 * q < 4 * ((s.r 8).toNat / 4)) (h : f32x_I E s q u) :
    ∃ t, Go (f32x E) u t ∧ f32x_I E s (q + 1) t := by
  have hn := (s.r 8).isLt
  have hlt : (u.r 9).ult (u.r 10) = true := by rw [h.cnt, h.lim, ult_ofNat (by omega) (by omega)]; simpa using hq
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := f32x_one E u h.pc
  rw [hlt] at p0
  obtain ⟨t1, g1, p1, c1, l1, s1, r1, o1, a1⟩ := f32x_round E t0 p0
  have e0 := r0 9 (by decide); have eL := r0 10 (by decide); have eS := r0 4 (by decide); have eA := r0 6 (by decide); have eB := r0 7 (by decide)
  have o1' : Out (s.r 4 + 0xfffffffffffffff0) u.mem t1.mem := by rw [← m0, ← h.sp, ← eS]; exact o1
  refine ⟨t1, g0.trans g1, ⟨?_, ?_, fun x hx => ?_, h.out.trans o1'⟩, p1, ?_, fun k hk => ?_⟩
  · rw [c1, e0, h.cnt]; bv_omega
  · rw [s1, eS, h.sp]
  · rw [r1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), r0 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), h.regs x hx]
  · rw [l1, eL, h.lim]
  · have w1 : s.r 6 + BitVec.ofNat 64 (4 * q) * 4 + BitVec.ofNat 64 (4 * k) = s.r 6 + BitVec.ofNat 64 (4 * (4 * q + k)) := by bv_omega
    have w2 : s.r 7 + BitVec.ofNat 64 (4 * q) * 4 + BitVec.ofNat 64 (4 * k) = s.r 7 + BitVec.ofNat 64 (4 * (4 * q + k)) := by bv_omega
    rw [a1 k hk, v0, h.acc k hk, e0, h.cnt, eA, eB, h.regs 6 (by decide), h.regs 7 (by decide), w1, w2, m0]
    show E.add32 _ (E.mul32 (elem32 u.mem _ _) (elem32 u.mem _ _)) = _
    rw [h.out.elem ha (by omega), h.out.elem hb (by omega)]
    rfl

/-- After j elements of what is left, from element i on, x being the sum before. -/
structure f32x_J (E : Env) (s : State) (i : Nat) (x : BitVec 32) (j : Nat) (u : State) : Prop extends f32x_K s (i + j) u where
  pc : u.pc = 0xb5
  acc : ld u.mem (s.r 4 + 0xfffffffffffffff0) 4 = rest E.add32 x (fun j => (fun x y => E.mul32 y x) (elem32 s.mem (s.r 6) j) (elem32 s.mem (s.r 7) j)) i j

theorem f32x_left (E : Env) (s : State) (ha : f32x_free s (s.r 6)) (hb : f32x_free s (s.r 7)) (i : Nat) (x : BitVec 32) (q : Nat) (u : State) (hq : q < (s.r 8).toNat - i) (h : f32x_J E s i x q u) :
    ∃ t, Go (f32x E) u t ∧ f32x_J E s i x (q + 1) t := by
  have hn := (s.r 8).isLt
  have hlt : (u.r 9).ult (u.r 8) = true := by
    rw [h.cnt, h.regs 8 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := f32x_two E u h.pc
  rw [hlt] at p0
  obtain ⟨t1, g1, p1, c1, r1, o1, a1⟩ := f32x_t E t0 p0
  have e0 := (r0 9 (by decide)).trans h.cnt; have eS := (r0 4 (by decide)).trans h.sp
  have eA := (r0 6 (by decide)).trans (h.regs 6 (by decide)); have eB := (r0 7 (by decide)).trans (h.regs 7 (by decide))
  rw [eS, m0] at o1 a1
  refine ⟨t1, g0.trans g1, ⟨?_, ?_, fun x hx => ?_, h.out.trans o1⟩, p1, ?_⟩
  · rw [c1, e0]; bv_omega
  · rw [r1 4 (by decide), eS]
  · rw [r1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), r0 x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢; omega), h.regs x hx]
  · have w1 : s.r 6 + BitVec.ofNat 64 (i + q) * 4 = s.r 6 + BitVec.ofNat 64 (4 * (i + q)) := by bv_omega
    have w2 : s.r 7 + BitVec.ofNat 64 (i + q) * 4 = s.r 7 + BitVec.ofNat 64 (4 * (i + q)) := by bv_omega
    rw [a1, h.acc, e0, eA, eB, w1, w2]
    show E.add32 _ (E.mul32 (elem32 u.mem _ _) (elem32 u.mem _ _)) = _
    rw [h.out.elem ha (by omega), h.out.elem hb (by omega)]
    rfl

/-- The loop of `dot` over f32 on x86-64, wherever it is run from: rsi and rdi hold where the elements of a and b begin, r8 how many there are; none of them lies in the
16 bytes under the stack pointer. It comes to its end; rax is `dot32` of them, whatever the operations on numbers with a point give; of the memory only those 16 bytes may
have changed, of the registers rax, rcx, rdx, rbx, r9, r10 and the vectors. -/
theorem dot_f32_x86 (E : Env) (s : State) (hp : s.pc = 0) (ha : f32x_free s (s.r 6)) (hb : f32x_free s (s.r 7)) :
    ∃ t, Go (f32x E) s t ∧ t.pc = 274 ∧ t.r 0 = wide (dot32 E.add32 E.mul32 (fun x y => E.mul32 y x) s.mem (s.r 6) (s.r 7) (s.r 8).toNat) ∧
      Out (s.r 4 + 0xfffffffffffffff0) s.mem t.mem ∧ ∀ q, q ∉ [0, 1, 2, 3, 9, 10] → t.r q = s.r q := by
  have hn := (s.r 8).isLt
  obtain ⟨t0, g0, p0, c0, l0, s0, r0, o0, a0⟩ := f32x_first E s hp
  have h0 : f32x_I E s 0 t0 := ⟨⟨c0, s0, r0, o0⟩, p0, l0, fun k hk => by rw [a0 k hk]; rfl⟩
  obtain ⟨t1, g1, h1⟩ := loop (f32x_I E s) _ (fun q u hq h => f32x_loop E s ha hb q u (by omega) h) ((s.r 8).toNat / 4) (Nat.le_refl _) t0 h0
  have hlt : (t1.r 9).ult (t1.r 10) = false := by rw [h1.cnt, h1.lim]; simp [BitVec.ult]
  obtain ⟨t2, g2, p2, r2, v2, m2⟩ := f32x_one E t1 h1.pc
  rw [hlt] at p2
  have S2 := (r2 4 (by decide)).trans h1.sp
  obtain ⟨t3, g3, p3, r3, o3, z0, z1, z2, z3⟩ := f32x_store E t2 p2
  rw [S2, m2] at o3
  rw [S2] at z0 z1 z2 z3
  have S3 := (r3 _).trans S2
  obtain ⟨t4, g4, p4, r4, o4, w0, w2, w3⟩ := f32x_h1 E t3 p3
  have S4 := (r4 4 (by decide)).trans S3
  obtain ⟨t5, g5, p5, r5, o5, x0⟩ := f32x_h2 E t4 p4
  rw [S3] at o4 w0 w2 w3
  rw [S4] at o5 x0
  have S5 := (r5 4 (by decide)).trans S4
  have R5 : ∀ q, q ∉ [0, 2, 3] → t5.r q = t1.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r5 q (by simp [hq]), r4 q (by simp [hq]), r3 q, r2 q (by simp [hq])]
  rw [w0, w2, w3] at x0
  rw [z0, z1, z2, z3, v2, h1.acc 0 (by omega), h1.acc 1 (by omega), h1.acc 2 (by omega), h1.acc 3 (by omega)] at x0
  obtain ⟨t6, g6, h6⟩ := loop (f32x_J E s (4 * ((s.r 8).toNat / 4)) _) _ (fun q u hq h => f32x_left E s ha hb _ _ q u hq h) ((s.r 8).toNat - 4 * ((s.r 8).toNat / 4)) (Nat.le_refl _) t5
    ⟨⟨(R5 9 (by decide)).trans (h1.cnt.trans (by simp)), S5, fun q hq => (R5 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega)).trans (h1.regs q hq), ((h1.out.trans o3).trans o4).trans o5⟩, p5, x0⟩
  have hlt6 : (t6.r 9).ult (t6.r 8) = false := by
    rw [h6.cnt, h6.regs 8 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨t7, g7, p7, r7, v7, m7⟩ := f32x_two E t6 h6.pc
  rw [hlt6] at p7
  obtain ⟨t8, g8, p8, x8, s8, r8, m8⟩ := f32x_fin E t7 p7
  have S7 := (r7 4 (by decide)).trans h6.sp
  refine ⟨t8, (((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8, p8, ?_, ?_, fun q hq => ?_⟩
  · rw [x8, S7, m7, h6.acc]; rfl
  · rw [m8, m7]; exact h6.out
  · by_cases e : q = 4
    · subst e; rw [s8, S7]; bv_omega
    · rw [r8 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega), r7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega), h6.regs q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq ⊢; omega)]

end Ki.Vec
