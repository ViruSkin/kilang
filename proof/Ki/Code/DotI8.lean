import Ki.Code.Lanes
/-! The loop of `dot` over i8, x86-64: the instructions, then what they come to (`dot_i8_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def i8x (E : Env) : Code := [
  (0x0, "8b0425fcff7f00", fun s => s.keep 7 0 (wide (ld s.mem (0x7ffffc) 4))),  -- mov eax,DWORD PTR ds:0x7ffffc
  (0x7, "85c0", fun s => s.cmp 2 (wide (low (s.r 0))) 0),  -- test eax,eax
  (0x9, "7556", fun s => s.jump 2 97 fun a b => a != b),  -- jne 0x61
  (0xb, "4989c9", fun s => s.keep 3 9 (s.r 1)),  -- mov r9,rcx
  (0xe, "4989d3", fun s => s.keep 3 11 (s.r 2)),  -- mov r11,rdx
  (0x11, "41ba01000000", fun s => s.keep 6 10 0x1),  -- mov r10d,0x1
  (0x17, "b801000000", fun s => s.keep 5 0 0x1),  -- mov eax,0x1
  (0x1c, "0fa2", fun s => s.cpuid E 2),  -- cpuid
  (0x1e, "81e100000018", fun s => s.set 6 1 (wide (low (s.r 1) &&& 0x18000000))),  -- and ecx,0x18000000
  (0x24, "81f900000018", fun s => s.cmp 6 (wide (low (s.r 1))) 0x18000000),  -- cmp ecx,0x18000000
  (0x2a, "7524", fun s => s.jump 2 80 fun a b => a != b),  -- jne 0x50
  (0x2c, "31c9", fun s => s.set 2 1 0),  -- xor ecx,ecx
  (0x2e, "0f01d0", fun s => s.xgetbv E 3),  -- xgetbv
  (0x31, "83e006", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x6))),  -- and eax,0x6
  (0x34, "83f806", fun s => s.cmp 3 (wide (low (s.r 0))) 0x6),  -- cmp eax,0x6
  (0x37, "7517", fun s => s.jump 2 80 fun a b => a != b),  -- jne 0x50
  (0x39, "b807000000", fun s => s.keep 5 0 0x7),  -- mov eax,0x7
  (0x3e, "31c9", fun s => s.set 2 1 0),  -- xor ecx,ecx
  (0x40, "0fa2", fun s => s.cpuid E 2),  -- cpuid
  (0x42, "f7c320000000", fun s => s.cmp 6 (wide (low (s.r 3) &&& 0x20)) 0),  -- test ebx,0x20
  (0x48, "7406", fun s => s.jump 2 80 fun a b => a == b),  -- je 0x50
  (0x4a, "41ba02000000", fun s => s.keep 6 10 0x2),  -- mov r10d,0x2
  (0x50, "44891425fcff7f00", fun s => s.store4 8 (0x7ffffc) (low (s.r 10))),  -- mov DWORD PTR ds:0x7ffffc,r10d
  (0x58, "4489d0", fun s => s.keep 3 0 (wide (low (s.r 10)))),  -- mov eax,r10d
  (0x5b, "4c89c9", fun s => s.keep 3 1 (s.r 9)),  -- mov rcx,r9
  (0x5e, "4c89da", fun s => s.keep 3 2 (s.r 11)),  -- mov rdx,r11
  (0x61, "83f802", fun s => s.cmp 3 (wide (low (s.r 0))) 0x2),  -- cmp eax,0x2
  (0x64, "7552", fun s => s.jump 2 184 fun a b => a != b),  -- jne 0xb8
  (0x66, "4d89c2", fun s => s.keep 3 10 (s.r 8)),  -- mov r10,r8
  (0x69, "4983e2e0", fun s => s.set 4 10 (s.r 10 &&& 0xffffffffffffffe0)),  -- and r10,0xffffffffffffffe0
  (0x6d, "c5e1efdb", fun s => s.vec 4 3 0),  -- vpxor xmm3,xmm3,xmm3
  (0x71, "4531c9", fun s => s.set 3 9 0),  -- xor r9d,r9d
  (0x74, "4d39d1", fun s => s.cmp 3 (s.r 9) (s.r 10)),  -- cmp r9,r10
  (0x77, "7330", fun s => s.jump 2 169 fun a b => !a.ult b),  -- jae 0xa9
  (0x79, "c4a27d20040e", fun s => s.vec 6 0 (mk 16 16 fun i => (s.mem (s.r 6 + s.r 9 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm0,XMMWORD PTR [rsi+r9*1]
  (0x7f, "c4a27d200c0f", fun s => s.vec 6 1 (mk 16 16 fun i => (s.mem (s.r 7 + s.r 9 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm1,XMMWORD PTR [rdi+r9*1]
  (0x85, "c5fdf5c1", fun s => s.vec 4 0 (madd 8 (s.v 0) (s.v 1))),  -- vpmaddwd ymm0,ymm0,ymm1
  (0x89, "c4a27d204c0e10", fun s => s.vec 7 1 (mk 16 16 fun i => (s.mem (s.r 6 + s.r 9 + 0x10 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm1,XMMWORD PTR [rsi+r9*1+0x10]
  (0x90, "c4a27d20540f10", fun s => s.vec 7 2 (mk 16 16 fun i => (s.mem (s.r 7 + s.r 9 + 0x10 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm2,XMMWORD PTR [rdi+r9*1+0x10]
  (0x97, "c5f5f5ca", fun s => s.vec 4 1 (madd 8 (s.v 1) (s.v 2))),  -- vpmaddwd ymm1,ymm1,ymm2
  (0x9b, "c5e5fed8", fun s => s.vec 4 3 (addd 8 (s.v 3) (s.v 0))),  -- vpaddd ymm3,ymm3,ymm0
  (0x9f, "c5e5fed9", fun s => s.vec 4 3 (addd 8 (s.v 3) (s.v 1))),  -- vpaddd ymm3,ymm3,ymm1
  (0xa3, "4983c120", fun s => s.set 4 9 (s.r 9 + 0x20)),  -- add r9,0x20
  (0xa7, "ebcb", fun s => { s with pc := 116 }),  -- jmp 0x74
  (0xa9, "c4e37d39d901", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 3) (i + 4))),  -- vextracti128 xmm1,ymm3,0x1
  (0xaf, "c5e1fed9", fun s => s.vec 4 3 (addd 4 (s.v 3) (s.v 1))),  -- vpaddd xmm3,xmm3,xmm1
  (0xb3, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0xb6, "eb61", fun s => { s with pc := 281 }),  -- jmp 0x119
  (0xb8, "4d89c2", fun s => s.keep 3 10 (s.r 8)),  -- mov r10,r8
  (0xbb, "4983e2f0", fun s => s.set 4 10 (s.r 10 &&& 0xfffffffffffffff0)),  -- and r10,0xfffffffffffffff0
  (0xbf, "660fefdb", fun s => s.sse 4 3 0),  -- pxor xmm3,xmm3
  (0xc3, "4531c9", fun s => s.set 3 9 0),  -- xor r9d,r9d
  (0xc6, "4d39d1", fun s => s.cmp 3 (s.r 9) (s.r 10)),  -- cmp r9,r10
  (0xc9, "734e", fun s => s.jump 2 281 fun a b => !a.ult b),  -- jae 0x119
  (0xcb, "f3420f6f040e", fun s => s.sse 6 0 (mk 8 16 fun i => s.mem (s.r 6 + s.r 9 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [rsi+r9*1]
  (0xd1, "f3420f6f0c0f", fun s => s.sse 6 1 (mk 8 16 fun i => s.mem (s.r 7 + s.r 9 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [rdi+r9*1]
  (0xd7, "660f6fd0", fun s => s.sse 4 2 (s.v 0)),  -- movdqa xmm2,xmm0
  (0xdb, "660f60d2", fun s => s.sse 4 2 (mk 8 16 fun i => lane 8 (s.v 2) (i / 2))),  -- punpcklbw xmm2,xmm2
  (0xdf, "660f71e208", fun s => s.sse 5 2 (mk 16 8 fun i => (lane 16 (s.v 2) i).sshiftRight 8)),  -- psraw xmm2,0x8
  (0xe4, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0xe8, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0xec, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0xf1, "660ff5d4", fun s => s.sse 4 2 (madd 4 (s.v 2) (s.v 4))),  -- pmaddwd xmm2,xmm4
  (0xf5, "660ffeda", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 2))),  -- paddd xmm3,xmm2
  (0xf9, "660f68c0", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) (8 + i / 2))),  -- punpckhbw xmm0,xmm0
  (0xfd, "660f71e008", fun s => s.sse 5 0 (mk 16 8 fun i => (lane 16 (s.v 0) i).sshiftRight 8)),  -- psraw xmm0,0x8
  (0x102, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x106, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x10b, "660ff5c1", fun s => s.sse 4 0 (madd 4 (s.v 0) (s.v 1))),  -- pmaddwd xmm0,xmm1
  (0x10f, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x113, "4983c110", fun s => s.set 4 9 (s.r 9 + 0x10)),  -- add r9,0x10
  (0x117, "ebad", fun s => { s with pc := 198 }),  -- jmp 0xc6
  (0x119, "660f70c34e", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [2, 3, 0, 1] i))),  -- pshufd xmm0,xmm3,0x4e
  (0x11e, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x122, "660f70c3b1", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [1, 0, 3, 2] i))),  -- pshufd xmm0,xmm3,0xb1
  (0x127, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x12b, "660f7ed8", fun s => s.keep 4 0 (wide (lane 32 (s.v 3) 0))),  -- movd eax,xmm3
  (0x12f, "4d39c1", fun s => s.cmp 3 (s.r 9) (s.r 8)),  -- cmp r9,r8
  (0x132, "7314", fun s => s.jump 2 328 fun a b => !a.ult b),  -- jae 0x148
  (0x134, "420fbe0c0e", fun s => s.keep 5 1 (wide ((s.mem (s.r 6 + s.r 9)).signExtend 32))),  -- movsx ecx,BYTE PTR [rsi+r9*1]
  (0x139, "420fbe140f", fun s => s.keep 5 2 (wide ((s.mem (s.r 7 + s.r 9)).signExtend 32))),  -- movsx edx,BYTE PTR [rdi+r9*1]
  (0x13e, "0fafca", fun s => s.set 3 1 (wide (low (s.r 1) * low (s.r 2)))),  -- imul ecx,edx
  (0x141, "01c8", fun s => s.set 2 0 (wide (low (s.r 0) + low (s.r 1)))),  -- add eax,ecx
  (0x143, "49ffc1", fun s => s.set 3 9 (s.r 9 + 1)),  -- inc r9
  (0x146, "ebe7", fun s => { s with pc := 303 }),  -- jmp 0x12f
  (0x148, "4863c0", fun s => s.keep 3 0 ((low (s.r 0)).signExtend 64))]  -- movsxd rax,eax


theorem i8x_bytes (E : Env) : (i8x E).fits 0 331 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-i8")).map (·.code)) = some (i8x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-i8")).map (·.code)) = some (i8x ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

/-- What a loop leaves as it was. -/
structure Kept (s t : State) : Prop where
  mem : t.mem = s.mem
  r : ∀ q, q ∉ [0, 1, 2, 3, 9, 10, 11] → t.r q = s.r q

theorem Kept.trans {s t u : State} (h : Kept s t) (g : Kept t u) : Kept s u := ⟨g.mem.trans h.mem, fun q hq => (g.r q hq).trans (h.r q hq)⟩

theorem avx_round (E : Env) (s : State) (i : Nat) (hp : s.pc = 0x79) (hi : s.r 9 = BitVec.ofNat 64 i) :
    ∃ t, Go (i8x E) s t ∧ t.pc = 0x74 ∧ t.r 9 = BitVec.ofNat 64 (i + 32) ∧ t.r 10 = s.r 10 ∧ Kept s t ∧ ∀ k < 8, lane 32 (t.v 3) k = lane 32 (s.v 3) k +
      (term s.mem (s.r 6) (s.r 7) (i + 2 * k) + term s.mem (s.r 6) (s.r 7) (i + (2 * k + 1))) +
      (term s.mem (s.r 6) (s.r 7) (i + (16 + 2 * k)) + term s.mem (s.r 6) (s.r 7) (i + (16 + (2 * k + 1)))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, ?_, rfl, ⟨rfl, fun q hq => ?_⟩, fun k hk => ?_⟩
  · simp only [State.set, State.vec, put_same, hi, BitVec.ofNat_add]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.vec, put, hq]
  · simp (disch := omega) only [State.vec, State.set, put_same, put_other, addd, madd, lane_mk, sext_sext, term, hi, BitVec.ofNat_add, BitVec.add_assoc, ne_eq]
    rfl

theorem sse_a (E : Env) (s : State) (hp : s.pc = 0xcb) : ∃ t, Go (i8x E) s t ∧ t.pc = 0xd7 ∧ t.r 9 = s.r 9 ∧ t.r 10 = s.r 10 ∧ Kept s t ∧ t.v 3 = s.v 3 ∧ (∀ k < 16, lane 8 (t.v 0) k = s.mem (s.r 6 + s.r 9 + BitVec.ofNat 64 k)) ∧ ∀ k < 16, lane 8 (t.v 1) k = s.mem (s.r 7 + s.r 9 + BitVec.ofNat 64 k) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, ⟨rfl, fun q hq => ?_⟩, rfl, fun k hk => ?_, fun k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.sse, State.vec, put, hq]
  · simp (disch := omega) only [↓lane_sse', ↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, addd, madd, lane_mk, lane_twice, lane_twice', spread, sext_sext]
  · simp (disch := omega) only [↓lane_sse', ↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, addd, madd, lane_mk, lane_twice, lane_twice', spread, sext_sext]

theorem sse_b (E : Env) (s : State) (hp : s.pc = 0xd7) : ∃ t, Go (i8x E) s t ∧ t.pc = 0xf9 ∧ t.r 9 = s.r 9 ∧ t.r 10 = s.r 10 ∧ Kept s t ∧ t.v 0 = s.v 0 ∧ t.v 1 = s.v 1 ∧ ∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, ⟨rfl, fun q hq => ?_⟩, rfl, rfl, fun k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.sse, State.vec, put, hq]
  · simp (disch := omega) only [↓lane_sse', ↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, addd, madd, lane_mk, lane_twice, lane_twice', spread, sext_sext]

theorem sse_c (E : Env) (s : State) (hp : s.pc = 0xf9) : ∃ t, Go (i8x E) s t ∧ t.pc = 0xc6 ∧ t.r 9 = s.r 9 + 0x10 ∧ t.r 10 = s.r 10 ∧ Kept s t ∧ ∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, by simp only [State.set, State.sse, State.vec, put_same], rfl, ⟨rfl, fun q hq => ?_⟩, fun k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.sse, State.vec, put, hq]
  · simp (disch := omega) only [↓lane_sse', ↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, addd, madd, lane_mk, lane_twice, lane_twice', spread, sext_sext]

theorem sse_round (E : Env) (s : State) (i : Nat) (hp : s.pc = 0xcb) (hi : s.r 9 = BitVec.ofNat 64 i) :
    ∃ t, Go (i8x E) s t ∧ t.pc = 0xc6 ∧ t.r 9 = BitVec.ofNat 64 (i + 16) ∧ t.r 10 = s.r 10 ∧ Kept s t ∧ ∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k +
      (term s.mem (s.r 6) (s.r 7) (i + 2 * k) + term s.mem (s.r 6) (s.r 7) (i + (2 * k + 1))) +
      (term s.mem (s.r 6) (s.r 7) (i + (8 + 2 * k)) + term s.mem (s.r 6) (s.r 7) (i + (8 + (2 * k + 1)))) := by
  obtain ⟨t, g, p1, p2, p3, p4, p5, p6, p7⟩ := sse_a E s hp
  obtain ⟨u, g', q1, q2, q3, q4, q5, q6, q7⟩ := sse_b E t p1
  obtain ⟨w, g'', w1, w2, w3, w4, w5⟩ := sse_c E u q1
  refine ⟨w, (g.trans g').trans g'', w1, ?_, w3.trans (q3.trans p3), (p4.trans q4).trans w4, fun k hk => ?_⟩
  · rw [w2, q2, p2, hi, BitVec.ofNat_add]; rfl
  · simp (disch := omega) only [w5, q5, q6, q7, p5, p6, p7, term, hi, BitVec.ofNat_add, BitVec.add_assoc]

theorem avx_loop (E : Env) : ∀ (q : Nat) (s : State) (i : Nat), s.pc = 0x74 → s.r 9 = BitVec.ofNat 64 i → s.r 10 = BitVec.ofNat 64 (i + 32 * q) → i + 32 * q < 2 ^ 64 →
    hsum (s.v 3) 8 = dot8 s.mem (s.r 6) (s.r 7) i →
    ∃ t, Go (i8x E) s t ∧ t.pc = 0xa9 ∧ t.r 9 = BitVec.ofNat 64 (i + 32 * q) ∧ Kept s t ∧ hsum (t.v 3) 8 = dot8 s.mem (s.r 6) (s.r 7) (i + 32 * q) := by
  intro q
  induction q with
  | zero =>
    intro s i hp h9 h10 _ hs
    refine ⟨?t, ?g, ?p⟩
    case g =>
      refine .at 0x74 hp rfl (.at 0x77 (by simp [State.cmp, hp]) rfl ?_)
      exact .refl _
    refine ⟨?_, h9, ⟨rfl, fun _ _ => rfl⟩, hs⟩
    simp [State.cmp, State.jump, h9, h10, BitVec.ult]
  | succ q ih =>
    intro s i hp h9 h10 hn hs
    obtain ⟨t, g, p1, p2, p3, p4, p5⟩ := avx_round E (((s.cmp 3 (s.r 9) (s.r 10))).jump 2 169 fun a b => !a.ult b) i
      (by simp [State.cmp, State.jump, h9, h10, hp, ult_ofNat (show i < 2 ^ 64 by omega) hn]) h9
    have p4 : Kept s t := ⟨p4.mem, p4.r⟩
    have r6 := p4.r 6 (by decide); have r7 := p4.r 7 (by decide)
    obtain ⟨u, g', q1, q2, q3, q4⟩ := ih t (i + 32) p1 p2 (by rw [p3]; show s.r 10 = _; rw [h10]; congr 1; omega) (by omega) (by
      rw [p4.mem, r6, r7, dot8_add, ← hs]
      simp (disch := omega) only [hsum, part, p5]
      show _ = _
      simp only [State.jump, State.cmp]
      generalize term s.mem (s.r 6) (s.r 7) = f
      generalize s.v 3 = v
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, BitVec.zero_add]
      ac_rfl)
    refine ⟨u, .trans (.at 0x74 hp rfl (.at 0x77 (by simp [State.cmp, hp]) rfl g)) g', q1, ?_, p4.trans q3, ?_⟩
    · rw [q2]; congr 1; omega
    · rw [q4, p4.mem, r6, r7]; congr 1; omega
theorem sse_loop (E : Env) : ∀ (q : Nat) (s : State) (i : Nat), s.pc = 0xc6 → s.r 9 = BitVec.ofNat 64 i → s.r 10 = BitVec.ofNat 64 (i + 16 * q) → i + 16 * q < 2 ^ 64 →
    hsum (s.v 3) 4 = dot8 s.mem (s.r 6) (s.r 7) i →
    ∃ t, Go (i8x E) s t ∧ t.pc = 0x119 ∧ t.r 9 = BitVec.ofNat 64 (i + 16 * q) ∧ Kept s t ∧ hsum (t.v 3) 4 = dot8 s.mem (s.r 6) (s.r 7) (i + 16 * q) := by
  intro q
  induction q with
  | zero =>
    intro s i hp h9 h10 _ hs
    refine ⟨?t, ?g, ?p⟩
    case g =>
      refine .at 0xc6 hp rfl (.at 0xc9 (by simp [State.cmp, hp]) rfl ?_)
      exact .refl _
    refine ⟨?_, h9, ⟨rfl, fun _ _ => rfl⟩, hs⟩
    simp [State.cmp, State.jump, h9, h10, BitVec.ult]
  | succ q ih =>
    intro s i hp h9 h10 hn hs
    obtain ⟨t, g, p1, p2, p3, p4, p5⟩ := sse_round E (((s.cmp 3 (s.r 9) (s.r 10))).jump 2 281 fun a b => !a.ult b) i
      (by simp [State.cmp, State.jump, h9, h10, hp, ult_ofNat (show i < 2 ^ 64 by omega) hn]) h9
    have p4 : Kept s t := ⟨p4.mem, p4.r⟩
    have r6 := p4.r 6 (by decide); have r7 := p4.r 7 (by decide)
    obtain ⟨u, g', q1, q2, q3, q4⟩ := ih t (i + 16) p1 p2 (by rw [p3]; show s.r 10 = _; rw [h10]; congr 1; omega) (by omega) (by
      rw [p4.mem, r6, r7, dot8_add, ← hs]
      simp (disch := omega) only [hsum, part, p5]
      show _ = _
      simp only [State.jump, State.cmp]
      generalize term s.mem (s.r 6) (s.r 7) = f
      generalize s.v 3 = v
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, BitVec.zero_add]
      ac_rfl)
    refine ⟨u, .trans (.at 0xc6 hp rfl (.at 0xc9 (by simp [State.cmp, hp]) rfl g)) g', q1, ?_, p4.trans q3, ?_⟩
    · rw [q2]; congr 1; omega
    · rw [q4, p4.mem, r6, r7]; congr 1; omega
theorem p0 (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0xb ∨ t.pc = 0x61) ∧ Kept s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]

theorem p1 (E : Env) (s : State) (hp : s.pc = 0xb) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x2c ∨ t.pc = 0x50) ∧ Kept s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]

theorem p2 (E : Env) (s : State) (hp : s.pc = 0x2c) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x39 ∨ t.pc = 0x50) ∧ Kept s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]

theorem p3 (E : Env) (s : State) (hp : s.pc = 0x39) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x4a ∨ t.pc = 0x50) ∧ Kept s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]

theorem p4 (E : Env) (s : State) (hp : s.pc = 0x4a) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x50) ∧ Kept s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 1 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩⟩
  · exact rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]

theorem p6 (E : Env) (s : State) (hp : s.pc = 0x61) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x66 ∨ t.pc = 0xb8) ∧ Kept s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]


/-- What changes on the way to the loops: a few registers and the 4 bytes where the answer of the processor is kept. -/
structure Near (s t : State) : Prop where
  mem : ∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x
  r : ∀ q, q ∉ [0, 1, 2, 3, 9, 10, 11] → t.r q = s.r q
theorem Kept.near {s t : State} (h : Kept s t) : Near s t := ⟨fun x _ => by rw [h.mem], h.r⟩
theorem Near.trans {s t u : State} (h : Near s t) (g : Near t u) : Near s u := ⟨fun x hx => (g.mem x hx).trans (h.mem x hx), fun q hq => (g.r q hq).trans (h.r q hq)⟩

theorem p5 (E : Env) (s : State) (hp : s.pc = 0x50) : ∃ t, Go (i8x E) s t ∧ t.pc = 0x61 ∧ Near s t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, ⟨fun x hx => ?_, fun q hq => ?_⟩⟩
  · have : ¬ (x - 0x7ffffc).toNat < 4 := by omega
    show (if (x - 0x7ffffc).toNat < 4 then _ else m x) = m x
    rw [ite_eq_right this]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.keep, State.store4, put, hq]

/-- Whatever the processor answers, one of the two loops is reached. -/
theorem begins (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x66 ∨ t.pc = 0xb8) ∧ Near s t := by
  have last : ∀ t, Go (i8x E) s t → Near s t → t.pc = 0x61 → ∃ u, Go (i8x E) s u ∧ (u.pc = 0x66 ∨ u.pc = 0xb8) ∧ Near s u := fun t g n h =>
    let ⟨u, g', c, k⟩ := p6 E t h; ⟨u, g.trans g', c, n.trans k.near⟩
  have mid : ∀ t, Go (i8x E) s t → Near s t → t.pc = 0x50 → ∃ u, Go (i8x E) s u ∧ (u.pc = 0x66 ∨ u.pc = 0xb8) ∧ Near s u := fun t g n h =>
    let ⟨u, g', c, k⟩ := p5 E t h; last u (g.trans g') (n.trans k) c
  obtain ⟨t, g, c, k⟩ := p0 E s hp
  rcases c with c | c
  · obtain ⟨t1, g1, c1, k1⟩ := p1 E t c
    have g1 := g.trans g1; have k1 := k.near.trans k1.near
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, k2⟩ := p2 E t1 c1
      have g2 := g1.trans g2; have k2 := k1.trans k2.near
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, k3⟩ := p3 E t2 c2
        have g3 := g2.trans g3; have k3 := k2.trans k3.near
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, k4⟩ := p4 E t3 c3
          exact mid t4 (g3.trans g4) (k3.trans k4.near) c4
        · exact mid t3 g3 k3 c3
      · exact mid t2 g2 k2 c2
    · exact mid t1 g1 k1 c1
  · exact last t g k.near c

theorem avx_init (E : Env) (s : State) (hp : s.pc = 0x66) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x74) ∧ Kept s t ∧ t.r 9 = BitVec.ofNat 64 0 ∧ t.r 10 = BitVec.ofNat 64 (0 + 32 * ((s.r 8).toNat / 32)) ∧ hsum (t.v 3) 8 = 0 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩, rfl, ?_, ?_⟩
  · exact rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]
  · show r 8 &&& _ = _
    rw [mask (r 8) _ 5 (by decide)]
    congr 1
    dsimp only
    omega
  · simp (disch := omega) only [State.keep, hsum, ↓set_v, ↓lane_sse', State.vec, put_same, lane_zero]
    rfl
theorem sse_init (E : Env) (s : State) (hp : s.pc = 0xb8) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0xc6) ∧ Kept s t ∧ t.r 9 = BitVec.ofNat 64 0 ∧ t.r 10 = BitVec.ofNat 64 (0 + 16 * ((s.r 8).toNat / 16)) ∧ hsum (t.v 3) 4 = 0 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩, rfl, ?_, ?_⟩
  · exact rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]
  · show r 8 &&& _ = _
    rw [mask (r 8) _ 4 (by decide)]
    congr 1
    dsimp only
    omega
  · simp (disch := omega) only [State.keep, hsum, ↓set_v, ↓lane_sse', State.vec, put_same, lane_zero]
    rfl
theorem avx_end (E : Env) (s : State) (hp : s.pc = 0xa9) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x119) ∧ Kept s t ∧ t.r 9 = s.r 9 ∧ hsum (t.v 3) 4 = hsum (s.v 3) 8 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩, rfl, ?_⟩
  · exact rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]
  · simp (disch := omega) only [State.vec, put_same, put_other, hsum, addd, lane_half, lane_mk, Nat.reduceAdd, ne_eq]
    ac_rfl
theorem sum_up (E : Env) (s : State) (hp : s.pc = 0x119) : ∃ t, Go (i8x E) s t ∧ (t.pc = 0x12f) ∧ Kept s t ∧ t.r 9 = s.r 9 ∧ low (t.r 0) = hsum (s.v 3) 4 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ⟨rfl, fun q hq => ?_⟩, rfl, ?_⟩
  · exact rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.vec, State.sse, put, hq]
  · simp (disch := omega) only [State.keep, put_same, wide, low, ↓lane_sse', ↓sse_v, addd, lane_mk, hsum, BitVec.zero_add, Nat.reduceAdd]
    simp (disch := omega) only [↓lane_sse', ↓sse_v, addd, lane_mk, pick]
    rw [low_wide]; ac_rfl

theorem tail (E : Env) : ∀ (q : Nat) (s : State) (i : Nat), s.pc = 0x12f → s.r 9 = BitVec.ofNat 64 i → (s.r 8).toNat = i + q →
    low (s.r 0) = dot8 s.mem (s.r 6) (s.r 7) i →
    ∃ t, Go (i8x E) s t ∧ t.pc = 331 ∧ Kept s t ∧ t.r 0 = (dot8 s.mem (s.r 6) (s.r 7) (i + q)).signExtend 64 := by
  intro q
  induction q with
  | zero =>
    intro s i hp h9 h8 hs
    have e : s.r 9 = s.r 8 := by rw [h9]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, h8]; exact Nat.mod_eq_of_lt (by have := (s.r 8).isLt; omega)
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at e hs h9
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .step rfl (.step rfl (.at 0x148 (by simp [State.cmp, State.jump, e, BitVec.ult]) rfl ?_))
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, State.keep, e, BitVec.ult], ⟨rfl, fun q hq => ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.cmp, State.jump, put, hq]
    · simp only [State.keep, State.cmp, State.jump, put_same, hs, Nat.add_zero]
  | succ q ih =>
    intro s i hp h9 h8 hs
    have hlt : (s.r 9).ult (s.r 8) = true := by
      have := (s.r 8).isLt
      rw [h9]; simp only [BitVec.ult, BitVec.toNat_ofNat, h8, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have one : ∃ t, Go (i8x E) s t ∧ t.pc = 0x12f ∧ Kept s t ∧ t.r 9 = BitVec.ofNat 64 (i + 1) ∧ low (t.r 0) = dot8 s.mem (s.r 6) (s.r 7) (i + 1) := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      simp only at hlt hs h9
      refine ⟨?t1, ?g1, ?p1⟩
      case g1 =>
        refine .step rfl (.step rfl (.at 0x134 (by simp [State.cmp, State.jump, hlt]) rfl ?_))
        refine .at 0x139 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x13e (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x141 (by simp [State.cmp, State.jump, State.keep, State.set, hlt]) rfl ?_
        refine .at 0x143 (by simp [State.cmp, State.jump, State.keep, State.set, hlt]) rfl ?_
        refine .at 0x146 (by simp [State.cmp, State.jump, State.keep, State.set, hlt]) rfl ?_
        exact .refl _
      refine ⟨rfl, ⟨rfl, fun q hq => ?_⟩, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        simp [State.keep, State.set, State.cmp, State.jump, put, hq]
      · simp only [State.set, State.keep, State.cmp, State.jump, put]
        simp [h9, BitVec.ofNat_add]
      · simp only [dot8, ← hs, term, BitVec.ofNat_add]
        simp [State.set, State.keep, State.cmp, State.jump, put, low, wide, h9]
    obtain ⟨t, g, c, k, t9, t0⟩ := one
    have r6 := k.r 6 (by decide); have r7 := k.r 7 (by decide); have r8 := k.r 8 (by decide)
    obtain ⟨u, g', c', k', u0⟩ := ih t (i + 1) c t9 (by rw [r8, h8]; omega) (by rw [t0, k.mem, r6, r7])
    refine ⟨u, g.trans g', c', k.trans k', ?_⟩
    rw [u0, k.mem, r6, r7]; congr 2; omega

/-- The loop of `dot` over i8, wherever it is run from: rsi and rdi hold where the elements of a and b begin, r8 how many there are. It comes to its end; rax is the
sum of the products, in 32 bits with their sign; of the memory only the 4 bytes at 0x7ffffc may have changed (the elements do not lie there), and
of the registers rax, rcx, rdx, rbx, r9, r10, r11 and the vectors. It is so whatever `cpuid` answers. -/
theorem dot_i8_x86 (E : Env) (s : State) (hp : s.pc = 0)
    (ha : ∀ j < (s.r 8).toNat, 4 ≤ (s.r 6 + BitVec.ofNat 64 j - 0x7ffffc).toNat) (hb : ∀ j < (s.r 8).toNat, 4 ≤ (s.r 7 + BitVec.ofNat 64 j - 0x7ffffc).toNat) :
    ∃ t, Go (i8x E) s t ∧ t.pc = 331 ∧ t.r 0 = (dot8 s.mem (s.r 6) (s.r 7) (s.r 8).toNat).signExtend 64 ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 9, 10, 11] → t.r q = s.r q := by
  obtain ⟨t, g, c, k⟩ := begins E s hp
  have r6 := k.r 6 (by decide); have r7 := k.r 7 (by decide); have r8 := k.r 8 (by decide)
  have same : dot8 t.mem (t.r 6) (t.r 7) (t.r 8).toNat = dot8 s.mem (s.r 6) (s.r 7) (s.r 8).toNat := by
    rw [r6, r7, r8]; exact dot8_congr _ fun j hj => ⟨k.mem _ (ha j hj), k.mem _ (hb j hj)⟩
  -- from the sum of some first elements in four lanes on
  have rest : ∀ (u : State) (N : Nat), Go (i8x E) t u → Kept t u → u.pc = 0x119 → u.r 9 = BitVec.ofNat 64 N → N ≤ (t.r 8).toNat → hsum (u.v 3) 4 = dot8 t.mem (t.r 6) (t.r 7) N →
      ∃ t, Go (i8x E) s t ∧ t.pc = 331 ∧ t.r 0 = (dot8 s.mem (s.r 6) (s.r 7) (s.r 8).toNat).signExtend 64 ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 9, 10, 11] → t.r q = s.r q := by
    intro u N g1 k1 c1 u9 hN hu
    obtain ⟨w, g2, c2, k2, w9, w0⟩ := sum_up E u c1
    have k2 := k1.trans k2
    have w6 := k2.r 6 (by decide); have w7 := k2.r 7 (by decide); have w8 := k2.r 8 (by decide)
    obtain ⟨z, g3, c3, k3, z0⟩ := tail E ((t.r 8).toNat - N) w N c2 (by rw [w9, u9]) (by rw [w8]; omega) (by rw [w0, hu, k2.mem, w6, w7])
    have k3 := k.trans (k2.trans k3).near
    refine ⟨z, ((g.trans g1).trans g2).trans g3, c3, ?_, k3.mem, k3.r⟩
    rw [z0, k2.mem, w6, w7, ← same]; congr 2; omega
  have hlt := (t.r 8).isLt
  rcases c with c | c
  · obtain ⟨u, g1, c1, k1, u9, u10, u3⟩ := avx_init E t c
    obtain ⟨w, g2, c2, w9, k2, w3⟩ := avx_loop E _ u 0 c1 u9 u10 (by omega) (by rw [u3]; rfl)
    obtain ⟨z, g3, c3, k3, z9, z3⟩ := avx_end E w c2
    refine rest z _ ((g1.trans g2).trans g3) ((k1.trans k2).trans k3) c3 (by rw [z9, w9]) (by omega) ?_
    rw [z3, w3, k1.mem, k1.r 6 (by decide), k1.r 7 (by decide)]
  · obtain ⟨u, g1, c1, k1, u9, u10, u3⟩ := sse_init E t c
    obtain ⟨w, g2, c2, w9, k2, w3⟩ := sse_loop E _ u 0 c1 u9 u10 (by omega) (by rw [u3]; rfl)
    refine rest w _ (g1.trans g2) (k1.trans k2) c2 w9 (by omega) ?_
    rw [w3, k1.mem, k1.r 6 (by decide), k1.r 7 (by decide)]

end Ki.Vec
