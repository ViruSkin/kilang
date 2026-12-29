import Ki.Code.Blocks
/-! The loop of `dot` over blocks of 8 bits, x86-64: the instructions, then what they come to (`dot_q8_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def q8x (E : Env) : Code := [
  (0x0, "8b0425fcff7f00", fun s => s.keep 7 0 (wide (ld s.mem (0x7ffffc) 4))),  -- mov eax,DWORD PTR ds:0x7ffffc
  (0x7, "85c0", fun s => s.cmp 2 (wide (low (s.r 0))) 0),  -- test eax,eax
  (0x9, "7556", fun s => s.jump 2 97 fun a b => a != b),  -- jne 0x61
  (0xb, "4989c9", fun s => s.keep 3 9 (s.r 1)),  -- mov r9,rcx
  (0xe, "4989d3", fun s => s.keep 3 11 (s.r 2)),  -- mov r11,rdx
  (0x11, "41b801000000", fun s => s.keep 6 8 0x1),  -- mov r8d,0x1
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
  (0x4a, "41b802000000", fun s => s.keep 6 8 0x2),  -- mov r8d,0x2
  (0x50, "44890425fcff7f00", fun s => s.store4 8 (0x7ffffc) (low (s.r 8))),  -- mov DWORD PTR ds:0x7ffffc,r8d
  (0x58, "4489c0", fun s => s.keep 3 0 (wide (low (s.r 8)))),  -- mov eax,r8d
  (0x5b, "4c89c9", fun s => s.keep 3 1 (s.r 9)),  -- mov rcx,r9
  (0x5e, "4c89da", fun s => s.keep 3 2 (s.r 11)),  -- mov rdx,r11
  (0x61, "83f802", fun s => s.cmp 3 (wide (low (s.r 0))) 0x2),  -- cmp eax,0x2
  (0x64, "757f", fun s => s.jump 2 229 fun a b => a != b),  -- jne 0xe5
  (0x66, "c5c057ff", fun s => s.vec 4 7 0),  -- vxorps xmm7,xmm7,xmm7
  (0x6a, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x6d, "746a", fun s => s.jump 2 217 fun a b => a == b),  -- je 0xd9
  (0x6f, "c4e27d2007", fun s => s.vec 5 0 (mk 16 16 fun i => (s.mem (s.r 7 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm0,XMMWORD PTR [rdi]
  (0x74, "c4c27d200c24", fun s => s.vec 6 1 (mk 16 16 fun i => (s.mem (s.r 12 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm1,XMMWORD PTR [r12]
  (0x7a, "c5fdf5c1", fun s => s.vec 4 0 (madd 8 (s.v 0) (s.v 1))),  -- vpmaddwd ymm0,ymm0,ymm1
  (0x7e, "c4e27d204f10", fun s => s.vec 6 1 (mk 16 16 fun i => (s.mem (s.r 7 + 0x10 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm1,XMMWORD PTR [rdi+0x10]
  (0x84, "c4c27d20542410", fun s => s.vec 7 2 (mk 16 16 fun i => (s.mem (s.r 12 + 0x10 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm2,XMMWORD PTR [r12+0x10]
  (0x8b, "c5f5f5ca", fun s => s.vec 4 1 (madd 8 (s.v 1) (s.v 2))),  -- vpmaddwd ymm1,ymm1,ymm2
  (0x8f, "c5fdfec1", fun s => s.vec 4 0 (addd 8 (s.v 0) (s.v 1))),  -- vpaddd ymm0,ymm0,ymm1
  (0x93, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0x99, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x9d, "c5f970c84e", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [2, 3, 0, 1] i))),  -- vpshufd xmm1,xmm0,0x4e
  (0xa2, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0xa6, "c5f970c8b1", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 3, 2] i))),  -- vpshufd xmm1,xmm0,0xb1
  (0xab, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0xaf, "c5fa102a", fun s => s.vec 4 5 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- vmovss xmm5,DWORD PTR [rdx]
  (0xb3, "c4c152592a", fun s => s.vec 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 5) i)),  -- vmulss xmm5,xmm5,DWORD PTR [r10]
  (0xb8, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0xbc, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0xc0, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0xc4, "4883c720", fun s => s.set 4 7 (s.r 7 + 0x20)),  -- add rdi,0x20
  (0xc8, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0xcc, "4883c204", fun s => s.set 4 2 (s.r 2 + 0x4)),  -- add rdx,0x4
  (0xd0, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0xd4, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0xd7, "7596", fun s => s.jump 2 111 fun a b => a != b),  -- jne 0x6f
  (0xd9, "c5f97ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0))),  -- vmovd eax,xmm7
  (0xdd, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0xe0, "e9e4000000", fun s => { s with pc := 457 }),  -- jmp 0x1c9
  (0xe5, "0f57ff", fun s => s.sse 3 7 0),  -- xorps xmm7,xmm7
  (0xe8, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0xeb, "0f84d4000000", fun s => s.jump 6 453 fun a b => a == b),  -- je 0x1c5
  (0xf1, "660fefdb", fun s => s.sse 4 3 0),  -- pxor xmm3,xmm3
  (0xf5, "f30f6f07", fun s => s.sse 4 0 (mk 8 16 fun i => s.mem (s.r 7 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [rdi]
  (0xf9, "f3410f6f0c24", fun s => s.sse 6 1 (mk 8 16 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12]
  (0xff, "660f6fd0", fun s => s.sse 4 2 (s.v 0)),  -- movdqa xmm2,xmm0
  (0x103, "660f60d2", fun s => s.sse 4 2 (mk 8 16 fun i => lane 8 (s.v 2) (i / 2))),  -- punpcklbw xmm2,xmm2
  (0x107, "660f71e208", fun s => s.sse 5 2 (mk 16 8 fun i => (lane 16 (s.v 2) i).sshiftRight 8)),  -- psraw xmm2,0x8
  (0x10c, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0x110, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0x114, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0x119, "660ff5d4", fun s => s.sse 4 2 (madd 4 (s.v 2) (s.v 4))),  -- pmaddwd xmm2,xmm4
  (0x11d, "660ffeda", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 2))),  -- paddd xmm3,xmm2
  (0x121, "660f68c0", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) (8 + i / 2))),  -- punpckhbw xmm0,xmm0
  (0x125, "660f71e008", fun s => s.sse 5 0 (mk 16 8 fun i => (lane 16 (s.v 0) i).sshiftRight 8)),  -- psraw xmm0,0x8
  (0x12a, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x12e, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x133, "660ff5c1", fun s => s.sse 4 0 (madd 4 (s.v 0) (s.v 1))),  -- pmaddwd xmm0,xmm1
  (0x137, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x13b, "f30f6f4710", fun s => s.sse 5 0 (mk 8 16 fun i => s.mem (s.r 7 + 0x10 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [rdi+0x10]
  (0x140, "f3410f6f4c2410", fun s => s.sse 7 1 (mk 8 16 fun i => s.mem (s.r 12 + 0x10 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12+0x10]
  (0x147, "660f6fd0", fun s => s.sse 4 2 (s.v 0)),  -- movdqa xmm2,xmm0
  (0x14b, "660f60d2", fun s => s.sse 4 2 (mk 8 16 fun i => lane 8 (s.v 2) (i / 2))),  -- punpcklbw xmm2,xmm2
  (0x14f, "660f71e208", fun s => s.sse 5 2 (mk 16 8 fun i => (lane 16 (s.v 2) i).sshiftRight 8)),  -- psraw xmm2,0x8
  (0x154, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0x158, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0x15c, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0x161, "660ff5d4", fun s => s.sse 4 2 (madd 4 (s.v 2) (s.v 4))),  -- pmaddwd xmm2,xmm4
  (0x165, "660ffeda", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 2))),  -- paddd xmm3,xmm2
  (0x169, "660f68c0", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) (8 + i / 2))),  -- punpckhbw xmm0,xmm0
  (0x16d, "660f71e008", fun s => s.sse 5 0 (mk 16 8 fun i => (lane 16 (s.v 0) i).sshiftRight 8)),  -- psraw xmm0,0x8
  (0x172, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x176, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x17b, "660ff5c1", fun s => s.sse 4 0 (madd 4 (s.v 0) (s.v 1))),  -- pmaddwd xmm0,xmm1
  (0x17f, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x183, "660f70c34e", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [2, 3, 0, 1] i))),  -- pshufd xmm0,xmm3,0x4e
  (0x188, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x18c, "660f70c3b1", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [1, 0, 3, 2] i))),  -- pshufd xmm0,xmm3,0xb1
  (0x191, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x195, "0f5bdb", fun s => s.sse 3 3 (mk 32 4 fun i => E.itof (lane 32 (s.v 3) i))),  -- cvtdq2ps xmm3,xmm3
  (0x198, "f30f102a", fun s => s.sse 4 5 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- movss xmm5,DWORD PTR [rdx]
  (0x19c, "f3410f1032", fun s => s.sse 5 6 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- movss xmm6,DWORD PTR [r10]
  (0x1a1, "f30f59ee", fun s => s.sse 4 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm6
  (0x1a5, "f30f59dd", fun s => s.sse 4 3 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 3) i)),  -- mulss xmm3,xmm5
  (0x1a9, "f30f58fb", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm3
  (0x1ad, "4883c720", fun s => s.set 4 7 (s.r 7 + 0x20)),  -- add rdi,0x20
  (0x1b1, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x1b5, "4883c204", fun s => s.set 4 2 (s.r 2 + 0x4)),  -- add rdx,0x4
  (0x1b9, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x1bd, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x1c0, "e923ffffff", fun s => { s with pc := 232 }),  -- jmp 0xe8
  (0x1c5, "660f7ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- movd eax,xmm7

theorem q8x_bytes (E : Env) : (q8x E).fits 0 457 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-q8")).map (·.code)) = some (q8x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-q8")).map (·.code)) = some (q8x Env.any).bytes)

theorem q8x_p0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0xb ∨ t.pc = 0x61) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q8x_p1 (E : Env) (s : State) (hp : s.pc = 0xb) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x2c ∨ t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 9 = s.r 1) ∧ (t.r 11 = s.r 2) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · exact rfl
  · exact rfl
  · simp [State.set, State.keep, State.cpuid, State.cmp, State.jump, put]
  · simp [State.set, State.keep, State.cpuid, State.cmp, State.jump, put]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q8x_p2 (E : Env) (s : State) (hp : s.pc = 0x2c) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x39 ∨ t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q8x_p3 (E : Env) (s : State) (hp : s.pc = 0x39) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x4a ∨ t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q8x_p4 (E : Env) (s : State) (hp : s.pc = 0x4a) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q8x_p5 (E : Env) (s : State) (hp : s.pc = 0x50) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x61) ∧ (t.v = s.v) ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ (t.r 1 = s.r 9) ∧ (t.r 2 = s.r 11) ∧ (∀ q, q ∉ [0, 1, 2] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · intro x hx; exact ite_eq_right (by omega)
  · simp [State.keep, State.store4, put]
  · simp [State.keep, State.store4, put]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q8x_p6 (E : Env) (s : State) (hp : s.pc = 0x61) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x66 ∨ t.pc = 0xe5) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r = s.r) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp]; split <;> simp
  · exact rfl
  · exact rfl
  · exact rfl

/-- Whatever the processor answers, one of the two ways is reached, with all that they need as it was. -/
theorem q8x_begins (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x66 ∨ t.pc = 0xe5) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := by
  have last : ∀ t, Go (q8x E) s t → t.pc = 0x61 → t.v = s.v → (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) → (∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q) →
      ∃ t, Go (q8x E) s t ∧ (t.pc = 0x66 ∨ t.pc = 0xe5) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun t g h v m r => by
    obtain ⟨u, g', a, b, c, d⟩ := q8x_p6 E t h
    exact ⟨u, g.trans g', a, b.trans v, by rw [c]; exact m, by rw [d]; exact r⟩
  have mid : ∀ t, Go (q8x E) s t → t.pc = 0x50 → t.v = s.v → t.mem = s.mem → t.r 9 = s.r 1 → t.r 11 = s.r 2 → (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) →
      ∃ t, Go (q8x E) s t ∧ (t.pc = 0x66 ∨ t.pc = 0xe5) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun t g h v m r9 r11 r => by
    obtain ⟨u, g', a, b, c, d, e, f⟩ := q8x_p5 E t h
    refine last u (g.trans g') a (b.trans v) (by rw [← m]; exact c) fun q hq => ?_
    by_cases h1 : q = 1
    · subst h1; rw [d, r9]
    · by_cases h2 : q = 2
      · subst h2; rw [e, r11]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [f q (by simp [hq, h1, h2]), r q (by simp [hq, h1, h2])]
  obtain ⟨t0, g0, c0, v0, m0, r0⟩ := q8x_p0 E s hp
  rcases c0 with c0 | c0
  · obtain ⟨t1, g1, c1, v1, m1, a1, b1, r1⟩ := q8x_p1 E t0 c0
    have g1 := g0.trans g1; have v1 := v1.trans v0; have m1 := m1.trans m0
    have a1 := a1.trans (r0 1 (by decide)); have b1 := b1.trans (r0 2 (by decide))
    have r1 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t1.r q = s.r q := fun q hq => (r1 q hq).trans (r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq]))
    have go : ∀ {t u : State}, t.r 9 = s.r 1 → t.r 11 = s.r 2 → (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) → (∀ q, q ∉ [0, 1, 2, 3, 8] → u.r q = t.r q) → u.r 9 = s.r 1 ∧ u.r 11 = s.r 2 ∧ ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → u.r q = s.r q := fun a b r h =>
      ⟨(h 9 (by decide)).trans a, (h 11 (by decide)).trans b, fun q hq => (h q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])).trans (r q hq)⟩
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, v2, m2, r2⟩ := q8x_p2 E t1 c1
      have g2 := g1.trans g2; have v2 := v2.trans v1; have m2 := m2.trans m1; obtain ⟨a2, b2, r2⟩ := go a1 b1 r1 r2
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, v3, m3, r3⟩ := q8x_p3 E t2 c2
        have g3 := g2.trans g3; have v3 := v3.trans v2; have m3 := m3.trans m2; obtain ⟨a3, b3, r3⟩ := go a2 b2 r2 r3
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, v4, m4, r4⟩ := q8x_p4 E t3 c3
          obtain ⟨a4, b4, r4⟩ := go a3 b3 r3 r4
          exact mid t4 (g3.trans g4) c4 (v4.trans v3) (m4.trans m3) a4 b4 r4
        · exact mid t3 g3 c3 v3 m3 a3 b3 r3
      · exact mid t2 g2 c2 v2 m2 a2 b2 r2
    · exact mid t1 g1 c1 v1 m1 a1 b1 r1
  · exact last t0 g0 c0 v0 (fun x _ => by rw [m0]) fun q hq => r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])

theorem q8x_a0 (E : Env) (s : State) (hp : s.pc = 0x66) : ∃ t, Go (q8x E) s t ∧ (t.pc = if s.r 6 = 0 then 0xd9 else 0x6f) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) ∧ (True) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]
  · trivial

theorem q8x_a1 (E : Env) (s : State) (hp : s.pc = 0x6f) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x93) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (∀ k < 8, lane 32 (t.v 0) k = quad (fun t => (w8 s.mem (s.r 7) (t) * w8 s.mem (s.r 12) (t))) k + quad (fun t => (w8 s.mem (s.r 7) (t) * w8 s.mem (s.r 12) (t))) (8 + k)) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, sext_sext, quad, w8, BitVec.ofNat_add, BitVec.add_assoc, Nat.mul_add, Nat.reduceMul, Nat.reduceAdd]
    try rfl

theorem q8x_a2 (E : Env) (s : State) (hp : s.pc = 0x93) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0xaf) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (s.v 0) 0 + lane 32 (s.v 0) (0 + 4)) + (lane 32 (s.v 0) 1 + lane 32 (s.v 0) (1 + 4)) + (lane 32 (s.v 0) 2 + lane 32 (s.v 0) (2 + 4)) + (lane 32 (s.v 0) 3 + lane 32 (s.v 0) (3 + 4))) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    ac_rfl

theorem q8x_a3 (E : Env) (s : State) (hp : s.pc = 0xaf) : ∃ t, Go (q8x E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0xd9 else 0x6f) ∧ (t.r 6 = s.r 6 - 1) ∧ (∀ p ∈ ([(7, 32), (12, 32), (2, 4), (10, 4)] : Moves), t.r p.1 = s.r p.1 + p.2) ∧ (∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.itof (lane 32 (s.v 0) 0)) (E.mul32 (ld s.mem (s.r 2) 4) (ld s.mem (s.r 10) 4)))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 11 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 - 1 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q8x_avx_body (E : Env) : Body (q8x E) E 0x6f 0xd9 6 7 [(7, 32), (12, 32), (2, 4), (10, 4)] [0, 2, 6, 7, 10, 12] (fun s => True) (fun m r => E.mul32 (E.itof (bsum w8 m (r 7) (r 12))) (E.mul32 (ld m (r 2) 4) (ld m (r 10) 4))) := by
  intro s hp hK
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q8x_a1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q8x_a2 E t1 p1
  obtain ⟨t3, g3, p3, c3, d3, r3, m3, v3, a3⟩ := q8x_a3 E t2 p2
  have er := r2.trans r1; have em := m2.trans m1
  rw [er] at p3 c3
  refine ⟨t3, (g1.trans g2).trans g3, p3, c3, fun p hp => by rw [d3 p hp, er], ⟨m3.trans em, fun q hq => by rw [r3 q hq, er]⟩, trivial, ?_⟩
  rw [a3, a2, v2 7 (by decide), v1 7 (by decide), er, em, a1 0 (by omega), a1 1 (by omega), a1 2 (by omega), a1 3 (by omega), a1 (0 + 4) (by omega), a1 (1 + 4) (by omega), a1 (2 + 4) (by omega), a1 (3 + 4) (by omega)]
  congr 3
  exact sum8 (fun t => w8 s.mem (s.r 7) t * w8 s.mem (s.r 12) t)

theorem q8x_s0 (E : Env) (s : State) (hp : s.pc = 0xe5) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0xe8) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) ∧ (True) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]
  · trivial

theorem q8x_st (E : Env) (s : State) (hp : s.pc = 0xe8) : ∃ t, Go (q8x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x1c5 else 0xf1) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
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

theorem q8x_s1 (E : Env) (s : State) (hp : s.pc = 0xf1) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0xff) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = 0) ∧ (∀ i < 16, lane 8 (t.v 0) i = s.mem (s.r 7 + BitVec.ofNat 64 i)) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q8x_s2 (E : Env) (s : State) (hp : s.pc = 0xff) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x121) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32)) := by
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
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem q8x_s3 (E : Env) (s : State) (hp : s.pc = 0x121) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x13b) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32)) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem q8x_s4 (E : Env) (s : State) (hp : s.pc = 0x13b) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x147) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 7, 8, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 0) i = s.mem (s.r 7 + BitVec.ofNat 64 (16 + i))) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 (16 + i))) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
    try rfl
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
    try rfl

theorem q8x_s5 (E : Env) (s : State) (hp : s.pc = 0x147) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x169) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32)) := by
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
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem q8x_s6 (E : Env) (s : State) (hp : s.pc = 0x169) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x183) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32)) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem q8x_s7 (E : Env) (s : State) (hp : s.pc = 0x183) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0x198) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.itof (lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, pick]
    congr 1; ac_rfl

theorem q8x_s8 (E : Env) (s : State) (hp : s.pc = 0x198) : ∃ t, Go (q8x E) s t ∧ (t.pc = 0xe8) ∧ (t.r 6 = s.r 6 - 1) ∧ (∀ p ∈ ([(7, 32), (12, 32), (2, 4), (10, 4)] : Moves), t.r p.1 = s.r p.1 + p.2) ∧ (∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (lane 32 (s.v 3) 0) (E.mul32 (ld s.mem (s.r 2) 4) (ld s.mem (s.r 10) 4)))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 11 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q8x_sse_body (E : Env) : Body (q8x E) E 0xf1 0x1c5 6 7 [(7, 32), (12, 32), (2, 4), (10, 4)] [0, 2, 6, 7, 10, 12] (fun s => True) (fun m r => E.mul32 (E.itof (bsum w8 m (r 7) (r 12))) (E.mul32 (ld m (r 2) 4) (ld m (r 10) 4))) := by
  intro s hp hK
  obtain ⟨t1, g1, p1, r1, m1, v1, z1, a1, b1⟩ := q8x_s1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, z2⟩ := q8x_s2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, z3⟩ := q8x_s3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4, b4⟩ := q8x_s4 E t3 p3
  obtain ⟨t5, g5, p5, r5, m5, v5, z5⟩ := q8x_s5 E t4 p4
  obtain ⟨t6, g6, p6, r6, m6, v6, z6⟩ := q8x_s6 E t5 p5
  obtain ⟨t7, g7, p7, r7, m7, v7, z7⟩ := q8x_s7 E t6 p6
  obtain ⟨t8, g8, p8, c8, d8, r8, m8, v8, z8⟩ := q8x_s8 E t7 p7
  obtain ⟨t9, g9, p9, r9, v9, m9⟩ := q8x_st E t8 p8
  have e3 := (r3.trans r2).trans r1; have f3 := (m3.trans m2).trans m1
  have er := (((r7.trans r6).trans r5).trans r4).trans e3
  have em := (((m7.trans m6).trans m5).trans m4).trans f3
  have ev : ∀ q ∈ [7, 8, 9], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7 q (by simp [hq]), v6 q (by simp [hq]), v5 q (by simp; omega), v4 q (by simp; omega), v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp [hq])]
  rw [er] at c8
  rw [c8] at p9
  refine ⟨t9, (((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).trans g9, p9, by rw [r9, c8], fun p hp => by rw [r9, d8 p hp, er], ⟨(m9.trans m8).trans em, fun q hq => by rw [r9, r8 q hq, er]⟩, ?_, ?_⟩
  · trivial
  rw [v9, z8, z7, ev 7 (by decide), er, em]
  congr 3
  refine sum32 _ (fun k => lane 32 (t6.v 3) k) fun k hk => ?_
  show lane 32 (t6.v 3) k = _
  rw [z6 k hk, z5 k hk, v4 3 (by decide), z3 k hk, z2 k hk, z1 k hk, v2 0 (by decide), v2 1 (by decide), v5 0 (by decide), v5 1 (by decide)]
  rw [a1 _ (by omega), a1 _ (by omega), a1 _ (by omega), a1 _ (by omega), b1 _ (by omega), b1 _ (by omega), b1 _ (by omega), b1 _ (by omega)]
  rw [a4 _ (by omega), a4 _ (by omega), a4 _ (by omega), a4 _ (by omega), b4 _ (by omega), b4 _ (by omega), b4 _ (by omega), b4 _ (by omega)]
  rw [e3, f3, show (0 : BitVec 32) + _ = _ from BitVec.zero_add _]
  simp only [quad, w8, Nat.mul_add, Nat.reduceMul, ← Nat.add_assoc, Nat.reduceAdd]
  try rfl

theorem q8x_fin (E : Env) (s : State) (hp : s.pc = 0x1c5) : ∃ t, Go (q8x E) s t ∧ (t.pc = 457) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

theorem q8x_fina (E : Env) (s : State) (hp : s.pc = 0xd9) : ∃ t, Go (q8x E) s t ∧ (t.pc = 457) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

/-- The loop of `dot` over blocks of 8 bits on x86-64, wherever it is run from: rdi and r12 hold where the first blocks of a and b begin, rdx and r10 where their
scales, rsi how many blocks there are. It comes to its end; rax is `dotq` of them, whatever the operations on numbers with a point give and whatever `cpuid` answers;
of the memory only the 4 bytes at 0x7ffffc may have changed (none of the numbers lies there), of the registers those of the list and the vectors. -/
theorem dot_q8_x86 (E : Env) (s : State) (hp : s.pc = 0)
    (ha : ∀ k < (s.r 6).toNat, ∀ i < 32, 4 ≤ (s.r 7 + BitVec.ofNat 64 k * 32 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ k < (s.r 6).toNat, ∀ i < 32, 4 ≤ (s.r 12 + BitVec.ofNat 64 k * 32 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsa : ∀ k < (s.r 6).toNat, ∀ i < 4, 4 ≤ (s.r 2 + BitVec.ofNat 64 k * 4 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hsb : ∀ k < (s.r 6).toNat, ∀ i < 4, 4 ≤ (s.r 10 + BitVec.ofNat 64 k * 4 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t, Go (q8x E) s t ∧ t.pc = 457 ∧ t.r 0 = wide (dotq E (fun x y => E.mul32 y x) w8 32 s.mem (s.r 7) (s.r 12) (s.r 2) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨t, g, c, vt, mt, rt⟩ := q8x_begins E s hp
  have e6 := rt 6 (by decide); have e7 := rt 7 (by decide); have e12 := rt 12 (by decide); have e2 := rt 2 (by decide); have e10 := rt 10 (by decide)
  have same : dotq E (fun x y => E.mul32 y x) w8 32 t.mem (t.r 7) (t.r 12) (t.r 2) (t.r 10) (t.r 6).toNat = dotq E (fun x y => E.mul32 y x) w8 32 s.mem (s.r 7) (s.r 12) (s.r 2) (s.r 10) (s.r 6).toNat := by
    rw [e6, e7, e12, e2, e10]
    exact dotq_congr _ _ _ _ _ _ _ _ _ _ _ (fun k hk => bsum_congr (fun i hi => by simp only [w8, mt _ (ha k hk i hi)]) fun i hi => mt _ (hb k hk i hi))
      (fun k hk => ld_congr fun i hi => mt _ (hsa k hk i hi)) fun k hk => ld_congr fun i hi => mt _ (hsb k hk i hi)
  have hv : ∀ (m : W → BitVec 8) (r r' : Nat → W), (∀ p ∈ ([(7, 32), (12, 32), (2, 4), (10, 4)] : Moves), r p.1 = r' p.1) → E.mul32 (E.itof (bsum w8 m (r 7) (r 12))) (E.mul32 (ld m (r 2) 4) (ld m (r 10) 4)) = E.mul32 (E.itof (bsum w8 m (r' 7) (r' 12))) (E.mul32 (ld m (r' 2) 4) (ld m (r' 10) 4)) := fun m r r' h => by
    have a := h (7, 32) (by simp); have b := h (12, 32) (by simp); have c := h (2, 4) (by simp); have d := h (10, 4) (by simp)
    simp only at a b c d
    rw [a, b, c, d]
  have hmv : ∀ p ∈ ([(7, 32), (12, 32), (2, 4), (10, 4)] : Moves), ([(7, 32), (12, 32), (2, 4), (10, 4)] : Moves).lookup p.1 = some p.2 := by decide
  rcases c with c | c
  · obtain ⟨u, g1, p1, r1, m1, z1, k1⟩ := q8x_a0 E t c
    have r1' : ∀ q, q ∉ [0] → u.r q = t.r q := fun q _ => by rw [r1]
    have f6 := r1' 6 (by decide)
    obtain ⟨w, g2, p2, k2, z2⟩ := outer (q8x_avx_body E) hv hmv u (by rw [p1, f6]) k1
    obtain ⟨z, g3, p3, x3, r3, m3⟩ := q8x_fina E w p2
    refine ⟨z, ((g.trans g1).trans g2).trans g3, p3, ?_, fun x hx => by rw [m3, k2.mem, m1, mt x hx], fun q hq => ?_⟩
    · rw [x3, z2, z1]; dsimp only; rw [← same, m1, r1' 7 (by decide), r1' 12 (by decide), r1' 2 (by decide), r1' 10 (by decide), f6]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), r1' q (by simp [hq]), rt q (by simp [hq])]
  · obtain ⟨u0, g0, p0, r0, m0, z0, k0⟩ := q8x_s0 E t c
    obtain ⟨u, g1, p1, r1, v1, m1⟩ := q8x_st E u0 p0
    have r1' : ∀ q, q ∉ [0] → u.r q = t.r q := fun q _ => by rw [r1, r0]
    have f6 := r1' 6 (by decide)
    obtain ⟨w, g2, p2, k2, z2⟩ := outer (q8x_sse_body E) hv hmv u (by rw [p1, r1]) (by trivial)
    obtain ⟨z, g3, p3, x3, r3, m3⟩ := q8x_fin E w p2
    refine ⟨z, (((g.trans g0).trans g1).trans g2).trans g3, p3, ?_, fun x hx => by rw [m3, k2.mem, m1, m0, mt x hx], fun q hq => ?_⟩
    · rw [x3, z2, v1, z0]; dsimp only; rw [← same, m1, m0, r1' 7 (by decide), r1' 12 (by decide), r1' 2 (by decide), r1' 10 (by decide), f6]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), r1' q (by simp [hq]), rt q (by simp [hq])]

end Ki.Vec
