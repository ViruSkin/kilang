import Ki.Code.DotQ1
/-! The loop of `dot` over blocks of Q2_0, x86-64: the instructions, then what they come to (`dot_q20_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

def q20x (E : Env) : Code := [
  (0x0, "8b0425fcff7f00", fun s => s.keep 7 0 (wide (ld s.mem (0x7ffffc) 4))),  -- mov eax,DWORD PTR ds:0x7ffffc
  (0x7, "85c0", fun s => s.cmp 2 (wide (low (s.r 0))) 0),  -- test eax,eax
  (0x9, "754a", fun s => s.jump 2 85 fun a b => a != b),  -- jne 0x55
  (0xb, "41b801000000", fun s => s.keep 6 8 0x1),  -- mov r8d,0x1
  (0x11, "b801000000", fun s => s.keep 5 0 0x1),  -- mov eax,0x1
  (0x16, "0fa2", fun s => s.cpuid E 2),  -- cpuid
  (0x18, "81e100000018", fun s => s.set 6 1 (wide (low (s.r 1) &&& 0x18000000))),  -- and ecx,0x18000000
  (0x1e, "81f900000018", fun s => s.cmp 6 (wide (low (s.r 1))) 0x18000000),  -- cmp ecx,0x18000000
  (0x24, "7524", fun s => s.jump 2 74 fun a b => a != b),  -- jne 0x4a
  (0x26, "31c9", fun s => s.set 2 1 0),  -- xor ecx,ecx
  (0x28, "0f01d0", fun s => s.xgetbv E 3),  -- xgetbv
  (0x2b, "83e006", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x6))),  -- and eax,0x6
  (0x2e, "83f806", fun s => s.cmp 3 (wide (low (s.r 0))) 0x6),  -- cmp eax,0x6
  (0x31, "7517", fun s => s.jump 2 74 fun a b => a != b),  -- jne 0x4a
  (0x33, "b807000000", fun s => s.keep 5 0 0x7),  -- mov eax,0x7
  (0x38, "31c9", fun s => s.set 2 1 0),  -- xor ecx,ecx
  (0x3a, "0fa2", fun s => s.cpuid E 2),  -- cpuid
  (0x3c, "f7c320000000", fun s => s.cmp 6 (wide (low (s.r 3) &&& 0x20)) 0),  -- test ebx,0x20
  (0x42, "7406", fun s => s.jump 2 74 fun a b => a == b),  -- je 0x4a
  (0x44, "41b802000000", fun s => s.keep 6 8 0x2),  -- mov r8d,0x2
  (0x4a, "44890425fcff7f00", fun s => s.store4 8 (0x7ffffc) (low (s.r 8))),  -- mov DWORD PTR ds:0x7ffffc,r8d
  (0x52, "4489c0", fun s => s.keep 3 0 (wide (low (s.r 8)))),  -- mov eax,r8d
  (0x55, "83f802", fun s => s.cmp 3 (wide (low (s.r 0))) 0x2),  -- cmp eax,0x2
  (0x58, "0f85bf000000", fun s => s.jump 6 285 fun a b => a != b),  -- jne 0x11d
  (0x5e, "c5c057ff", fun s => s.vec 4 7 0),  -- vxorps xmm7,xmm7,xmm7
  (0x62, "b801010101", fun s => s.keep 5 0 0x1010101),  -- mov eax,0x1010101
  (0x67, "c5796ec8", fun s => s.vec 4 9 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm9,eax
  (0x6b, "c4427d58c9", fun s => s.vec 5 9 (mk 32 8 fun _ => lane 32 (s.v 9) 0)),  -- vpbroadcastd ymm9,xmm9
  (0x70, "b803030303", fun s => s.keep 5 0 0x3030303),  -- mov eax,0x3030303
  (0x75, "c5796ed0", fun s => s.vec 4 10 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm10,eax
  (0x79, "c4427d58d2", fun s => s.vec 5 10 (mk 32 8 fun _ => lane 32 (s.v 10) 0)),  -- vpbroadcastd ymm10,xmm10
  (0x7e, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x81, "0f848a000000", fun s => s.jump 6 273 fun a b => a == b),  -- je 0x111
  (0x87, "0fb707", fun s => s.keep 3 0 ((ld s.mem (s.r 7) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi]
  (0x8a, "c5f96ee8", fun s => s.vec 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm5,eax
  (0x8e, "c4e27913ed", fun s => s.vec 5 5 (mk 32 4 fun i => E.htof (lane 16 (s.v 5) i))),  -- vcvtph2ps xmm5,xmm5
  (0x93, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0x95, "c4e27d3144d702", fun s => s.vec 7 0 (mk 32 8 fun i => (s.mem (s.r 7 + s.r 2 * 8 + 0x2 + BitVec.ofNat 64 i)).setWidth 32)),  -- vpmovzxbd ymm0,QWORD PTR [rdi+rdx*8+0x2]
  (0x9c, "c5ed72f006", fun s => s.vec 5 2 (mk 32 8 fun i => lane 32 (s.v 0) i <<< 6)),  -- vpslld ymm2,ymm0,0x6
  (0xa1, "c5fdebc2", fun s => s.vec 4 0 (mk 8 32 fun i => lane 8 (s.v 0) i ||| lane 8 (s.v 2) i)),  -- vpor ymm0,ymm0,ymm2
  (0xa5, "c5ed72f00c", fun s => s.vec 5 2 (mk 32 8 fun i => lane 32 (s.v 0) i <<< 12)),  -- vpslld ymm2,ymm0,0xc
  (0xaa, "c5fdebc2", fun s => s.vec 4 0 (mk 8 32 fun i => lane 8 (s.v 0) i ||| lane 8 (s.v 2) i)),  -- vpor ymm0,ymm0,ymm2
  (0xae, "c4c17ddbc2", fun s => s.vec 5 0 (mk 8 32 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 10) i)),  -- vpand ymm0,ymm0,ymm10
  (0xb3, "c4c17e6f0c24", fun s => s.vec 6 1 (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- vmovdqu ymm1,YMMWORD PTR [r12]
  (0xb9, "c4e27d04c1", fun s => s.vec 5 0 (maddub (s.v 0) (s.v 1))),  -- vpmaddubsw ymm0,ymm0,ymm1
  (0xbe, "c4e23504c9", fun s => s.vec 5 1 (maddub (s.v 9) (s.v 1))),  -- vpmaddubsw ymm1,ymm9,ymm1
  (0xc3, "c5fdf9c1", fun s => s.vec 4 0 (mk 16 16 fun i => lane 16 (s.v 0) i - lane 16 (s.v 1) i)),  -- vpsubw ymm0,ymm0,ymm1
  (0xc7, "c4c16d71d108", fun s => s.vec 6 2 (mk 16 16 fun i => lane 16 (s.v 9) i >>> 8)),  -- vpsrlw ymm2,ymm9,0x8
  (0xcd, "c5fdf5c2", fun s => s.vec 4 0 (madd 8 (s.v 0) (s.v 2))),  -- vpmaddwd ymm0,ymm0,ymm2
  (0xd1, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0xd7, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0xdb, "c4e27902c0", fun s => s.vec 5 0 (hadd 1 (s.v 0) (s.v 0))),  -- vphaddd xmm0,xmm0,xmm0
  (0xe0, "c4e27902c0", fun s => s.vec 5 0 (hadd 1 (s.v 0) (s.v 0))),  -- vphaddd xmm0,xmm0,xmm0
  (0xe5, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0xe9, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0xed, "c4c17a5902", fun s => s.vec 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,DWORD PTR [r10]
  (0xf2, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0xf6, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0xfa, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0xfe, "ffc2", fun s => s.set 2 2 (wide (low (s.r 2) + 1))),  -- inc edx
  (0x100, "83fa02", fun s => s.cmp 3 (wide (low (s.r 2))) 0x2),  -- cmp edx,0x2
  (0x103, "7590", fun s => s.jump 2 149 fun a b => a != b),  -- jne 0x95
  (0x105, "4883c712", fun s => s.set 4 7 (s.r 7 + 0x12)),  -- add rdi,0x12
  (0x109, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x10c, "e96dffffff", fun s => { s with pc := 126 }),  -- jmp 0x7e
  (0x111, "c5f97ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0))),  -- vmovd eax,xmm7
  (0x115, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0x118, "e9ba000000", fun s => { s with pc := 471 }),  -- jmp 0x1d7
  (0x11d, "0f57ff", fun s => s.sse 3 7 0),  -- xorps xmm7,xmm7
  (0x120, "b800008077", fun s => s.keep 5 0 0x77800000),  -- mov eax,0x77800000
  (0x125, "66440f6ec0", fun s => s.sse 5 8 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm8,eax
  (0x12a, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x12d, "0f84a0000000", fun s => s.jump 6 467 fun a b => a == b),  -- je 0x1d3
  (0x133, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0x135, "4531c0", fun s => s.set 3 8 0),  -- xor r8d,r8d
  (0x138, "4531db", fun s => s.set 3 11 0),  -- xor r11d,r11d
  (0x13b, "4489d9", fun s => s.keep 3 1 (wide (low (s.r 11)))),  -- mov ecx,r11d
  (0x13e, "c1e902", fun s => s.set 3 1 (wide (low (s.r 1) >>> 2))),  -- shr ecx,0x2
  (0x141, "488d0cd1", fun s => s.keep 4 1 (s.r 1 + s.r 2 * 8)),  -- lea rcx,[rcx+rdx*8]
  (0x145, "0fb6440f02", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 1 + 0x2)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rcx*1+0x2]
  (0x14a, "4489d9", fun s => s.keep 3 1 (wide (low (s.r 11)))),  -- mov ecx,r11d
  (0x14d, "83e103", fun s => s.set 3 1 (wide (low (s.r 1) &&& 0x3))),  -- and ecx,0x3
  (0x150, "01c9", fun s => s.set 2 1 (wide (low (s.r 1) + low (s.r 1)))),  -- add ecx,ecx
  (0x152, "d3e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> ((s.r 1).toNat % 32)))),  -- shr eax,cl
  (0x154, "83e003", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x3))),  -- and eax,0x3
  (0x157, "83e801", fun s => s.set 3 0 (wide (low (s.r 0) - 0x1))),  -- sub eax,0x1
  (0x15a, "430fbe0c1c", fun s => s.keep 5 1 (wide ((s.mem (s.r 12 + s.r 11)).signExtend 32))),  -- movsx ecx,BYTE PTR [r12+r11*1]
  (0x15f, "0fafc1", fun s => s.set 3 0 (wide (low (s.r 0) * low (s.r 1)))),  -- imul eax,ecx
  (0x162, "4101c0", fun s => s.set 3 8 (wide (low (s.r 8) + low (s.r 0)))),  -- add r8d,eax
  (0x165, "41ffc3", fun s => s.set 3 11 (wide (low (s.r 11) + 1))),  -- inc r11d
  (0x168, "4183fb20", fun s => s.cmp 4 (wide (low (s.r 11))) 0x20),  -- cmp r11d,0x20
  (0x16c, "75cd", fun s => s.jump 2 315 fun a b => a != b),  -- jne 0x13b
  (0x16e, "f3410f2ac0", fun s => s.sse 5 0 (mk 32 4 fun i => if i = 0 then E.itof (low (s.r 8)) else lane 32 (s.v 0) i)),  -- cvtsi2ss xmm0,r8d
  (0x173, "0fb707", fun s => s.keep 3 0 ((ld s.mem (s.r 7) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi]
  (0x176, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x179, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x17e, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x181, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x185, "f3410f59e8", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 8) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm8
  (0x18a, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x18f, "7209", fun s => s.jump 2 410 fun a b => a.ult b),  -- jb 0x19a
  (0x191, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x196, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x19a, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x1a0, "660f6ef3", fun s => s.sse 4 6 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm6,ebx
  (0x1a4, "0f56ee", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 6) i)),  -- orps xmm5,xmm6
  (0x1a7, "f30f59c5", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- mulss xmm0,xmm5
  (0x1ab, "f3410f5902", fun s => s.sse 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- mulss xmm0,DWORD PTR [r10]
  (0x1b0, "f30f58f8", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm0
  (0x1b4, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x1b8, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x1bc, "ffc2", fun s => s.set 2 2 (wide (low (s.r 2) + 1))),  -- inc edx
  (0x1be, "83fa02", fun s => s.cmp 3 (wide (low (s.r 2))) 0x2),  -- cmp edx,0x2
  (0x1c1, "0f856effffff", fun s => s.jump 6 309 fun a b => a != b),  -- jne 0x135
  (0x1c7, "4883c712", fun s => s.set 4 7 (s.r 7 + 0x12)),  -- add rdi,0x12
  (0x1cb, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x1ce, "e957ffffff", fun s => { s with pc := 298 }),  -- jmp 0x12a
  (0x1d3, "660f7ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- movd eax,xmm7

theorem q20x_bytes (E : Env) : (q20x E).fits 0 471 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-q20")).map (·.code)) = some (q20x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-q20")).map (·.code)) = some (q20x Env.any).bytes)

theorem q20x_p0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0xb ∨ t.pc = 0x55) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q20x_p1 (E : Env) (s : State) (hp : s.pc = 0xb) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x26 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q20x_p2 (E : Env) (s : State) (hp : s.pc = 0x26) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x33 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q20x_p3 (E : Env) (s : State) (hp : s.pc = 0x33) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x44 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q20x_p4 (E : Env) (s : State) (hp : s.pc = 0x44) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q20x_p5 (E : Env) (s : State) (hp : s.pc = 0x4a) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x55) ∧ (t.v = s.v) ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · intro x hx; exact ite_eq_right (by omega)
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

theorem q20x_p6 (E : Env) (s : State) (hp : s.pc = 0x55) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x11d) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [State.jump, State.cmp, State.set, State.keep, State.cpuid, State.xgetbv]; split <;> simp
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [State.set, State.keep, State.cpuid, State.xgetbv, State.cmp, State.jump, State.store4, put, hq]

/-- Whatever the processor answers, one of the two ways is reached, with all that they need as it was. -/
theorem q20x_begins (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x11d) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := by
  have last : ∀ t, Go (q20x E) s t → t.pc = 0x55 → (t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) → ∃ t, Go (q20x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x11d) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := fun t g h ⟨v, m, r⟩ => by
    obtain ⟨u, g', a, b, c, d⟩ := q20x_p6 E t h
    exact ⟨u, g.trans g', a, b.trans v, fun x hx => by rw [c, m x hx], fun q hq => (d q hq).trans (r q hq)⟩
  have mid : ∀ t, Go (q20x E) s t → t.pc = 0x4a → t.v = s.v → t.mem = s.mem → (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) → ∃ t, Go (q20x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x11d) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := fun t g h v m r => by
    obtain ⟨u, g', a, b, c, d⟩ := q20x_p5 E t h
    exact last u (g.trans g') a ⟨b.trans v, by rw [← m]; exact c, fun q hq => (d q hq).trans (r q hq)⟩
  obtain ⟨t0, g0, c0, v0, m0, r0⟩ := q20x_p0 E s hp
  rcases c0 with c0 | c0
  · obtain ⟨t1, g1, c1, v1, m1, r1⟩ := q20x_p1 E t0 c0
    have g1 := g0.trans g1; have v1 := v1.trans v0; have m1 := m1.trans m0; have r1 := fun q hq => (r1 q hq).trans (r0 q hq)
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, v2, m2, r2⟩ := q20x_p2 E t1 c1
      have g2 := g1.trans g2; have v2 := v2.trans v1; have m2 := m2.trans m1; have r2 := fun q hq => (r2 q hq).trans (r1 q hq)
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, v3, m3, r3⟩ := q20x_p3 E t2 c2
        have g3 := g2.trans g3; have v3 := v3.trans v2; have m3 := m3.trans m2; have r3 := fun q hq => (r3 q hq).trans (r2 q hq)
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, v4, m4, r4⟩ := q20x_p4 E t3 c3
          exact mid t4 (g3.trans g4) c4 (v4.trans v3) (m4.trans m3) fun q hq => (r4 q hq).trans (r3 q hq)
        · exact mid t3 g3 c3 v3 m3 r3
      · exact mid t2 g2 c2 v2 m2 r2
    · exact mid t1 g1 c1 v1 m1 r1
  · exact last t0 g0 c0 ⟨v0, fun x _ => by rw [m0], r0⟩

/-- Eight bytes, each spread over four: byte k of the four has the bits 2 k and 2 k + 1 of it lowest. -/
def spread2 (z : Nat → BitVec 8) : BitVec 256 :=
  let a := mk 32 8 fun i => (z i).setWidth 32
  let b := mk 8 32 fun i => lane 8 a i ||| lane 8 (mk 32 8 fun i => lane 32 a i <<< 6) i
  mk 8 32 fun i => lane 8 b i ||| lane 8 (mk 32 8 fun i => lane 32 b i <<< 12) i

theorem q20x_a1 (E : Env) (s : State) (hp : s.pc = 0x95) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0xb3) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 9, 10], t.v q = s.v q) ∧ (t.v 0 = mk 8 32 fun i => lane 8 (spread2 fun i => s.mem (s.r 7 + s.r 2 * 8 + 2 + BitVec.ofNat 64 i)) i &&& lane 8 (s.v 10) i) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem q20x_a3 (E : Env) (s : State) (hp : s.pc = 0xb3) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0xc7) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 9, 10], t.v q = s.v q) ∧ (t.v 0 = mk 16 16 fun i => lane 16 (maddub (s.v 0) (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))) i - lane 16 (maddub (s.v 9) (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))) i) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q20x_a4 (E : Env) (s : State) (hp : s.pc = 0xc7) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0xd1) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 9, 10], t.v q = s.v q) ∧ (t.v 0 = madd 8 (s.v 0) (mk 16 16 fun i => lane 16 (s.v 9) i >>> 8)) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q20x_a5 (E : Env) (s : State) (hp : s.pc = 0xd1) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0xe5) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 7, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (s.v 0) 0 + lane 32 (s.v 0) 1) + (lane 32 (s.v 0) 2 + lane 32 (s.v 0) 3) + (lane 32 (s.v 0) 4 + lane 32 (s.v 0) 5) + (lane 32 (s.v 0) 6 + lane 32 (s.v 0) 7)) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    try simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    try simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    try simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    try simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    ac_rfl

theorem q20x_a6 (E : Env) (s : State) (hp : s.pc = 0xe5) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0xf6) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.mul32 (E.itof (lane 32 (s.v 0) 0)) (lane 32 (s.v 5) 0)) (ld s.mem (s.r 10) 4))) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q20x_a8 (E : Env) (s : State) (hp : s.pc = 0xf6) : ∃ t, Go (q20x E) s t ∧ (t.pc = if wide (low (wide (low (s.r 2) + 1))) = 2#64 then 0x105 else 0x95) ∧ (t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧ t.r 2 = wide (low (s.r 2) + 1)) ∧ (∀ q, q ∉ [2, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (wide (low (r 2) + 1))) = 2#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_aA (E : Env) (s : State) (hp : s.pc = 0x105) : ∃ t, Go (q20x E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x111 else 0x87) ∧ (t.r 7 = s.r 7 + 18 ∧ t.r 6 = s.r 6 - 1) ∧ (∀ q, q ∉ [6, 7] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 - 1 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_a9 (E : Env) (s : State) (hp : s.pc = 0x87) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x95) ∧ (t.r 2 = 0) ∧ (∀ q, q ∉ [0, 2] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.htof (ld s.mem (s.r 7) 2)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_ld16]

theorem q20x_b0 (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x62) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]

theorem q20x_b2 (E : Env) (s : State) (hp : s.pc = 0x62) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x70) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 9) i = 1#8) ∧ (∀ i < 16, lane 16 (t.v 9) i = 257#16) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_16_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q20x_b3 (E : Env) (s : State) (hp : s.pc = 0x70) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x7e) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 9], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 10) i = 3#8) := by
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
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q20x_b4 (E : Env) (s : State) (hp : s.pc = 0x7e) : ∃ t, Go (q20x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x111 else 0x87) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q20x_b5 (E : Env) (s : State) (hp : s.pc = 0x111) : ∃ t, Go (q20x E) s t ∧ (t.pc = 471) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

theorem q20x_e0 (E : Env) (s : State) (hp : s.pc = 0x11d) : ∃ t, Go (q20x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x1d3 else 0x133) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) ∧ (lane 32 (t.v 8) 0 = 0x77800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl

theorem q20x_e1 (E : Env) (s : State) (hp : s.pc = 0x133) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x135) ∧ (t.r 2 = 0) ∧ (∀ q, q ∉ [2] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q20x_e2 (E : Env) (s : State) (hp : s.pc = 0x135) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x13b) ∧ (t.r 8 = 0 ∧ t.r 11 = 0) ∧ (∀ q, q ∉ [8, 11] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q20x_i1 (E : Env) (s : State) (hp : s.pc = 0x13b) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x14a) ∧ (t.r 0 = (s.mem (s.r 7 + (wide (low (s.r 11) >>> 2) + s.r 2 * 8) + 2)).setWidth 64) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_i2 (E : Env) (s : State) (hp : s.pc = 0x14a) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x15a) ∧ (t.r 0 = wide ((low (s.r 0) >>> ((wide ((low (s.r 11) &&& 3) + (low (s.r 11) &&& 3))).toNat % 32) &&& 3) - 1)) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_i3 (E : Env) (s : State) (hp : s.pc = 0x15a) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x162) ∧ (t.r 0 = wide (low (s.r 0) * (s.mem (s.r 12 + s.r 11)).signExtend 32)) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q20x_i4 (E : Env) (s : State) (hp : s.pc = 0x162) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x165) ∧ (t.r 8 = wide (low (s.r 8) + low (s.r 0))) ∧ (∀ q, q ∉ [8] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q20x_i5 (E : Env) (s : State) (hp : s.pc = 0x165) : ∃ t, Go (q20x E) s t ∧ (t.pc = if wide (low (wide (low (s.r 11) + 1))) = 32#64 then 0x16e else 0x13b) ∧ (t.r 11 = wide (low (s.r 11) + 1)) ∧ (∀ q, q ∉ [11] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (wide (low (r 11) + 1))) = 32#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_f1 (E : Env) (s : State) (hp : s.pc = 0x16e) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x173) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.itof (low (s.r 8))) := by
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
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q20x_g1 (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x173) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x18a) ∧ (low (t.r 0) = ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, w16]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp only at h11
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x, h11]

theorem q20x_g0 (E : Env) (s : State) (hp : s.pc = 0x18a) : ∃ t, Go (q20x E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x19a else 0x191) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (wide (low (r 0))).ult 0xf800000#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem q20x_g2 (E : Env) (s : State) (hp : s.pc = 0x191) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x19a) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem q20x_g3 (E : Env) (s : State) (hp : s.pc = 0x19a) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x1a7) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem q20x_g (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x173) : ∃ t, Go (q20x E) s t ∧ t.pc = 0x1a7 ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 7, 8], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := q20x_g1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := q20x_g0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [0, 7, 8] → q ∈ [0, 6, 7, 8] := by decide
  by_cases c : ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := q20x_g3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := q20x_g2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := q20x_g3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem q20x_f2 (E : Env) (s : State) (hp : s.pc = 0x1a7) : ∃ t, Go (q20x E) s t ∧ (t.pc = 0x1b4) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0)) (ld s.mem (s.r 10) 4))) := by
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

theorem q20x_f4 (E : Env) (s : State) (hp : s.pc = 0x1b4) : ∃ t, Go (q20x E) s t ∧ (t.pc = if wide (low (wide (low (s.r 2) + 1))) = 2#64 then 0x1c7 else 0x135) ∧ (t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧ t.r 2 = wide (low (s.r 2) + 1)) ∧ (∀ q, q ∉ [2, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (wide (low (r 2) + 1))) = 2#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_f5 (E : Env) (s : State) (hp : s.pc = 0x1c7) : ∃ t, Go (q20x E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x1d3 else 0x133) ∧ (t.r 7 = s.r 7 + 18 ∧ t.r 6 = s.r 6 - 1) ∧ (∀ q, q ∉ [6, 7] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : r 6 - 1 = 0 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q20x_f6 (E : Env) (s : State) (hp : s.pc = 0x1d3) : ∃ t, Go (q20x E) s t ∧ (t.pc = 471) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

end Ki.Vec
