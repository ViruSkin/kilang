import Ki.Code.DotQ2k
/-! The loop of `dot` over blocks of Q4_K and Q5_K, x86-64: the instructions, then what they come to (`dot_q45k_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

def q5x (E : Env) : Code := [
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
  (0x58, "0f8585010000", fun s => s.jump 6 483 fun a b => a != b),  -- jne 0x1e3
  (0x5e, "c5c057ff", fun s => s.vec 4 7 0),  -- vxorps xmm7,xmm7,xmm7
  (0x62, "b80f0f0f0f", fun s => s.keep 5 0 0xf0f0f0f),  -- mov eax,0xf0f0f0f
  (0x67, "c5796ec0", fun s => s.vec 4 8 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm8,eax
  (0x6b, "c4427d58c0", fun s => s.vec 5 8 (mk 32 8 fun _ => lane 32 (s.v 8) 0)),  -- vpbroadcastd ymm8,xmm8
  (0x70, "b801010101", fun s => s.keep 5 0 0x1010101),  -- mov eax,0x1010101
  (0x75, "c5796ec8", fun s => s.vec 4 9 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm9,eax
  (0x79, "c4427d58c9", fun s => s.vec 5 9 (mk 32 8 fun _ => lane 32 (s.v 9) 0)),  -- vpbroadcastd ymm9,xmm9
  (0x7e, "b801000100", fun s => s.keep 5 0 0x10001),  -- mov eax,0x10001
  (0x83, "c5796ed0", fun s => s.vec 4 10 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm10,eax
  (0x87, "c4427d58d2", fun s => s.vec 5 10 (mk 32 8 fun _ => lane 32 (s.v 10) 0)),  -- vpbroadcastd ymm10,xmm10
  (0x8c, "4489d8", fun s => s.keep 3 0 (wide (low (s.r 11)))),  -- mov eax,r11d
  (0x8f, "d1e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> 1))),  -- shr eax,1
  (0x91, "83e010", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x10))),  -- and eax,0x10
  (0x94, "b901010101", fun s => s.keep 5 1 0x1010101),  -- mov ecx,0x1010101
  (0x99, "0fafc1", fun s => s.set 3 0 (wide (low (s.r 0) * low (s.r 1)))),  -- imul eax,ecx
  (0x9c, "c5796ed8", fun s => s.vec 4 11 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm11,eax
  (0xa0, "c4427d58db", fun s => s.vec 5 11 (mk 32 8 fun _ => lane 32 (s.v 11) 0)),  -- vpbroadcastd ymm11,xmm11
  (0xa5, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0xa8, "0f8429010000", fun s => s.jump 6 471 fun a b => a == b),  -- je 0x1d7
  (0xae, "0fb707", fun s => s.keep 3 0 ((ld s.mem (s.r 7) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi]
  (0xb1, "c5f96ee8", fun s => s.vec 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm5,eax
  (0xb5, "c4e27913ed", fun s => s.vec 5 5 (mk 32 4 fun i => E.htof (lane 16 (s.v 5) i))),  -- vcvtph2ps xmm5,xmm5
  (0xba, "0fb74702", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x2) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x2]
  (0xbe, "c5f96ef0", fun s => s.vec 4 6 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm6,eax
  (0xc2, "c4e27913f6", fun s => s.vec 5 6 (mk 32 4 fun i => E.htof (lane 16 (s.v 6) i))),  -- vcvtph2ps xmm6,xmm6
  (0xc7, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0xc9, "89d0", fun s => s.keep 2 0 (wide (low (s.r 2)))),  -- mov eax,edx
  (0xcb, "d1e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> 1))),  -- shr eax,1
  (0xcd, "c1e005", fun s => s.set 3 0 (wide (low (s.r 0) <<< 5))),  -- shl eax,0x5
  (0xd0, "4c01d8", fun s => s.set 3 0 (s.r 0 + s.r 11)),  -- add rax,r11
  (0xd3, "c5fe6f440710", fun s => s.vec 6 0 (mk 8 32 fun i => s.mem (s.r 7 + s.r 0 + 0x10 + BitVec.ofNat 64 i))),  -- vmovdqu ymm0,YMMWORD PTR [rdi+rax*1+0x10]
  (0xd9, "89d0", fun s => s.keep 2 0 (wide (low (s.r 2)))),  -- mov eax,edx
  (0xdb, "83e001", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x1))),  -- and eax,0x1
  (0xde, "c1e002", fun s => s.set 3 0 (wide (low (s.r 0) <<< 2))),  -- shl eax,0x2
  (0xe1, "c5f96ec8", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm1,eax
  (0xe5, "c5fdd1c1", fun s => s.vec 4 0 (mk 16 16 fun i => lane 16 (s.v 0) i >>> (lane 64 (s.v 1) 0).toNat)),  -- vpsrlw ymm0,ymm0,xmm1
  (0xe9, "c4c17ddbc0", fun s => s.vec 5 0 (mk 8 32 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- vpand ymm0,ymm0,ymm8
  (0xee, "c5fe6f5710", fun s => s.vec 5 2 (mk 8 32 fun i => s.mem (s.r 7 + 0x10 + BitVec.ofNat 64 i))),  -- vmovdqu ymm2,YMMWORD PTR [rdi+0x10]
  (0xf3, "c5f96eca", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 2))),  -- vmovd xmm1,edx
  (0xf7, "c5edd1d1", fun s => s.vec 4 2 (mk 16 16 fun i => lane 16 (s.v 2) i >>> (lane 64 (s.v 1) 0).toNat)),  -- vpsrlw ymm2,ymm2,xmm1
  (0xfb, "c5ed71f204", fun s => s.vec 5 2 (mk 16 16 fun i => lane 16 (s.v 2) i <<< 4)),  -- vpsllw ymm2,ymm2,0x4
  (0x100, "c4c16ddbd3", fun s => s.vec 5 2 (mk 8 32 fun i => lane 8 (s.v 2) i &&& lane 8 (s.v 11) i)),  -- vpand ymm2,ymm2,ymm11
  (0x105, "c5fdebc2", fun s => s.vec 4 0 (mk 8 32 fun i => lane 8 (s.v 0) i ||| lane 8 (s.v 2) i)),  -- vpor ymm0,ymm0,ymm2
  (0x109, "c4c17e6f0c24", fun s => s.vec 6 1 (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- vmovdqu ymm1,YMMWORD PTR [r12]
  (0x10f, "c4e27d04c1", fun s => s.vec 5 0 (maddub (s.v 0) (s.v 1))),  -- vpmaddubsw ymm0,ymm0,ymm1
  (0x114, "c4e23504c9", fun s => s.vec 5 1 (maddub (s.v 9) (s.v 1))),  -- vpmaddubsw ymm1,ymm9,ymm1
  (0x119, "c4c17df5c2", fun s => s.vec 5 0 (madd 8 (s.v 0) (s.v 10))),  -- vpmaddwd ymm0,ymm0,ymm10
  (0x11e, "c4c175f5ca", fun s => s.vec 5 1 (madd 8 (s.v 1) (s.v 10))),  -- vpmaddwd ymm1,ymm1,ymm10
  (0x123, "c4e27d02c1", fun s => s.vec 5 0 (hadd 2 (s.v 0) (s.v 1))),  -- vphaddd ymm0,ymm0,ymm1
  (0x128, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0x12e, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x132, "c4e27902c0", fun s => s.vec 5 0 (hadd 1 (s.v 0) (s.v 0))),  -- vphaddd xmm0,xmm0,xmm0
  (0x137, "c4c1797ec0", fun s => s.keep 5 8 (wide (lane 32 (s.v 0) 0))),  -- vmovd r8d,xmm0
  (0x13c, "c5f970c801", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 0, 0] i))),  -- vpshufd xmm1,xmm0,0x1
  (0x141, "c4c1797ec9", fun s => s.keep 5 9 (wide (lane 32 (s.v 1) 0))),  -- vmovd r9d,xmm1
  (0x146, "83fa04", fun s => s.cmp 3 (wide (low (s.r 2))) 0x4),  -- cmp edx,0x4
  (0x149, "7312", fun s => s.jump 2 349 fun a b => !a.ult b),  -- jae 0x15d
  (0x14b, "0fb6441704", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 2 + 0x4)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rdx*1+0x4]
  (0x150, "83e03f", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x3f))),  -- and eax,0x3f
  (0x153, "0fb64c1708", fun s => s.keep 5 1 ((s.mem (s.r 7 + s.r 2 + 0x8)).setWidth 64)),  -- movzx ecx,BYTE PTR [rdi+rdx*1+0x8]
  (0x158, "83e13f", fun s => s.set 3 1 (wide (low (s.r 1) &&& 0x3f))),  -- and ecx,0x3f
  (0x15b, "eb26", fun s => { s with pc := 387 }),  -- jmp 0x183
  (0x15d, "0fb6441708", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 2 + 0x8)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rdx*1+0x8]
  (0x162, "89c1", fun s => s.keep 2 1 (wide (low (s.r 0)))),  -- mov ecx,eax
  (0x164, "83e00f", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0xf))),  -- and eax,0xf
  (0x167, "c1e904", fun s => s.set 3 1 (wide (low (s.r 1) >>> 4))),  -- shr ecx,0x4
  (0x16a, "0fb61c17", fun s => s.keep 4 3 ((s.mem (s.r 7 + s.r 2)).setWidth 64)),  -- movzx ebx,BYTE PTR [rdi+rdx*1]
  (0x16e, "c1eb06", fun s => s.set 3 3 (wide (low (s.r 3) >>> 6))),  -- shr ebx,0x6
  (0x171, "c1e304", fun s => s.set 3 3 (wide (low (s.r 3) <<< 4))),  -- shl ebx,0x4
  (0x174, "09d8", fun s => s.set 2 0 (wide (low (s.r 0) ||| low (s.r 3)))),  -- or eax,ebx
  (0x176, "0fb65c1704", fun s => s.keep 5 3 ((s.mem (s.r 7 + s.r 2 + 0x4)).setWidth 64)),  -- movzx ebx,BYTE PTR [rdi+rdx*1+0x4]
  (0x17b, "c1eb06", fun s => s.set 3 3 (wide (low (s.r 3) >>> 6))),  -- shr ebx,0x6
  (0x17e, "c1e304", fun s => s.set 3 3 (wide (low (s.r 3) <<< 4))),  -- shl ebx,0x4
  (0x181, "09d9", fun s => s.set 2 1 (wide (low (s.r 1) ||| low (s.r 3)))),  -- or ecx,ebx
  (0x183, "410fafc0", fun s => s.set 4 0 (wide (low (s.r 0) * low (s.r 8)))),  -- imul eax,r8d
  (0x187, "410fafc9", fun s => s.set 4 1 (wide (low (s.r 1) * low (s.r 9)))),  -- imul ecx,r9d
  (0x18b, "31db", fun s => s.set 2 3 0),  -- xor ebx,ebx
  (0x18d, "29cb", fun s => s.set 2 3 (wide (low (s.r 3) - low (s.r 1)))),  -- sub ebx,ecx
  (0x18f, "c5f96ec0", fun s => s.vec 4 0 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm0,eax
  (0x193, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0x197, "c5f96ecb", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 3))),  -- vmovd xmm1,ebx
  (0x19b, "c5f85bc9", fun s => s.vec 4 1 (mk 32 4 fun i => E.itof (lane 32 (s.v 1) i))),  -- vcvtdq2ps xmm1,xmm1
  (0x19f, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0x1a3, "c5f259ce", fun s => s.vec 4 1 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 6) 0) else lane 32 (s.v 1) i)),  -- vmulss xmm1,xmm1,xmm6
  (0x1a7, "c5fa58c1", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0) else lane 32 (s.v 0) i)),  -- vaddss xmm0,xmm0,xmm1
  (0x1ab, "c4c17a5902", fun s => s.vec 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,DWORD PTR [r10]
  (0x1b0, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0x1b4, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x1b8, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x1bc, "ffc2", fun s => s.set 2 2 (wide (low (s.r 2) + 1))),  -- inc edx
  (0x1be, "83fa08", fun s => s.cmp 3 (wide (low (s.r 2))) 0x8),  -- cmp edx,0x8
  (0x1c1, "0f8502ffffff", fun s => s.jump 6 201 fun a b => a != b),  -- jne 0xc9
  (0x1c7, "4a8dbc1f90000000", fun s => s.keep 8 7 (s.r 7 + s.r 11 + 0x90)),  -- lea rdi,[rdi+r11*1+0x90]
  (0x1cf, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x1d2, "e9cefeffff", fun s => { s with pc := 165 }),  -- jmp 0xa5
  (0x1d7, "c5f97ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0))),  -- vmovd eax,xmm7
  (0x1db, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0x1de, "e96b010000", fun s => { s with pc := 846 }),  -- jmp 0x34e
  (0x1e3, "0f57ff", fun s => s.sse 3 7 0),  -- xorps xmm7,xmm7
  (0x1e6, "b800008077", fun s => s.keep 5 0 0x77800000),  -- mov eax,0x77800000
  (0x1eb, "66440f6ec0", fun s => s.sse 5 8 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm8,eax
  (0x1f0, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x1f3, "0f8451010000", fun s => s.jump 6 842 fun a b => a == b),  -- je 0x34a
  (0x1f9, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0x1fb, "4531c0", fun s => s.set 3 8 0),  -- xor r8d,r8d
  (0x1fe, "4531c9", fun s => s.set 3 9 0),  -- xor r9d,r9d
  (0x201, "31db", fun s => s.set 2 3 0),  -- xor ebx,ebx
  (0x203, "0fb6441f10", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 3 + 0x10)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rbx*1+0x10]
  (0x208, "89d1", fun s => s.keep 2 1 (wide (low (s.r 2)))),  -- mov ecx,edx
  (0x20a, "d3e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> ((s.r 1).toNat % 32)))),  -- shr eax,cl
  (0x20c, "c1e004", fun s => s.set 3 0 (wide (low (s.r 0) <<< 4))),  -- shl eax,0x4
  (0x20f, "83e010", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x10))),  -- and eax,0x10
  (0x212, "4489d9", fun s => s.keep 3 1 (wide (low (s.r 11)))),  -- mov ecx,r11d
  (0x215, "d1e9", fun s => s.set 2 1 (wide (low (s.r 1) >>> 1))),  -- shr ecx,1
  (0x217, "21c8", fun s => s.set 2 0 (wide (low (s.r 0) &&& low (s.r 1)))),  -- and eax,ecx
  (0x219, "410fbe0c1c", fun s => s.keep 5 1 (wide ((s.mem (s.r 12 + s.r 3)).signExtend 32))),  -- movsx ecx,BYTE PTR [r12+rbx*1]
  (0x21e, "4101c9", fun s => s.set 3 9 (wide (low (s.r 9) + low (s.r 1)))),  -- add r9d,ecx
  (0x221, "0fafc1", fun s => s.set 3 0 (wide (low (s.r 0) * low (s.r 1)))),  -- imul eax,ecx
  (0x224, "4101c0", fun s => s.set 3 8 (wide (low (s.r 8) + low (s.r 0)))),  -- add r8d,eax
  (0x227, "89d0", fun s => s.keep 2 0 (wide (low (s.r 2)))),  -- mov eax,edx
  (0x229, "d1e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> 1))),  -- shr eax,1
  (0x22b, "c1e005", fun s => s.set 3 0 (wide (low (s.r 0) <<< 5))),  -- shl eax,0x5
  (0x22e, "4c01d8", fun s => s.set 3 0 (s.r 0 + s.r 11)),  -- add rax,r11
  (0x231, "4801d8", fun s => s.set 3 0 (s.r 0 + s.r 3)),  -- add rax,rbx
  (0x234, "0fb6440710", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 0 + 0x10)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rax*1+0x10]
  (0x239, "89d1", fun s => s.keep 2 1 (wide (low (s.r 2)))),  -- mov ecx,edx
  (0x23b, "83e101", fun s => s.set 3 1 (wide (low (s.r 1) &&& 0x1))),  -- and ecx,0x1
  (0x23e, "c1e102", fun s => s.set 3 1 (wide (low (s.r 1) <<< 2))),  -- shl ecx,0x2
  (0x241, "d3e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> ((s.r 1).toNat % 32)))),  -- shr eax,cl
  (0x243, "83e00f", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0xf))),  -- and eax,0xf
  (0x246, "410fbe0c1c", fun s => s.keep 5 1 (wide ((s.mem (s.r 12 + s.r 3)).signExtend 32))),  -- movsx ecx,BYTE PTR [r12+rbx*1]
  (0x24b, "0fafc1", fun s => s.set 3 0 (wide (low (s.r 0) * low (s.r 1)))),  -- imul eax,ecx
  (0x24e, "4101c0", fun s => s.set 3 8 (wide (low (s.r 8) + low (s.r 0)))),  -- add r8d,eax
  (0x251, "ffc3", fun s => s.set 2 3 (wide (low (s.r 3) + 1))),  -- inc ebx
  (0x253, "83fb20", fun s => s.cmp 3 (wide (low (s.r 3))) 0x20),  -- cmp ebx,0x20
  (0x256, "75ab", fun s => s.jump 2 515 fun a b => a != b),  -- jne 0x203
  (0x258, "83fa04", fun s => s.cmp 3 (wide (low (s.r 2))) 0x4),  -- cmp edx,0x4
  (0x25b, "7312", fun s => s.jump 2 623 fun a b => !a.ult b),  -- jae 0x26f
  (0x25d, "0fb6441704", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 2 + 0x4)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rdx*1+0x4]
  (0x262, "83e03f", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x3f))),  -- and eax,0x3f
  (0x265, "0fb64c1708", fun s => s.keep 5 1 ((s.mem (s.r 7 + s.r 2 + 0x8)).setWidth 64)),  -- movzx ecx,BYTE PTR [rdi+rdx*1+0x8]
  (0x26a, "83e13f", fun s => s.set 3 1 (wide (low (s.r 1) &&& 0x3f))),  -- and ecx,0x3f
  (0x26d, "eb26", fun s => { s with pc := 661 }),  -- jmp 0x295
  (0x26f, "0fb6441708", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 2 + 0x8)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rdx*1+0x8]
  (0x274, "89c1", fun s => s.keep 2 1 (wide (low (s.r 0)))),  -- mov ecx,eax
  (0x276, "83e00f", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0xf))),  -- and eax,0xf
  (0x279, "c1e904", fun s => s.set 3 1 (wide (low (s.r 1) >>> 4))),  -- shr ecx,0x4
  (0x27c, "0fb61c17", fun s => s.keep 4 3 ((s.mem (s.r 7 + s.r 2)).setWidth 64)),  -- movzx ebx,BYTE PTR [rdi+rdx*1]
  (0x280, "c1eb06", fun s => s.set 3 3 (wide (low (s.r 3) >>> 6))),  -- shr ebx,0x6
  (0x283, "c1e304", fun s => s.set 3 3 (wide (low (s.r 3) <<< 4))),  -- shl ebx,0x4
  (0x286, "09d8", fun s => s.set 2 0 (wide (low (s.r 0) ||| low (s.r 3)))),  -- or eax,ebx
  (0x288, "0fb65c1704", fun s => s.keep 5 3 ((s.mem (s.r 7 + s.r 2 + 0x4)).setWidth 64)),  -- movzx ebx,BYTE PTR [rdi+rdx*1+0x4]
  (0x28d, "c1eb06", fun s => s.set 3 3 (wide (low (s.r 3) >>> 6))),  -- shr ebx,0x6
  (0x290, "c1e304", fun s => s.set 3 3 (wide (low (s.r 3) <<< 4))),  -- shl ebx,0x4
  (0x293, "09d9", fun s => s.set 2 1 (wide (low (s.r 1) ||| low (s.r 3)))),  -- or ecx,ebx
  (0x295, "410fafc0", fun s => s.set 4 0 (wide (low (s.r 0) * low (s.r 8)))),  -- imul eax,r8d
  (0x299, "410fafc9", fun s => s.set 4 1 (wide (low (s.r 1) * low (s.r 9)))),  -- imul ecx,r9d
  (0x29d, "31db", fun s => s.set 2 3 0),  -- xor ebx,ebx
  (0x29f, "29cb", fun s => s.set 2 3 (wide (low (s.r 3) - low (s.r 1)))),  -- sub ebx,ecx
  (0x2a1, "f30f2ac0", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.itof (low (s.r 0)) else lane 32 (s.v 0) i)),  -- cvtsi2ss xmm0,eax
  (0x2a5, "f30f2acb", fun s => s.sse 4 1 (mk 32 4 fun i => if i = 0 then E.itof (low (s.r 3)) else lane 32 (s.v 1) i)),  -- cvtsi2ss xmm1,ebx
  (0x2a9, "0fb707", fun s => s.keep 3 0 ((ld s.mem (s.r 7) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi]
  (0x2ac, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x2af, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x2b4, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x2b7, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x2bb, "f3410f59e8", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 8) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm8
  (0x2c0, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x2c5, "7209", fun s => s.jump 2 720 fun a b => a.ult b),  -- jb 0x2d0
  (0x2c7, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x2cc, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x2d0, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x2d6, "660f6ef3", fun s => s.sse 4 6 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm6,ebx
  (0x2da, "0f56ee", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 6) i)),  -- orps xmm5,xmm6
  (0x2dd, "f30f59c5", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- mulss xmm0,xmm5
  (0x2e1, "0fb74702", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x2) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x2]
  (0x2e5, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x2e8, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x2ed, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x2f0, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x2f4, "f3410f59e8", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 8) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm8
  (0x2f9, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x2fe, "7209", fun s => s.jump 2 777 fun a b => a.ult b),  -- jb 0x309
  (0x300, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x305, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x309, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x30f, "660f6ef3", fun s => s.sse 4 6 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm6,ebx
  (0x313, "0f56ee", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 6) i)),  -- orps xmm5,xmm6
  (0x316, "f30f59cd", fun s => s.sse 4 1 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 1) i)),  -- mulss xmm1,xmm5
  (0x31a, "f30f58c1", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0) else lane 32 (s.v 0) i)),  -- addss xmm0,xmm1
  (0x31e, "f3410f5902", fun s => s.sse 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- mulss xmm0,DWORD PTR [r10]
  (0x323, "f30f58f8", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm0
  (0x327, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x32b, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x32f, "ffc2", fun s => s.set 2 2 (wide (low (s.r 2) + 1))),  -- inc edx
  (0x331, "83fa08", fun s => s.cmp 3 (wide (low (s.r 2))) 0x8),  -- cmp edx,0x8
  (0x334, "0f85c1feffff", fun s => s.jump 6 507 fun a b => a != b),  -- jne 0x1fb
  (0x33a, "4a8dbc1f90000000", fun s => s.keep 8 7 (s.r 7 + s.r 11 + 0x90)),  -- lea rdi,[rdi+r11*1+0x90]
  (0x342, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x345, "e9a6feffff", fun s => { s with pc := 496 }),  -- jmp 0x1f0
  (0x34a, "660f7ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- movd eax,xmm7

theorem q5x_bytes (E : Env) : (q5x E).fits 0 846 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-q45k")).map (·.code)) = some (q5x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-q45k")).map (·.code)) = some (q5x Env.any).bytes)

theorem q5x_p0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0xb ∨ t.pc = 0x55) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q5x_p1 (E : Env) (s : State) (hp : s.pc = 0xb) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x26 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q5x_p2 (E : Env) (s : State) (hp : s.pc = 0x26) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x33 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q5x_p3 (E : Env) (s : State) (hp : s.pc = 0x33) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x44 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q5x_p4 (E : Env) (s : State) (hp : s.pc = 0x44) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q5x_p5 (E : Env) (s : State) (hp : s.pc = 0x4a) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x55) ∧ (t.v = s.v) ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q5x_p6 (E : Env) (s : State) (hp : s.pc = 0x55) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x1e3) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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
theorem q5x_begins (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x1e3) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := by
  have last : ∀ t, Go (q5x E) s t → t.pc = 0x55 → (t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) → ∃ t, Go (q5x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x1e3) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := fun t g h ⟨v, m, r⟩ => by
    obtain ⟨u, g', a, b, c, d⟩ := q5x_p6 E t h
    exact ⟨u, g.trans g', a, b.trans v, fun x hx => by rw [c, m x hx], fun q hq => (d q hq).trans (r q hq)⟩
  have mid : ∀ t, Go (q5x E) s t → t.pc = 0x4a → t.v = s.v → t.mem = s.mem → (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) → ∃ t, Go (q5x E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x1e3) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := fun t g h v m r => by
    obtain ⟨u, g', a, b, c, d⟩ := q5x_p5 E t h
    exact last u (g.trans g') a ⟨b.trans v, by rw [← m]; exact c, fun q hq => (d q hq).trans (r q hq)⟩
  obtain ⟨t0, g0, c0, v0, m0, r0⟩ := q5x_p0 E s hp
  rcases c0 with c0 | c0
  · obtain ⟨t1, g1, c1, v1, m1, r1⟩ := q5x_p1 E t0 c0
    have g1 := g0.trans g1; have v1 := v1.trans v0; have m1 := m1.trans m0; have r1 := fun q hq => (r1 q hq).trans (r0 q hq)
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, v2, m2, r2⟩ := q5x_p2 E t1 c1
      have g2 := g1.trans g2; have v2 := v2.trans v1; have m2 := m2.trans m1; have r2 := fun q hq => (r2 q hq).trans (r1 q hq)
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, v3, m3, r3⟩ := q5x_p3 E t2 c2
        have g3 := g2.trans g3; have v3 := v3.trans v2; have m3 := m3.trans m2; have r3 := fun q hq => (r3 q hq).trans (r2 q hq)
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, v4, m4, r4⟩ := q5x_p4 E t3 c3
          exact mid t4 (g3.trans g4) c4 (v4.trans v3) (m4.trans m3) fun q hq => (r4 q hq).trans (r3 q hq)
        · exact mid t3 g3 c3 v3 m3 r3
      · exact mid t2 g2 c2 v2 m2 r2
    · exact mid t1 g1 c1 v1 m1 r1
  · exact last t0 g0 c0 ⟨v0, fun x _ => by rw [m0], r0⟩

theorem k5_lt : ∀ j < 8, ((wide (low (BitVec.ofNat 64 j))).ult 0x4#64 = true ↔ j < 4) := by decide +kernel
theorem k5_and63 : ∀ b : BitVec 8, low (b.setWidth 64) &&& 63 = (b &&& 63#8).setWidth 32 := by decide +kernel
theorem k5_and15 : ∀ b : BitVec 8, low (b.setWidth 64) &&& 15 = (b &&& 15#8).setWidth 32 := by decide +kernel
theorem k5_shr4 : ∀ b : BitVec 8, low (b.setWidth 64) >>> 4 = (b >>> 4).setWidth 32 := by decide +kernel
theorem k5_up : ∀ b : BitVec 8, (low (b.setWidth 64) >>> 6) <<< 4 = ((b >>> 6) <<< 4).setWidth 32 := by decide +kernel
theorem and16 (y : BitVec 32) : y &&& 16 = if y.getLsbD 4 then 16#32 else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : (16#32).getLsbD i = decide (i = 4) := by
    have : ∀ i < 32, (16#32).getLsbD i = decide (i = 4) := by decide
    exact this i hi
  rw [BitVec.getLsbD_and, show (16 : BitVec 32) = 16#32 from rfl, e]
  by_cases h4 : i = 4
  · subst h4; cases y.getLsbD 4 <;> rfl
  · cases y.getLsbD 4 <;> simp [h4, e]
/-- The mask of the fifth bits, the same in every byte. -/
theorem mask16 (h : W) {i : Nat} (hi : i < 32) : lane 8 (mk 32 8 fun _ => (low h >>> 1 &&& 16) * 0x1010101) i = (h >>> 1).setWidth 8 &&& 16#8 := by
  have e : (h >>> 1).setWidth 8 &&& 16#8 = if (low h >>> 1).getLsbD 4 then 16#8 else 0#8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e : (16#8).getLsbD i = decide (i = 4) := by
      have : ∀ i < 8, (16#8).getLsbD i = decide (i = 4) := by decide
      exact this i hi
    rw [BitVec.getLsbD_and, e]
    by_cases h4 : i = 4
    · subst h4
      have : ((h >>> 1).setWidth 8).getLsbD 4 = (low h >>> 1).getLsbD 4 := by simp [low]
      rw [this]; cases (low h >>> 1).getLsbD 4 <;> rfl
    · cases (low h >>> 1).getLsbD 4 <;> simp [h4, e]
  rw [e, and16]
  cases (low h >>> 1).getLsbD 4
  · exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)
  · exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q5x_a1 (E : Env) (s : State) (hp : s.pc = 0xc9) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0xd9) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 0) i = s.mem (s.r 7 + (wide ((low (s.r 2) >>> 1) <<< 5) + s.r 11) + 16 + BitVec.ofNat 64 i)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_a2 (E : Env) (s : State) (hp : s.pc = 0xd9) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0xee) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 0) i = lane 8 (mk 16 16 fun j => lane 16 (s.v 0) j >>> (lane 64 (mk 32 1 fun _ => (low (s.r 2) &&& 1) <<< 2) 0).toNat) i &&& lane 8 (s.v 8) i) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_a3 (E : Env) (s : State) (hp : s.pc = 0xee) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x105) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 2) i = lane 8 (mk 16 16 fun j => lane 16 (mk 16 16 fun j => lane 16 (mk 8 32 fun i => s.mem (s.r 7 + 16 + BitVec.ofNat 64 i)) j >>> (lane 64 (mk 32 1 fun _ => low (s.r 2)) 0).toNat) j <<< 4) i &&& lane 8 (s.v 11) i) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_a4 (E : Env) (s : State) (hp : s.pc = 0x105) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x119) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (t.v 0 = maddub (mk 8 32 fun i => lane 8 (s.v 0) i ||| lane 8 (s.v 2) i) (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))) ∧ (t.v 1 = maddub (s.v 9) (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_a5 (E : Env) (s : State) (hp : s.pc = 0x119) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x137) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (madd 8 (s.v 0) (s.v 10)) 0 + lane 32 (madd 8 (s.v 0) (s.v 10)) 1) + (lane 32 (madd 8 (s.v 0) (s.v 10)) 2 + lane 32 (madd 8 (s.v 0) (s.v 10)) 3) + (lane 32 (madd 8 (s.v 0) (s.v 10)) 4 + lane 32 (madd 8 (s.v 0) (s.v 10)) 5) + (lane 32 (madd 8 (s.v 0) (s.v 10)) 6 + lane 32 (madd 8 (s.v 0) (s.v 10)) 7)) ∧ (lane 32 (t.v 0) 1 = (lane 32 (madd 8 (s.v 1) (s.v 10)) 0 + lane 32 (madd 8 (s.v 1) (s.v 10)) 1) + (lane 32 (madd 8 (s.v 1) (s.v 10)) 2 + lane 32 (madd 8 (s.v 1) (s.v 10)) 3) + (lane 32 (madd 8 (s.v 1) (s.v 10)) 4 + lane 32 (madd 8 (s.v 1) (s.v 10)) 5) + (lane 32 (madd 8 (s.v 1) (s.v 10)) 6 + lane 32 (madd 8 (s.v 1) (s.v 10)) 7)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    ac_rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hadd_lane, addd]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    ac_rfl

theorem q5x_a6 (E : Env) (s : State) (hp : s.pc = 0x137) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x146) ∧ (t.r 8 = wide (lane 32 (s.v 0) 0) ∧ t.r 9 = wide (lane 32 (s.v 0) 1)) ∧ (∀ q, q ∉ [8, 9] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])

theorem q5x_d0 (E : Env) (s : State) (hp : s.pc = 0x146) : ∃ t, Go (q5x E) s t ∧ (t.pc = if (wide (low (s.r 2))).ult 0x4#64 = true then 0x14b else 0x15d) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (wide (low (r 2))).ult 0x4#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem q5x_d1 (E : Env) (s : State) (hp : s.pc = 0x14b) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x183) ∧ (t.r 0 = wide ((low ((s.mem (s.r 7 + s.r 2 + 4)).setWidth 64)) &&& 63) ∧ t.r 1 = wide ((low ((s.mem (s.r 7 + s.r 2 + 8)).setWidth 64)) &&& 63)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_d2 (E : Env) (s : State) (hp : s.pc = 0x15d) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x183) ∧ (t.r 0 = wide (((low ((s.mem (s.r 7 + s.r 2 + 8)).setWidth 64)) &&& (15 : BitVec 32)) ||| ((low ((s.mem (s.r 7 + s.r 2)).setWidth 64)) >>> 6) <<< 4) ∧ t.r 1 = wide ((low ((s.mem (s.r 7 + s.r 2 + 8)).setWidth 64)) >>> 4 ||| ((low ((s.mem (s.r 7 + s.r 2 + 4)).setWidth 64)) >>> 6) <<< 4)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 12 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_d3 (E : Env) (s : State) (hp : s.pc = 0x183) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x18f) ∧ (t.r 0 = wide (low (s.r 0) * low (s.r 8)) ∧ low (t.r 3) = 0#32 - low (s.r 1) * low (s.r 9)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_d (E : Env) (s : State) (j : Nat) (hj : j < 8) (h2 : s.r 2 = BitVec.ofNat 64 j) (hp : s.pc = 0x146) : ∃ t, Go (q5x E) s t ∧ t.pc = 0x18f ∧ low (t.r 0) = (k5scale s.mem (s.r 7) j).setWidth 32 * low (s.r 8) ∧
    low (t.r 3) = - ((k5least s.mem (s.r 7) j).setWidth 32 * low (s.r 9)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := by
  obtain ⟨t0, g0, p0, r0, m0, v0⟩ := q5x_d0 E s hp
  have fin : ∀ t1, Go (q5x E) t0 t1 → t1.pc = 0x183 → t1.r 0 = wide ((k5scale s.mem (s.r 7) j).setWidth 32) → t1.r 1 = wide ((k5least s.mem (s.r 7) j).setWidth 32) → (∀ q, q ∉ [0, 1, 3] → t1.r q = t0.r q) → t1.mem = t0.mem → t1.v = t0.v →
      ∃ t, Go (q5x E) s t ∧ t.pc = 0x18f ∧ low (t.r 0) = (k5scale s.mem (s.r 7) j).setWidth 32 * low (s.r 8) ∧
        low (t.r 3) = - ((k5least s.mem (s.r 7) j).setWidth 32 * low (s.r 9)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := fun t1 g1 p1 a1 b1 r1 m1 v1 => by
    obtain ⟨t2, g2, p2, a2, r2, m2, v2⟩ := q5x_d3 E t1 p1
    refine ⟨t2, (g0.trans g1).trans g2, p2, ?_, ?_, fun q hq => by rw [r2 q hq, r1 q hq, r0], by rw [m2, m1, m0], by rw [v2, v1, v0]⟩
    · rw [a2.1, low_wide', a1, low_wide', r1 8 (by decide), r0]
    · rw [a2.2, b1, low_wide', r1 9 (by decide), r0, BitVec.sub_eq_add_neg, BitVec.zero_add]
  have ad : ∀ o, s.r 7 + BitVec.ofNat 64 j + BitVec.ofNat 64 o = s.r 7 + BitVec.ofNat 64 (o + j) := fun o => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have ad4 : s.r 7 + BitVec.ofNat 64 j + 4 = s.r 7 + BitVec.ofNat 64 (4 + j) := ad 4
  have ad8 : s.r 7 + BitVec.ofNat 64 j + 8 = s.r 7 + BitVec.ofNat 64 (8 + j) := ad 8
  rw [h2] at p0
  by_cases h : j < 4
  · obtain ⟨t1, g1, p1, a1, r1, m1, v1⟩ := q5x_d1 E t0 (by rw [p0, ite_eq_left ((k5_lt j hj).2 h)])
    refine fin t1 g1 p1 ?_ ?_ r1 m1 v1
    · rw [a1.1, r0, m0, h2, ad4, k5_and63, k5scale, ite_eq_left h]
    · rw [a1.2, r0, m0, h2, ad8, k5_and63, k5least, ite_eq_left h]
  · obtain ⟨t1, g1, p1, a1, r1, m1, v1⟩ := q5x_d2 E t0 (by rw [p0, ite_eq_right (fun e => h ((k5_lt j hj).1 e))])
    refine fin t1 g1 p1 ?_ ?_ r1 m1 v1
    · rw [a1.1, r0, m0, h2, ad8, k5_and15, k5_up, ← BitVec.setWidth_or, k5scale, ite_eq_right h]
    · rw [a1.2, r0, m0, h2, ad8, ad4, k5_shr4, k5_up, ← BitVec.setWidth_or, k5least, ite_eq_right h]

theorem q5x_t1 (E : Env) (s : State) (hp : s.pc = 0x18f) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x19f) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.itof (low (s.r 0)) ∧ lane 32 (t.v 1) 0 = E.itof (low (s.r 3))) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_t2 (E : Env) (s : State) (hp : s.pc = 0x19f) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x1b4) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0)) (E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 6) 0))) (ld s.mem (s.r 10) 4))) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_a7 (E : Env) (s : State) (hp : s.pc = 0x1b4) : ∃ t, Go (q5x E) s t ∧ (t.pc = if wide (low (wide (low (s.r 2) + 1))) = 8#64 then 0x1c7 else 0xc9) ∧ (t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧ t.r 2 = wide (low (s.r 2) + 1)) ∧ (∀ q, q ∉ [2, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (wide (low (r 2) + 1))) = 8#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_a8 (E : Env) (s : State) (hp : s.pc = 0x1c7) : ∃ t, Go (q5x E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x1d7 else 0xae) ∧ (t.r 7 = s.r 7 + s.r 11 + 144 ∧ t.r 6 = s.r 6 - 1) ∧ (∀ q, q ∉ [6, 7] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_a9 (E : Env) (s : State) (hp : s.pc = 0xae) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0xc9) ∧ (t.r 2 = 0) ∧ (∀ q, q ∉ [0, 2] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.htof (ld s.mem (s.r 7) 2)) ∧ (lane 32 (t.v 6) 0 = E.htof (ld s.mem (s.r 7 + 2) 2)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_ld16]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_ld16]

theorem q5x_b0 (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x62) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) := by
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

theorem q5x_b1 (E : Env) (s : State) (hp : s.pc = 0x62) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x70) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 8) i = 15#8) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q5x_b2 (E : Env) (s : State) (hp : s.pc = 0x70) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x7e) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 9) i = 1#8) := by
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

theorem q5x_b3 (E : Env) (s : State) (hp : s.pc = 0x7e) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x8c) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 16 (t.v 10) i = 1#16) := by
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
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact lane_16_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q5x_b4 (E : Env) (s : State) (hp : s.pc = 0x8c) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0xa5) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 11) i = (s.r 11 >>> 1).setWidth 8 &&& 16#8) := by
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
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    exact mask16 _ hi

theorem q5x_b5 (E : Env) (s : State) (hp : s.pc = 0xa5) : ∃ t, Go (q5x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x1d7 else 0xae) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_b6 (E : Env) (s : State) (hp : s.pc = 0x1d7) : ∃ t, Go (q5x E) s t ∧ (t.pc = 846) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

theorem q5x_e0 (E : Env) (s : State) (hp : s.pc = 0x1e3) : ∃ t, Go (q5x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x34a else 0x1f9) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) ∧ (lane 32 (t.v 8) 0 = 0x77800000#32) := by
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

theorem q5x_e1 (E : Env) (s : State) (hp : s.pc = 0x1f9) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x1fb) ∧ (t.r 2 = 0) ∧ (∀ q, q ∉ [2] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_e2 (E : Env) (s : State) (hp : s.pc = 0x1fb) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x203) ∧ (t.r 8 = 0 ∧ t.r 9 = 0 ∧ t.r 3 = 0) ∧ (∀ q, q ∉ [3, 8, 9] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_i1 (E : Env) (s : State) (hp : s.pc = 0x203) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x219) ∧ (t.r 0 = wide ((low ((s.mem (s.r 7 + s.r 3 + 16)).setWidth 64) >>> ((wide (low (s.r 2))).toNat % 32)) <<< 4 &&& (16 : BitVec 32) &&& low (s.r 11) >>> 1)) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_i2 (E : Env) (s : State) (hp : s.pc = 0x219) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x227) ∧ (t.r 9 = wide (low (s.r 9) + (s.mem (s.r 12 + s.r 3)).signExtend 32) ∧ t.r 8 = wide (low (s.r 8) + low (s.r 0) * (s.mem (s.r 12 + s.r 3)).signExtend 32)) ∧ (∀ q, q ∉ [0, 1, 8, 9] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_i3 (E : Env) (s : State) (hp : s.pc = 0x227) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x239) ∧ (t.r 0 = (s.mem (s.r 7 + (wide ((low (s.r 2) >>> 1) <<< 5) + s.r 11 + s.r 3) + 16)).setWidth 64) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_i4 (E : Env) (s : State) (hp : s.pc = 0x239) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x246) ∧ (t.r 0 = wide (low (s.r 0) >>> ((wide ((low (s.r 2) &&& 1) <<< 2)).toNat % 32) &&& 15)) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_i5 (E : Env) (s : State) (hp : s.pc = 0x246) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x251) ∧ (t.r 8 = wide (low (s.r 8) + low (s.r 0) * (s.mem (s.r 12 + s.r 3)).signExtend 32)) ∧ (∀ q, q ∉ [0, 1, 8] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_i6 (E : Env) (s : State) (hp : s.pc = 0x251) : ∃ t, Go (q5x E) s t ∧ (t.pc = if wide (low (wide (low (s.r 3) + 1))) = 32#64 then 0x258 else 0x203) ∧ (t.r 3 = wide (low (s.r 3) + 1)) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (wide (low (r 3) + 1))) = 32#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_z0 (E : Env) (s : State) (hp : s.pc = 0x258) : ∃ t, Go (q5x E) s t ∧ (t.pc = if (wide (low (s.r 2))).ult 0x4#64 = true then 0x25d else 0x26f) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 2 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (wide (low (r 2))).ult 0x4#64 = true <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · exact rfl
  · exact rfl
  · exact rfl

theorem q5x_z1 (E : Env) (s : State) (hp : s.pc = 0x25d) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x295) ∧ (t.r 0 = wide ((low ((s.mem (s.r 7 + s.r 2 + 4)).setWidth 64)) &&& 63) ∧ t.r 1 = wide ((low ((s.mem (s.r 7 + s.r 2 + 8)).setWidth 64)) &&& 63)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_z2 (E : Env) (s : State) (hp : s.pc = 0x26f) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x295) ∧ (t.r 0 = wide (((low ((s.mem (s.r 7 + s.r 2 + 8)).setWidth 64)) &&& (15 : BitVec 32)) ||| ((low ((s.mem (s.r 7 + s.r 2)).setWidth 64)) >>> 6) <<< 4) ∧ t.r 1 = wide ((low ((s.mem (s.r 7 + s.r 2 + 8)).setWidth 64)) >>> 4 ||| ((low ((s.mem (s.r 7 + s.r 2 + 4)).setWidth 64)) >>> 6) <<< 4)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 12 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_z3 (E : Env) (s : State) (hp : s.pc = 0x295) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2a1) ∧ (t.r 0 = wide (low (s.r 0) * low (s.r 8)) ∧ low (t.r 3) = 0#32 - low (s.r 1) * low (s.r 9)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    try rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_z (E : Env) (s : State) (j : Nat) (hj : j < 8) (h2 : s.r 2 = BitVec.ofNat 64 j) (hp : s.pc = 0x258) : ∃ t, Go (q5x E) s t ∧ t.pc = 0x2a1 ∧ low (t.r 0) = (k5scale s.mem (s.r 7) j).setWidth 32 * low (s.r 8) ∧
    low (t.r 3) = - ((k5least s.mem (s.r 7) j).setWidth 32 * low (s.r 9)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := by
  obtain ⟨t0, g0, p0, r0, m0, v0⟩ := q5x_z0 E s hp
  have fin : ∀ t1, Go (q5x E) t0 t1 → t1.pc = 0x295 → t1.r 0 = wide ((k5scale s.mem (s.r 7) j).setWidth 32) → t1.r 1 = wide ((k5least s.mem (s.r 7) j).setWidth 32) → (∀ q, q ∉ [0, 1, 3] → t1.r q = t0.r q) → t1.mem = t0.mem → t1.v = t0.v →
      ∃ t, Go (q5x E) s t ∧ t.pc = 0x2a1 ∧ low (t.r 0) = (k5scale s.mem (s.r 7) j).setWidth 32 * low (s.r 8) ∧
        low (t.r 3) = - ((k5least s.mem (s.r 7) j).setWidth 32 * low (s.r 9)) ∧ (∀ q, q ∉ [0, 1, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ t.v = s.v := fun t1 g1 p1 a1 b1 r1 m1 v1 => by
    obtain ⟨t2, g2, p2, a2, r2, m2, v2⟩ := q5x_z3 E t1 p1
    refine ⟨t2, (g0.trans g1).trans g2, p2, ?_, ?_, fun q hq => by rw [r2 q hq, r1 q hq, r0], by rw [m2, m1, m0], by rw [v2, v1, v0]⟩
    · rw [a2.1, low_wide', a1, low_wide', r1 8 (by decide), r0]
    · rw [a2.2, b1, low_wide', r1 9 (by decide), r0, BitVec.sub_eq_add_neg, BitVec.zero_add]
  have ad : ∀ o, s.r 7 + BitVec.ofNat 64 j + BitVec.ofNat 64 o = s.r 7 + BitVec.ofNat 64 (o + j) := fun o => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have ad4 : s.r 7 + BitVec.ofNat 64 j + 4 = s.r 7 + BitVec.ofNat 64 (4 + j) := ad 4
  have ad8 : s.r 7 + BitVec.ofNat 64 j + 8 = s.r 7 + BitVec.ofNat 64 (8 + j) := ad 8
  rw [h2] at p0
  by_cases h : j < 4
  · obtain ⟨t1, g1, p1, a1, r1, m1, v1⟩ := q5x_z1 E t0 (by rw [p0, ite_eq_left ((k5_lt j hj).2 h)])
    refine fin t1 g1 p1 ?_ ?_ r1 m1 v1
    · rw [a1.1, r0, m0, h2, ad4, k5_and63, k5scale, ite_eq_left h]
    · rw [a1.2, r0, m0, h2, ad8, k5_and63, k5least, ite_eq_left h]
  · obtain ⟨t1, g1, p1, a1, r1, m1, v1⟩ := q5x_z2 E t0 (by rw [p0, ite_eq_right (fun e => h ((k5_lt j hj).1 e))])
    refine fin t1 g1 p1 ?_ ?_ r1 m1 v1
    · rw [a1.1, r0, m0, h2, ad8, k5_and15, k5_up, ← BitVec.setWidth_or, k5scale, ite_eq_right h]
    · rw [a1.2, r0, m0, h2, ad8, ad4, k5_shr4, k5_up, ← BitVec.setWidth_or, k5least, ite_eq_right h]

theorem q5x_f1 (E : Env) (s : State) (hp : s.pc = 0x2a1) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2a9) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.itof (low (s.r 0)) ∧ lane 32 (t.v 1) 0 = E.itof (low (s.r 3))) := by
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
    rcases hq with rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · constructor <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_g1 (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x2a9) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2c0) ∧ (low (t.r 0) = ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp only at h11
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x, h11]

theorem q5x_g0 (E : Env) (s : State) (hp : s.pc = 0x2c0) : ∃ t, Go (q5x E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x2d0 else 0x2c7) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_g2 (E : Env) (s : State) (hp : s.pc = 0x2c7) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2d0) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem q5x_g3 (E : Env) (s : State) (hp : s.pc = 0x2d0) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2dd) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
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

theorem q5x_g (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x2a9) : ∃ t, Go (q5x E) s t ∧ t.pc = 0x2dd ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := q5x_g1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := q5x_g0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [0, 1, 7, 8] → q ∈ [0, 1, 6, 7, 8] := by decide
  by_cases c : ((ld s.mem (s.r 7) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := q5x_g3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := q5x_g2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := q5x_g3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem q5x_h1 (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x2e1) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2f9) ∧ (low (t.r 0) = ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7 + 2) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp only at h11
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, u13x, h11]

theorem q5x_h0 (E : Env) (s : State) (hp : s.pc = 0x2f9) : ∃ t, Go (q5x E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x309 else 0x300) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_h2 (E : Env) (s : State) (hp : s.pc = 0x300) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x309) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem q5x_h3 (E : Env) (s : State) (hp : s.pc = 0x309) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x316) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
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

theorem q5x_h (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x2e1) : ∃ t, Go (q5x E) s t ∧ t.pc = 0x316 ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7 + 2) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := q5x_h1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := q5x_h0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [0, 1, 7, 8] → q ∈ [0, 1, 6, 7, 8] := by decide
  by_cases c : ((ld s.mem (s.r 7 + 2) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := q5x_h3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := q5x_h2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := q5x_h3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem q5x_f2 (E : Env) (s : State) (hp : s.pc = 0x2dd) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x2e1) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [1, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0)) := by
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
    rcases hq with rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_f3 (E : Env) (s : State) (hp : s.pc = 0x316) : ∃ t, Go (q5x E) s t ∧ (t.pc = 0x327) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (lane 32 (s.v 0) 0) (E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 5) 0))) (ld s.mem (s.r 10) 4))) := by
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
    rcases hq with rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q5x_f4 (E : Env) (s : State) (hp : s.pc = 0x327) : ∃ t, Go (q5x E) s t ∧ (t.pc = if wide (low (wide (low (s.r 2) + 1))) = 8#64 then 0x33a else 0x1fb) ∧ (t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧ t.r 2 = wide (low (s.r 2) + 1)) ∧ (∀ q, q ∉ [2, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 5 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : wide (low (wide (low (r 2) + 1))) = 8#64 <;> simp [State.jump, State.cmp, State.dec, State.keep, State.set, State.sse, State.vec, put, h]
  · refine ⟨?_, ?_, ?_⟩ <;> simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, hq, not_false_eq_true]
  · exact rfl
  · exact rfl

theorem q5x_f5 (E : Env) (s : State) (hp : s.pc = 0x33a) : ∃ t, Go (q5x E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x34a else 0x1f9) ∧ (t.r 7 = s.r 7 + s.r 11 + 144 ∧ t.r 6 = s.r 6 - 1) ∧ (∀ q, q ∉ [6, 7] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem q5x_f6 (E : Env) (s : State) (hp : s.pc = 0x34a) : ∃ t, Go (q5x E) s t ∧ (t.pc = 846) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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
