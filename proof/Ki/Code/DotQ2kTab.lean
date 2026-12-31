import Ki.Code.Gguf
/-! The loop of `dot` over blocks of Q2_K, x86-64: the instructions, then what they come to (`dot_q2k_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

def qkx (E : Env) : Code := [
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
  (0x58, "0f8510010000", fun s => s.jump 6 366 fun a b => a != b),  -- jne 0x16e
  (0x5e, "c5c057ff", fun s => s.vec 4 7 0),  -- vxorps xmm7,xmm7,xmm7
  (0x62, "b803030303", fun s => s.keep 5 0 0x3030303),  -- mov eax,0x3030303
  (0x67, "c5796ec0", fun s => s.vec 4 8 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm8,eax
  (0x6b, "c4427d58c0", fun s => s.vec 5 8 (mk 32 8 fun _ => lane 32 (s.v 8) 0)),  -- vpbroadcastd ymm8,xmm8
  (0x70, "b801010101", fun s => s.keep 5 0 0x1010101),  -- mov eax,0x1010101
  (0x75, "c5796ec8", fun s => s.vec 4 9 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm9,eax
  (0x79, "c4427d58c9", fun s => s.vec 5 9 (mk 32 8 fun _ => lane 32 (s.v 9) 0)),  -- vpbroadcastd ymm9,xmm9
  (0x7e, "b80f000f00", fun s => s.keep 5 0 0xf000f),  -- mov eax,0xf000f
  (0x83, "c5796ed0", fun s => s.vec 4 10 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm10,eax
  (0x87, "c4427d58d2", fun s => s.vec 5 10 (mk 32 8 fun _ => lane 32 (s.v 10) 0)),  -- vpbroadcastd ymm10,xmm10
  (0x8c, "c44125efdb", fun s => s.vec 5 11 0),  -- vpxor ymm11,ymm11,ymm11
  (0x91, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x94, "0f84c8000000", fun s => s.jump 6 354 fun a b => a == b),  -- je 0x162
  (0x9a, "0fb74750", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x50) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x50]
  (0x9e, "c5f96ee8", fun s => s.vec 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm5,eax
  (0xa2, "c4e27913ed", fun s => s.vec 5 5 (mk 32 4 fun i => E.htof (lane 16 (s.v 5) i))),  -- vcvtph2ps xmm5,xmm5
  (0xa7, "0fb74752", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x52) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x52]
  (0xab, "c5f96ef0", fun s => s.vec 4 6 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm6,eax
  (0xaf, "c4e27913f6", fun s => s.vec 5 6 (mk 32 4 fun i => E.htof (lane 16 (s.v 6) i))),  -- vcvtph2ps xmm6,xmm6
  (0xb4, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0xb6, "89d0", fun s => s.keep 2 0 (wide (low (s.r 2)))),  -- mov eax,edx
  (0xb8, "83e004", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x4))),  -- and eax,0x4
  (0xbb, "c5fe6f44c710", fun s => s.vec 6 0 (mk 8 32 fun i => s.mem (s.r 7 + s.r 0 * 8 + 0x10 + BitVec.ofNat 64 i))),  -- vmovdqu ymm0,YMMWORD PTR [rdi+rax*8+0x10]
  (0xc1, "89d0", fun s => s.keep 2 0 (wide (low (s.r 2)))),  -- mov eax,edx
  (0xc3, "83e003", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x3))),  -- and eax,0x3
  (0xc6, "01c0", fun s => s.set 2 0 (wide (low (s.r 0) + low (s.r 0)))),  -- add eax,eax
  (0xc8, "c5f96ec8", fun s => s.vec 4 1 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm1,eax
  (0xcc, "c5fdd1c1", fun s => s.vec 4 0 (mk 16 16 fun i => lane 16 (s.v 0) i >>> (lane 64 (s.v 1) 0).toNat)),  -- vpsrlw ymm0,ymm0,xmm1
  (0xd0, "c4c17ddbc0", fun s => s.vec 5 0 (mk 8 32 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- vpand ymm0,ymm0,ymm8
  (0xd5, "c4c17e6f0c24", fun s => s.vec 6 1 (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- vmovdqu ymm1,YMMWORD PTR [r12]
  (0xdb, "c4e27d04c1", fun s => s.vec 5 0 (maddub (s.v 0) (s.v 1))),  -- vpmaddubsw ymm0,ymm0,ymm1
  (0xe0, "c4e23504c9", fun s => s.vec 5 1 (maddub (s.v 9) (s.v 1))),  -- vpmaddubsw ymm1,ymm9,ymm1
  (0xe5, "c4e279321457", fun s => s.vec 6 2 (mk 64 2 fun i => (s.mem (s.r 7 + s.r 2 * 2 + BitVec.ofNat 64 i)).setWidth 64)),  -- vpmovzxbq xmm2,WORD PTR [rdi+rdx*2]
  (0xeb, "c4e3fd00d250", fun s => s.vec 6 2 (mk 64 4 fun i => lane 64 (s.v 2) (pick [0, 0, 1, 1] i))),  -- vpermq ymm2,ymm2,0x50
  (0xf1, "c5ff70d200", fun s => s.vec 5 2 (mk 16 16 fun i => lane 16 (s.v 2) (if i % 8 < 4 then i / 8 * 8 else i))),  -- vpshuflw ymm2,ymm2,0x0
  (0xf6, "c5fe70d200", fun s => s.vec 5 2 (mk 16 16 fun i => lane 16 (s.v 2) (if i % 8 < 4 then i else i / 8 * 8 + 4))),  -- vpshufhw ymm2,ymm2,0x0
  (0xfb, "c4c16ddbda", fun s => s.vec 5 3 (mk 8 32 fun i => lane 8 (s.v 2) i &&& lane 8 (s.v 10) i)),  -- vpand ymm3,ymm2,ymm10
  (0x100, "c5ed71d204", fun s => s.vec 5 2 (mk 16 16 fun i => lane 16 (s.v 2) i >>> 4)),  -- vpsrlw ymm2,ymm2,0x4
  (0x105, "c5a5f9d2", fun s => s.vec 4 2 (mk 16 16 fun i => lane 16 (s.v 11) i - lane 16 (s.v 2) i)),  -- vpsubw ymm2,ymm11,ymm2
  (0x109, "c5fdf5c3", fun s => s.vec 4 0 (madd 8 (s.v 0) (s.v 3))),  -- vpmaddwd ymm0,ymm0,ymm3
  (0x10d, "c5f5f5ca", fun s => s.vec 4 1 (madd 8 (s.v 1) (s.v 2))),  -- vpmaddwd ymm1,ymm1,ymm2
  (0x111, "c4e27d02c1", fun s => s.vec 5 0 (hadd 2 (s.v 0) (s.v 1))),  -- vphaddd ymm0,ymm0,ymm1
  (0x116, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0x11c, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x120, "c4e27902c0", fun s => s.vec 5 0 (hadd 1 (s.v 0) (s.v 0))),  -- vphaddd xmm0,xmm0,xmm0
  (0x125, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0x129, "c5f970c801", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 0, 0] i))),  -- vpshufd xmm1,xmm0,0x1
  (0x12e, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0x132, "c5f259ce", fun s => s.vec 4 1 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 6) 0) else lane 32 (s.v 1) i)),  -- vmulss xmm1,xmm1,xmm6
  (0x136, "c5fa58c1", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0) else lane 32 (s.v 0) i)),  -- vaddss xmm0,xmm0,xmm1
  (0x13a, "c4c17a5902", fun s => s.vec 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,DWORD PTR [r10]
  (0x13f, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0x143, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x147, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x14b, "ffc2", fun s => s.set 2 2 (wide (low (s.r 2) + 1))),  -- inc edx
  (0x14d, "83fa08", fun s => s.cmp 3 (wide (low (s.r 2))) 0x8),  -- cmp edx,0x8
  (0x150, "0f8560ffffff", fun s => s.jump 6 182 fun a b => a != b),  -- jne 0xb6
  (0x156, "4883c754", fun s => s.set 4 7 (s.r 7 + 0x54)),  -- add rdi,0x54
  (0x15a, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x15d, "e92fffffff", fun s => { s with pc := 145 }),  -- jmp 0x91
  (0x162, "c5f97ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0))),  -- vmovd eax,xmm7
  (0x166, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0x169, "e91a010000", fun s => { s with pc := 648 }),  -- jmp 0x288
  (0x16e, "0f57ff", fun s => s.sse 3 7 0),  -- xorps xmm7,xmm7
  (0x171, "b800008077", fun s => s.keep 5 0 0x77800000),  -- mov eax,0x77800000
  (0x176, "66440f6ec0", fun s => s.sse 5 8 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm8,eax
  (0x17b, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x17e, "0f8400010000", fun s => s.jump 6 644 fun a b => a == b),  -- je 0x284
  (0x184, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0x186, "4531c0", fun s => s.set 3 8 0),  -- xor r8d,r8d
  (0x189, "4531c9", fun s => s.set 3 9 0),  -- xor r9d,r9d
  (0x18c, "4531db", fun s => s.set 3 11 0),  -- xor r11d,r11d
  (0x18f, "4489d8", fun s => s.keep 3 0 (wide (low (s.r 11)))),  -- mov eax,r11d
  (0x192, "c1e804", fun s => s.set 3 0 (wide (low (s.r 0) >>> 4))),  -- shr eax,0x4
  (0x195, "488d0450", fun s => s.keep 4 0 (s.r 0 + s.r 2 * 2)),  -- lea rax,[rax+rdx*2]
  (0x199, "0fb61c07", fun s => s.keep 4 3 ((s.mem (s.r 7 + s.r 0)).setWidth 64)),  -- movzx ebx,BYTE PTR [rdi+rax*1]
  (0x19d, "89d0", fun s => s.keep 2 0 (wide (low (s.r 2)))),  -- mov eax,edx
  (0x19f, "83e004", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x4))),  -- and eax,0x4
  (0x1a2, "498d04c3", fun s => s.keep 4 0 (s.r 11 + s.r 0 * 8)),  -- lea rax,[r11+rax*8]
  (0x1a6, "0fb6440710", fun s => s.keep 5 0 ((s.mem (s.r 7 + s.r 0 + 0x10)).setWidth 64)),  -- movzx eax,BYTE PTR [rdi+rax*1+0x10]
  (0x1ab, "89d1", fun s => s.keep 2 1 (wide (low (s.r 2)))),  -- mov ecx,edx
  (0x1ad, "83e103", fun s => s.set 3 1 (wide (low (s.r 1) &&& 0x3))),  -- and ecx,0x3
  (0x1b0, "01c9", fun s => s.set 2 1 (wide (low (s.r 1) + low (s.r 1)))),  -- add ecx,ecx
  (0x1b2, "d3e8", fun s => s.set 2 0 (wide (low (s.r 0) >>> ((s.r 1).toNat % 32)))),  -- shr eax,cl
  (0x1b4, "83e003", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x3))),  -- and eax,0x3
  (0x1b7, "89d9", fun s => s.keep 2 1 (wide (low (s.r 3)))),  -- mov ecx,ebx
  (0x1b9, "83e10f", fun s => s.set 3 1 (wide (low (s.r 1) &&& 0xf))),  -- and ecx,0xf
  (0x1bc, "0fafc1", fun s => s.set 3 0 (wide (low (s.r 0) * low (s.r 1)))),  -- imul eax,ecx
  (0x1bf, "430fbe0c1c", fun s => s.keep 5 1 (wide ((s.mem (s.r 12 + s.r 11)).signExtend 32))),  -- movsx ecx,BYTE PTR [r12+r11*1]
  (0x1c4, "0fafc1", fun s => s.set 3 0 (wide (low (s.r 0) * low (s.r 1)))),  -- imul eax,ecx
  (0x1c7, "4101c0", fun s => s.set 3 8 (wide (low (s.r 8) + low (s.r 0)))),  -- add r8d,eax
  (0x1ca, "c1eb04", fun s => s.set 3 3 (wide (low (s.r 3) >>> 4))),  -- shr ebx,0x4
  (0x1cd, "0fafd9", fun s => s.set 3 3 (wide (low (s.r 3) * low (s.r 1)))),  -- imul ebx,ecx
  (0x1d0, "4129d9", fun s => s.set 3 9 (wide (low (s.r 9) - low (s.r 3)))),  -- sub r9d,ebx
  (0x1d3, "41ffc3", fun s => s.set 3 11 (wide (low (s.r 11) + 1))),  -- inc r11d
  (0x1d6, "4183fb20", fun s => s.cmp 4 (wide (low (s.r 11))) 0x20),  -- cmp r11d,0x20
  (0x1da, "75b3", fun s => s.jump 2 399 fun a b => a != b),  -- jne 0x18f
  (0x1dc, "f3410f2ac0", fun s => s.sse 5 0 (mk 32 4 fun i => if i = 0 then E.itof (low (s.r 8)) else lane 32 (s.v 0) i)),  -- cvtsi2ss xmm0,r8d
  (0x1e1, "f3410f2ac9", fun s => s.sse 5 1 (mk 32 4 fun i => if i = 0 then E.itof (low (s.r 9)) else lane 32 (s.v 1) i)),  -- cvtsi2ss xmm1,r9d
  (0x1e6, "0fb74750", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x50) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x50]
  (0x1ea, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x1ed, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x1f2, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x1f5, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x1f9, "f3410f59e8", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 8) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm8
  (0x1fe, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x203, "7209", fun s => s.jump 2 526 fun a b => a.ult b),  -- jb 0x20e
  (0x205, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x20a, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x20e, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x214, "660f6ef3", fun s => s.sse 4 6 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm6,ebx
  (0x218, "0f56ee", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 6) i)),  -- orps xmm5,xmm6
  (0x21b, "f30f59c5", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- mulss xmm0,xmm5
  (0x21f, "0fb74752", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x52) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x52]
  (0x223, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x226, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x22b, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x22e, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x232, "f3410f59e8", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 8) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm8
  (0x237, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x23c, "7209", fun s => s.jump 2 583 fun a b => a.ult b),  -- jb 0x247
  (0x23e, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x243, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x247, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x24d, "660f6ef3", fun s => s.sse 4 6 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm6,ebx
  (0x251, "0f56ee", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 6) i)),  -- orps xmm5,xmm6
  (0x254, "f30f59cd", fun s => s.sse 4 1 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 1) i)),  -- mulss xmm1,xmm5
  (0x258, "f30f58c1", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 1) 0) else lane 32 (s.v 0) i)),  -- addss xmm0,xmm1
  (0x25c, "f3410f5902", fun s => s.sse 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- mulss xmm0,DWORD PTR [r10]
  (0x261, "f30f58f8", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm0
  (0x265, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x269, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x26d, "ffc2", fun s => s.set 2 2 (wide (low (s.r 2) + 1))),  -- inc edx
  (0x26f, "83fa08", fun s => s.cmp 3 (wide (low (s.r 2))) 0x8),  -- cmp edx,0x8
  (0x272, "0f850effffff", fun s => s.jump 6 390 fun a b => a != b),  -- jne 0x186
  (0x278, "4883c754", fun s => s.set 4 7 (s.r 7 + 0x54)),  -- add rdi,0x54
  (0x27c, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x27f, "e9f7feffff", fun s => { s with pc := 379 }),  -- jmp 0x17b
  (0x284, "660f7ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- movd eax,xmm7

theorem qkx_bytes (E : Env) : (qkx E).fits 0 648 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-q2k")).map (·.code)) = some (qkx E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-q2k")).map (·.code)) = some (qkx Env.any).bytes)

theorem qkx_p0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0xb ∨ t.pc = 0x55) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem qkx_p1 (E : Env) (s : State) (hp : s.pc = 0xb) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x26 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem qkx_p2 (E : Env) (s : State) (hp : s.pc = 0x26) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x33 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem qkx_p3 (E : Env) (s : State) (hp : s.pc = 0x33) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x44 ∨ t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem qkx_p4 (E : Env) (s : State) (hp : s.pc = 0x44) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x4a) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem qkx_p5 (E : Env) (s : State) (hp : s.pc = 0x4a) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x55) ∧ (t.v = s.v) ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem qkx_p6 (E : Env) (s : State) (hp : s.pc = 0x55) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x16e) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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
theorem qkx_begins (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x16e) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := by
  have last : ∀ t, Go (qkx E) s t → t.pc = 0x55 → (t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) → ∃ t, Go (qkx E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x16e) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := fun t g h ⟨v, m, r⟩ => by
    obtain ⟨u, g', a, b, c, d⟩ := qkx_p6 E t h
    exact ⟨u, g.trans g', a, b.trans v, fun x hx => by rw [c, m x hx], fun q hq => (d q hq).trans (r q hq)⟩
  have mid : ∀ t, Go (qkx E) s t → t.pc = 0x4a → t.v = s.v → t.mem = s.mem → (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) → ∃ t, Go (qkx E) s t ∧ (t.pc = 0x5e ∨ t.pc = 0x16e) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q := fun t g h v m r => by
    obtain ⟨u, g', a, b, c, d⟩ := qkx_p5 E t h
    exact last u (g.trans g') a ⟨b.trans v, by rw [← m]; exact c, fun q hq => (d q hq).trans (r q hq)⟩
  obtain ⟨t0, g0, c0, v0, m0, r0⟩ := qkx_p0 E s hp
  rcases c0 with c0 | c0
  · obtain ⟨t1, g1, c1, v1, m1, r1⟩ := qkx_p1 E t0 c0
    have g1 := g0.trans g1; have v1 := v1.trans v0; have m1 := m1.trans m0; have r1 := fun q hq => (r1 q hq).trans (r0 q hq)
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, v2, m2, r2⟩ := qkx_p2 E t1 c1
      have g2 := g1.trans g2; have v2 := v2.trans v1; have m2 := m2.trans m1; have r2 := fun q hq => (r2 q hq).trans (r1 q hq)
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, v3, m3, r3⟩ := qkx_p3 E t2 c2
        have g3 := g2.trans g3; have v3 := v3.trans v2; have m3 := m3.trans m2; have r3 := fun q hq => (r3 q hq).trans (r2 q hq)
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, v4, m4, r4⟩ := qkx_p4 E t3 c3
          exact mid t4 (g3.trans g4) c4 (v4.trans v3) (m4.trans m3) fun q hq => (r4 q hq).trans (r3 q hq)
        · exact mid t3 g3 c3 v3 m3 r3
      · exact mid t2 g2 c2 v2 m2 r2
    · exact mid t1 g1 c1 v1 m1 r1
  · exact last t0 g0 c0 ⟨v0, fun x _ => by rw [m0], r0⟩

theorem lane_ld16 (h : BitVec 16) : lane 16 (mk 32 1 fun _ => low (h.setWidth 64)) 0 = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 0 * 16 + i < 1 * 32 := by omega
  have h0 : 0 * 16 + i < 256 := by omega
  have h2 : (0 * 16 + i) % 32 = i := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_mk 32 (by decide) _ 1, h2]
  simp only [h1, h0, low, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, show i < 32 by omega, show i < 64 by omega]
theorem hadd_lane (x y : BitVec 256) {h i : Nat} (hi : i < 4 * h) (hh : h ≤ 2) : lane 32 (hadd h x y) i = lane 32 (if i % 4 < 2 then x else y) (i / 4 * 4 + i % 2 * 2) + lane 32 (if i % 4 < 2 then x else y) (i / 4 * 4 + i % 2 * 2 + 1) := by
  rw [hadd, lane_mk (by decide) _ hi (by omega)]
/-- The two bytes of scales, each spread over eight words of 16 bits. -/
def words (z : Nat → BitVec 8) : BitVec 256 :=
  let a := mk 64 2 fun i => (z i).setWidth 64
  let b := mk 64 4 fun i => lane 64 a (pick [0, 0, 1, 1] i)
  let c := mk 16 16 fun i => lane 16 b (if i % 8 < 4 then i / 8 * 8 else i)
  mk 16 16 fun i => lane 16 c (if i % 8 < 4 then i else i / 8 * 8 + 4)

theorem qkx_a1 (E : Env) (s : State) (hp : s.pc = 0xb6) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0xc1) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 0) i = s.mem (s.r 7 + wide (low (s.r 2) &&& 4) * 8 + 16 + BitVec.ofNat 64 i)) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem qkx_a2 (E : Env) (s : State) (hp : s.pc = 0xc1) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0xd5) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 0) i = lane 8 (mk 16 16 fun j => lane 16 (s.v 0) j >>> (lane 64 (mk 32 1 fun _ => (low (s.r 2) &&& 3) + (low (s.r 2) &&& 3)) 0).toNat) i &&& lane 8 (s.v 8) i) := by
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

theorem qkx_a3 (E : Env) (s : State) (hp : s.pc = 0xd5) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0xe5) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (t.v 0 = maddub (s.v 0) (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))) ∧ (t.v 1 = maddub (s.v 9) (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem qkx_a4 (E : Env) (s : State) (hp : s.pc = 0xe5) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x109) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (t.v 3 = mk 8 32 fun i => lane 8 (words (fun i => s.mem (s.r 7 + s.r 2 * 2 + BitVec.ofNat 64 i))) i &&& lane 8 (s.v 10) i) ∧ (t.v 2 = mk 16 16 fun i => lane 16 (s.v 11) i - lane 16 (mk 16 16 fun i => lane 16 (words (fun i => s.mem (s.r 7 + s.r 2 * 2 + BitVec.ofNat 64 i))) i >>> 4) i) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
    rfl

theorem qkx_a5 (E : Env) (s : State) (hp : s.pc = 0x109) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x125) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (madd 8 (s.v 0) (s.v 3)) 0 + lane 32 (madd 8 (s.v 0) (s.v 3)) 1) + (lane 32 (madd 8 (s.v 0) (s.v 3)) 2 + lane 32 (madd 8 (s.v 0) (s.v 3)) 3) + (lane 32 (madd 8 (s.v 0) (s.v 3)) 4 + lane 32 (madd 8 (s.v 0) (s.v 3)) 5) + (lane 32 (madd 8 (s.v 0) (s.v 3)) 6 + lane 32 (madd 8 (s.v 0) (s.v 3)) 7)) ∧ (lane 32 (t.v 0) 1 = (lane 32 (madd 8 (s.v 1) (s.v 2)) 0 + lane 32 (madd 8 (s.v 1) (s.v 2)) 1) + (lane 32 (madd 8 (s.v 1) (s.v 2)) 2 + lane 32 (madd 8 (s.v 1) (s.v 2)) 3) + (lane 32 (madd 8 (s.v 1) (s.v 2)) 4 + lane 32 (madd 8 (s.v 1) (s.v 2)) 5) + (lane 32 (madd 8 (s.v 1) (s.v 2)) 6 + lane 32 (madd 8 (s.v 1) (s.v 2)) 7)) := by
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

theorem qkx_a6 (E : Env) (s : State) (hp : s.pc = 0x125) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x132) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.mul32 (E.itof (lane 32 (s.v 0) 0)) (lane 32 (s.v 5) 0)) ∧ (lane 32 (t.v 1) 0 = E.itof (lane 32 (s.v 0) 1)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?tt, ?gg, ?pp⟩
  case gg =>
    iterate 3 refine .step rfl ?_
    exact .refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick]

theorem qkx_a6b (E : Env) (s : State) (hp : s.pc = 0x132) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x143) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [5, 6, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (lane 32 (s.v 0) 0) (E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 6) 0))) (ld s.mem (s.r 10) 4))) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem qkx_a7 (E : Env) (s : State) (hp : s.pc = 0x143) : ∃ t, Go (qkx E) s t ∧ (t.pc = if wide (low (wide (low (s.r 2) + 1))) = 8#64 then 0x156 else 0xb6) ∧ (t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧ t.r 2 = wide (low (s.r 2) + 1)) ∧ (∀ q, q ∉ [2, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_a8 (E : Env) (s : State) (hp : s.pc = 0x156) : ∃ t, Go (qkx E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x162 else 0x9a) ∧ (t.r 7 = s.r 7 + 84 ∧ t.r 6 = s.r 6 - 1) ∧ (∀ q, q ∉ [6, 7] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_a9 (E : Env) (s : State) (hp : s.pc = 0x9a) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0xb6) ∧ (t.r 2 = 0) ∧ (∀ q, q ∉ [0, 2] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10, 11], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.htof (ld s.mem (s.r 7 + 80) 2)) ∧ (lane 32 (t.v 6) 0 = E.htof (ld s.mem (s.r 7 + 82) 2)) := by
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

theorem qkx_b0 (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x62) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) := by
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

theorem qkx_b1 (E : Env) (s : State) (hp : s.pc = 0x62) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x70) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 8) i = 3#8) := by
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

theorem qkx_b2 (E : Env) (s : State) (hp : s.pc = 0x70) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x7e) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 9) i = 1#8) := by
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

theorem qkx_b3 (E : Env) (s : State) (hp : s.pc = 0x7e) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x8c) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 16 (t.v 10) i = 15#16) := by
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

theorem qkx_b4 (E : Env) (s : State) (hp : s.pc = 0x8c) : ∃ t, Go (qkx E) s t ∧ (t.pc = if s.r 6 = 0 then 0x162 else 0x9a) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (t.v 11 = 0) := by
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
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem qkx_b5 (E : Env) (s : State) (hp : s.pc = 0x162) : ∃ t, Go (qkx E) s t ∧ (t.pc = 648) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

theorem qkx_e0 (E : Env) (s : State) (hp : s.pc = 0x16e) : ∃ t, Go (qkx E) s t ∧ (t.pc = if s.r 6 = 0 then 0x284 else 0x184) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) ∧ (lane 32 (t.v 8) 0 = 0x77800000#32) := by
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

theorem qkx_e1 (E : Env) (s : State) (hp : s.pc = 0x184) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x186) ∧ (t.r 2 = 0) ∧ (∀ q, q ∉ [2] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_e2 (E : Env) (s : State) (hp : s.pc = 0x186) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x18f) ∧ (t.r 8 = 0 ∧ t.r 9 = 0 ∧ t.r 11 = 0) ∧ (∀ q, q ∉ [8, 9, 11] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i1 (E : Env) (s : State) (hp : s.pc = 0x18f) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x19d) ∧ (t.r 3 = (s.mem (s.r 7 + (wide (low (s.r 11) >>> 4) + s.r 2 * 2))).setWidth 64) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i2 (E : Env) (s : State) (hp : s.pc = 0x19d) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1ab) ∧ (t.r 0 = (s.mem (s.r 7 + (s.r 11 + wide (low (s.r 2) &&& 4) * 8) + 16)).setWidth 64) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i3 (E : Env) (s : State) (hp : s.pc = 0x1ab) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1b7) ∧ (t.r 0 = wide (low (s.r 0) >>> ((wide ((low (s.r 2) &&& 3) + (low (s.r 2) &&& 3))).toNat % 32) &&& 3)) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i4 (E : Env) (s : State) (hp : s.pc = 0x1b7) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1bf) ∧ (t.r 0 = wide (low (s.r 0) * (low (s.r 3) &&& 15))) ∧ (∀ q, q ∉ [0, 1] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i5 (E : Env) (s : State) (hp : s.pc = 0x1bf) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1ca) ∧ (t.r 1 = wide ((s.mem (s.r 12 + s.r 11)).signExtend 32) ∧ t.r 8 = wide (low (s.r 8) + low (s.r 0) * (s.mem (s.r 12 + s.r 11)).signExtend 32)) ∧ (∀ q, q ∉ [0, 1, 8] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i6 (E : Env) (s : State) (hp : s.pc = 0x1ca) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1d3) ∧ (t.r 9 = wide (low (s.r 9) - low (s.r 3) >>> 4 * low (s.r 1))) ∧ (∀ q, q ∉ [3, 9] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_i7 (E : Env) (s : State) (hp : s.pc = 0x1d3) : ∃ t, Go (qkx E) s t ∧ (t.pc = if wide (low (wide (low (s.r 11) + 1))) = 32#64 then 0x1dc else 0x18f) ∧ (t.r 11 = wide (low (s.r 11) + 1)) ∧ (∀ q, q ∉ [11] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_f1 (E : Env) (s : State) (hp : s.pc = 0x1dc) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1e6) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.itof (low (s.r 8)) ∧ lane 32 (t.v 1) 0 = E.itof (low (s.r 9))) := by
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

theorem qkx_g1 (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x1e6) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x1fe) ∧ (low (t.r 0) = ((ld s.mem (s.r 7 + 80) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7 + 80) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7 + 80) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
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

theorem qkx_g0 (E : Env) (s : State) (hp : s.pc = 0x1fe) : ∃ t, Go (qkx E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x20e else 0x205) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_g2 (E : Env) (s : State) (hp : s.pc = 0x205) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x20e) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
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

theorem qkx_g3 (E : Env) (s : State) (hp : s.pc = 0x20e) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x21b) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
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

theorem qkx_g (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x1e6) : ∃ t, Go (qkx E) s t ∧ t.pc = 0x21b ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7 + 80) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := qkx_g1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := qkx_g0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7 + 80) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7 + 80) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [0, 1, 7, 8] → q ∈ [0, 1, 6, 7, 8] := by decide
  by_cases c : ((ld s.mem (s.r 7 + 80) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := qkx_g3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := qkx_g2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := qkx_g3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem qkx_h1 (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x21f) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x237) ∧ (low (t.r 0) = ((ld s.mem (s.r 7 + 82) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32)) ∧ (low (t.r 3) = (ld s.mem (s.r 7 + 82) 2).signExtend 32) ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = E.mul32 ((ld s.mem (s.r 7 + 82) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0x77800000#32) := by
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

theorem qkx_h0 (E : Env) (s : State) (hp : s.pc = 0x237) : ∃ t, Go (qkx E) s t ∧ (t.pc = if (wide (low (s.r 0))).ult 0xf800000#64 = true then 0x247 else 0x23e) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_h2 (E : Env) (s : State) (hp : s.pc = 0x23e) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x247) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 6, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = low (s.r 0) ||| 0x7f800000#32) := by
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

theorem qkx_h3 (E : Env) (s : State) (hp : s.pc = 0x247) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x254) ∧ (∀ q, q ∉ [3] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 5) 0 = lane 32 (s.v 5) 0 ||| (low (s.r 3) &&& 0x80000000#32)) := by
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

theorem qkx_h (E : Env) (s : State) (h11 : lane 32 (s.v 8) 0 = 0x77800000#32) (hp : s.pc = 0x21f) : ∃ t, Go (qkx E) s t ∧ t.pc = 0x254 ∧ (∀ q, q ∉ [0, 3] → t.r q = s.r q) ∧ t.mem = s.mem ∧ (∀ q ∈ [0, 1, 7, 8], t.v q = s.v q) ∧ lane 32 (t.v 5) 0 = soft E (ld s.mem (s.r 7 + 82) 2) := by
  obtain ⟨t0, g0, p0, a1, b1, r1, m1, v1, c1⟩ := qkx_h1 E s h11 hp
  obtain ⟨t1, g0', p1, r0, m0, v0⟩ := qkx_h0 E t0 p0
  have g1 := g0.trans g0'
  rw [← r0] at a1 b1 r1; rw [← m0] at m1; rw [← v0] at v1 c1
  rw [show (wide (low (t0.r 0))).ult 0xf800000#64 = ((ld s.mem (s.r 7 + 82) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 from by rw [← r0, a1]; exact wide_ult ((ld s.mem (s.r 7 + 82) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32) 0xf800000#32] at p1
  have wk : ∀ q, q ∈ [0, 1, 7, 8] → q ∈ [0, 1, 6, 7, 8] := by decide
  by_cases c : ((ld s.mem (s.r 7 + 82) 2 &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 = true
  · obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := qkx_h3 E t1 (by rw [p1, ite_eq_left c])
    refine ⟨t3, g1.trans g3, p3, fun q hq => ?_, m3.trans m1, fun q hq => (v3 q hq).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, b1, c1]; exact soft_eq E _ _ (by rw [ite_eq_left c])
  · obtain ⟨t2, g2, p2, r2, m2, v2, c2⟩ := qkx_h2 E t1 (by rw [p1, ite_eq_right c])
    obtain ⟨t3, g3, p3, r3, m3, v3, c3⟩ := qkx_h3 E t2 p2
    refine ⟨t3, (g1.trans g2).trans g3, p3, fun q hq => ?_, (m3.trans m2).trans m1, fun q hq => ((v3 q hq).trans (v2 q (wk q hq))).trans (v1 q (wk q hq)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; rw [r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
    · rw [c3, r2 3 (by decide), b1, c2, a1]; exact soft_eq E _ _ (by rw [ite_eq_right c])

theorem qkx_f2 (E : Env) (s : State) (hp : s.pc = 0x21b) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x21f) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [1, 7, 8], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0)) := by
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

theorem qkx_f3 (E : Env) (s : State) (hp : s.pc = 0x254) : ∃ t, Go (qkx E) s t ∧ (t.pc = 0x265) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.add32 (lane 32 (s.v 0) 0) (E.mul32 (lane 32 (s.v 1) 0) (lane 32 (s.v 5) 0))) (ld s.mem (s.r 10) 4))) := by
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

theorem qkx_f4 (E : Env) (s : State) (hp : s.pc = 0x265) : ∃ t, Go (qkx E) s t ∧ (t.pc = if wide (low (wide (low (s.r 2) + 1))) = 8#64 then 0x278 else 0x186) ∧ (t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧ t.r 2 = wide (low (s.r 2) + 1)) ∧ (∀ q, q ∉ [2, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_f5 (E : Env) (s : State) (hp : s.pc = 0x278) : ∃ t, Go (qkx E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x284 else 0x184) ∧ (t.r 7 = s.r 7 + 84 ∧ t.r 6 = s.r 6 - 1) ∧ (∀ q, q ∉ [6, 7] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (t.v = s.v) := by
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

theorem qkx_f6 (E : Env) (s : State) (hp : s.pc = 0x284) : ∃ t, Go (qkx E) s t ∧ (t.pc = 648) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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
