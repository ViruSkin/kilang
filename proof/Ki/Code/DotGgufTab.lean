import Ki.Code.Gguf
/-! The loop of `dot` over blocks of a GGUF file, x86-64: the instructions, then what they come to (`dot_gguf_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

def ggx (E : Env) : Code := [
  (0x0, "31c0", fun s => s.set 2 0 0),  -- xor eax,eax
  (0x2, "83fa02", fun s => s.cmp 3 (wide (low (s.r 2))) 0x2),  -- cmp edx,0x2
  (0x5, "7505", fun s => s.jump 2 12 fun a b => a != b),  -- jne 0xc
  (0x7, "b808080808", fun s => s.keep 5 0 0x8080808),  -- mov eax,0x8080808
  (0xc, "66440f6ec8", fun s => s.sse 5 9 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm9,eax
  (0x11, "66450f70c900", fun s => s.sse 6 9 (mk 32 4 fun i => lane 32 (s.v 9) (pick [0, 0, 0, 0] i))),  -- pshufd xmm9,xmm9,0x0
  (0x17, "8b0425fcff7f00", fun s => s.keep 7 0 (wide (ld s.mem (0x7ffffc) 4))),  -- mov eax,DWORD PTR ds:0x7ffffc
  (0x1e, "85c0", fun s => s.cmp 2 (wide (low (s.r 0))) 0),  -- test eax,eax
  (0x20, "7556", fun s => s.jump 2 120 fun a b => a != b),  -- jne 0x78
  (0x22, "4989c9", fun s => s.keep 3 9 (s.r 1)),  -- mov r9,rcx
  (0x25, "4989d3", fun s => s.keep 3 11 (s.r 2)),  -- mov r11,rdx
  (0x28, "41b801000000", fun s => s.keep 6 8 0x1),  -- mov r8d,0x1
  (0x2e, "b801000000", fun s => s.keep 5 0 0x1),  -- mov eax,0x1
  (0x33, "0fa2", fun s => s.cpuid E 2),  -- cpuid
  (0x35, "81e100000018", fun s => s.set 6 1 (wide (low (s.r 1) &&& 0x18000000))),  -- and ecx,0x18000000
  (0x3b, "81f900000018", fun s => s.cmp 6 (wide (low (s.r 1))) 0x18000000),  -- cmp ecx,0x18000000
  (0x41, "7524", fun s => s.jump 2 103 fun a b => a != b),  -- jne 0x67
  (0x43, "31c9", fun s => s.set 2 1 0),  -- xor ecx,ecx
  (0x45, "0f01d0", fun s => s.xgetbv E 3),  -- xgetbv
  (0x48, "83e006", fun s => s.set 3 0 (wide (low (s.r 0) &&& 0x6))),  -- and eax,0x6
  (0x4b, "83f806", fun s => s.cmp 3 (wide (low (s.r 0))) 0x6),  -- cmp eax,0x6
  (0x4e, "7517", fun s => s.jump 2 103 fun a b => a != b),  -- jne 0x67
  (0x50, "b807000000", fun s => s.keep 5 0 0x7),  -- mov eax,0x7
  (0x55, "31c9", fun s => s.set 2 1 0),  -- xor ecx,ecx
  (0x57, "0fa2", fun s => s.cpuid E 2),  -- cpuid
  (0x59, "f7c320000000", fun s => s.cmp 6 (wide (low (s.r 3) &&& 0x20)) 0),  -- test ebx,0x20
  (0x5f, "7406", fun s => s.jump 2 103 fun a b => a == b),  -- je 0x67
  (0x61, "41b802000000", fun s => s.keep 6 8 0x2),  -- mov r8d,0x2
  (0x67, "44890425fcff7f00", fun s => s.store4 8 (0x7ffffc) (low (s.r 8))),  -- mov DWORD PTR ds:0x7ffffc,r8d
  (0x6f, "4489c0", fun s => s.keep 3 0 (wide (low (s.r 8)))),  -- mov eax,r8d
  (0x72, "4c89c9", fun s => s.keep 3 1 (s.r 9)),  -- mov rcx,r9
  (0x75, "4c89da", fun s => s.keep 3 2 (s.r 11)),  -- mov rdx,r11
  (0x78, "83f802", fun s => s.cmp 3 (wide (low (s.r 0))) 0x2),  -- cmp eax,0x2
  (0x7b, "0f85e4010000", fun s => s.jump 6 613 fun a b => a != b),  -- jne 0x265
  (0x81, "c5c057ff", fun s => s.vec 4 7 0),  -- vxorps xmm7,xmm7,xmm7
  (0x85, "b80f0f0f0f", fun s => s.keep 5 0 0xf0f0f0f),  -- mov eax,0xf0f0f0f
  (0x8a, "c5796ec0", fun s => s.vec 4 8 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm8,eax
  (0x8e, "c4427d58c0", fun s => s.vec 5 8 (mk 32 8 fun _ => lane 32 (s.v 8) 0)),  -- vpbroadcastd ymm8,xmm8
  (0x93, "b801000100", fun s => s.keep 5 0 0x10001),  -- mov eax,0x10001
  (0x98, "c5796ed0", fun s => s.vec 4 10 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm10,eax
  (0x9c, "c4427d58d2", fun s => s.vec 5 10 (mk 32 8 fun _ => lane 32 (s.v 10) 0)),  -- vpbroadcastd ymm10,xmm10
  (0xa1, "c4427d78c9", fun s => s.vec 5 9 (mk 8 32 fun _ => lane 8 (s.v 9) 0)),  -- vpbroadcastb ymm9,xmm9
  (0xa6, "c4412574db", fun s => s.vec 5 11 (mk 8 32 fun _ => 255#8)),  -- vpcmpeqb ymm11,ymm11,ymm11
  (0xab, "c4427d1cdb", fun s => s.vec 5 11 (mk 8 32 fun i => if (lane 8 (s.v 11) i).msb then - lane 8 (s.v 11) i else lane 8 (s.v 11) i)),  -- vpabsb ymm11,ymm11
  (0xb0, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0xb3, "0f84a0010000", fun s => s.jump 6 601 fun a b => a == b),  -- je 0x259
  (0xb9, "83fa08", fun s => s.cmp 3 (wide (low (s.r 2))) 0x8),  -- cmp edx,0x8
  (0xbc, "0f8482000000", fun s => s.jump 6 324 fun a b => a == b),  -- je 0x144
  (0xc2, "83fa03", fun s => s.cmp 3 (wide (low (s.r 2))) 0x3),  -- cmp edx,0x3
  (0xc5, "0f84e9000000", fun s => s.jump 6 436 fun a b => a == b),  -- je 0x1b4
  (0xcb, "c5fa6f4702", fun s => s.vec 5 0 (mk 8 16 fun i => s.mem (s.r 7 + 0x2 + BitVec.ofNat 64 i))),  -- vmovdqu xmm0,XMMWORD PTR [rdi+0x2]
  (0xd0, "c5f171d004", fun s => s.vec 5 1 (mk 16 8 fun i => lane 16 (s.v 0) i >>> 4)),  -- vpsrlw xmm1,xmm0,0x4
  (0xd5, "c4e37d38c101", fun s => s.vec 6 0 (mk 8 32 fun i => if i < 16 then lane 8 (s.v 0) i else lane 8 (s.v 1) (i - 16))),  -- vinserti128 ymm0,ymm0,xmm1,0x1
  (0xdb, "c4c17ddbc0", fun s => s.vec 5 0 (mk 8 32 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- vpand ymm0,ymm0,ymm8
  (0xe0, "c4c17e6f0c24", fun s => s.vec 6 1 (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- vmovdqu ymm1,YMMWORD PTR [r12]
  (0xe6, "c4e27d04c1", fun s => s.vec 5 0 (maddub (s.v 0) (s.v 1))),  -- vpmaddubsw ymm0,ymm0,ymm1
  (0xeb, "c4e23504c9", fun s => s.vec 5 1 (maddub (s.v 9) (s.v 1))),  -- vpmaddubsw ymm1,ymm9,ymm1
  (0xf0, "c5fdf9c1", fun s => s.vec 4 0 (mk 16 16 fun i => lane 16 (s.v 0) i - lane 16 (s.v 1) i)),  -- vpsubw ymm0,ymm0,ymm1
  (0xf4, "c4c17df5c2", fun s => s.vec 5 0 (madd 8 (s.v 0) (s.v 10))),  -- vpmaddwd ymm0,ymm0,ymm10
  (0xf9, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0xff, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x103, "c5f970c84e", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [2, 3, 0, 1] i))),  -- vpshufd xmm1,xmm0,0x4e
  (0x108, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x10c, "c5f970c8b1", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 3, 2] i))),  -- vpshufd xmm1,xmm0,0xb1
  (0x111, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x115, "c5f96e2f", fun s => s.vec 4 5 (mk 32 1 fun _ => ld s.mem (s.r 7) 4)),  -- vmovd xmm5,DWORD PTR [rdi]
  (0x119, "c4e27913ed", fun s => s.vec 5 5 (mk 32 4 fun i => E.htof (lane 16 (s.v 5) i))),  -- vcvtph2ps xmm5,xmm5
  (0x11e, "c4c152592a", fun s => s.vec 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 5) i)),  -- vmulss xmm5,xmm5,DWORD PTR [r10]
  (0x123, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0x127, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0x12b, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0x12f, "4801cf", fun s => s.set 3 7 (s.r 7 + s.r 1)),  -- add rdi,rcx
  (0x132, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x136, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x13a, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x13d, "758c", fun s => s.jump 2 203 fun a b => a != b),  -- jne 0xcb
  (0x13f, "e915010000", fun s => { s with pc := 601 }),  -- jmp 0x259
  (0x144, "c4e27d204702", fun s => s.vec 6 0 (mk 16 16 fun i => (s.mem (s.r 7 + 0x2 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm0,XMMWORD PTR [rdi+0x2]
  (0x14a, "c4c27d200c24", fun s => s.vec 6 1 (mk 16 16 fun i => (s.mem (s.r 12 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm1,XMMWORD PTR [r12]
  (0x150, "c5fdf5c1", fun s => s.vec 4 0 (madd 8 (s.v 0) (s.v 1))),  -- vpmaddwd ymm0,ymm0,ymm1
  (0x154, "c4e27d204f12", fun s => s.vec 6 1 (mk 16 16 fun i => (s.mem (s.r 7 + 0x12 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm1,XMMWORD PTR [rdi+0x12]
  (0x15a, "c4c27d20542410", fun s => s.vec 7 2 (mk 16 16 fun i => (s.mem (s.r 12 + 0x10 + BitVec.ofNat 64 i)).signExtend 16)),  -- vpmovsxbw ymm2,XMMWORD PTR [r12+0x10]
  (0x161, "c5f5f5ca", fun s => s.vec 4 1 (madd 8 (s.v 1) (s.v 2))),  -- vpmaddwd ymm1,ymm1,ymm2
  (0x165, "c5fdfec1", fun s => s.vec 4 0 (addd 8 (s.v 0) (s.v 1))),  -- vpaddd ymm0,ymm0,ymm1
  (0x169, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0x16f, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x173, "c5f970c84e", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [2, 3, 0, 1] i))),  -- vpshufd xmm1,xmm0,0x4e
  (0x178, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x17c, "c5f970c8b1", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 3, 2] i))),  -- vpshufd xmm1,xmm0,0xb1
  (0x181, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x185, "c5f96e2f", fun s => s.vec 4 5 (mk 32 1 fun _ => ld s.mem (s.r 7) 4)),  -- vmovd xmm5,DWORD PTR [rdi]
  (0x189, "c4e27913ed", fun s => s.vec 5 5 (mk 32 4 fun i => E.htof (lane 16 (s.v 5) i))),  -- vcvtph2ps xmm5,xmm5
  (0x18e, "c4c152592a", fun s => s.vec 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 5) i)),  -- vmulss xmm5,xmm5,DWORD PTR [r10]
  (0x193, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0x197, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0x19b, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0x19f, "4801cf", fun s => s.set 3 7 (s.r 7 + s.r 1)),  -- add rdi,rcx
  (0x1a2, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x1a6, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x1aa, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x1ad, "7595", fun s => s.jump 2 324 fun a b => a != b),  -- jne 0x144
  (0x1af, "e9a5000000", fun s => { s with pc := 601 }),  -- jmp 0x259
  (0x1b4, "c5fa6f4704", fun s => s.vec 5 0 (mk 8 16 fun i => s.mem (s.r 7 + 0x4 + BitVec.ofNat 64 i))),  -- vmovdqu xmm0,XMMWORD PTR [rdi+0x4]
  (0x1b9, "c5f171d004", fun s => s.vec 5 1 (mk 16 8 fun i => lane 16 (s.v 0) i >>> 4)),  -- vpsrlw xmm1,xmm0,0x4
  (0x1be, "c4e37d38c101", fun s => s.vec 6 0 (mk 8 32 fun i => if i < 16 then lane 8 (s.v 0) i else lane 8 (s.v 1) (i - 16))),  -- vinserti128 ymm0,ymm0,xmm1,0x1
  (0x1c4, "c4c17ddbc0", fun s => s.vec 5 0 (mk 8 32 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- vpand ymm0,ymm0,ymm8
  (0x1c9, "c4c17e6f0c24", fun s => s.vec 6 1 (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- vmovdqu ymm1,YMMWORD PTR [r12]
  (0x1cf, "c4e27d04c1", fun s => s.vec 5 0 (maddub (s.v 0) (s.v 1))),  -- vpmaddubsw ymm0,ymm0,ymm1
  (0x1d4, "c4e22504d9", fun s => s.vec 5 3 (maddub (s.v 11) (s.v 1))),  -- vpmaddubsw ymm3,ymm11,ymm1
  (0x1d9, "c4c165f5da", fun s => s.vec 5 3 (madd 8 (s.v 3) (s.v 10))),  -- vpmaddwd ymm3,ymm3,ymm10
  (0x1de, "c4c17df5c2", fun s => s.vec 5 0 (madd 8 (s.v 0) (s.v 10))),  -- vpmaddwd ymm0,ymm0,ymm10
  (0x1e3, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0x1e9, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x1ed, "c5f970c84e", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [2, 3, 0, 1] i))),  -- vpshufd xmm1,xmm0,0x4e
  (0x1f2, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x1f6, "c5f970c8b1", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 3, 2] i))),  -- vpshufd xmm1,xmm0,0xb1
  (0x1fb, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0x1ff, "c4e37d39d901", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 3) (i + 4))),  -- vextracti128 xmm1,ymm3,0x1
  (0x205, "c5e1fed9", fun s => s.vec 4 3 (addd 4 (s.v 3) (s.v 1))),  -- vpaddd xmm3,xmm3,xmm1
  (0x209, "c5f970cb4e", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 3) (pick [2, 3, 0, 1] i))),  -- vpshufd xmm1,xmm3,0x4e
  (0x20e, "c5e1fed9", fun s => s.vec 4 3 (addd 4 (s.v 3) (s.v 1))),  -- vpaddd xmm3,xmm3,xmm1
  (0x212, "c5f970cbb1", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 3) (pick [1, 0, 3, 2] i))),  -- vpshufd xmm1,xmm3,0xb1
  (0x217, "c5e1fed9", fun s => s.vec 4 3 (addd 4 (s.v 3) (s.v 1))),  -- vpaddd xmm3,xmm3,xmm1
  (0x21b, "c5f96e2f", fun s => s.vec 4 5 (mk 32 1 fun _ => ld s.mem (s.r 7) 4)),  -- vmovd xmm5,DWORD PTR [rdi]
  (0x21f, "c4e27913ed", fun s => s.vec 5 5 (mk 32 4 fun i => E.htof (lane 16 (s.v 5) i))),  -- vcvtph2ps xmm5,xmm5
  (0x224, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0x228, "c5f85bdb", fun s => s.vec 4 3 (mk 32 4 fun i => E.itof (lane 32 (s.v 3) i))),  -- vcvtdq2ps xmm3,xmm3
  (0x22c, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0x230, "c5fa16f5", fun s => s.vec 4 6 (mk 32 4 fun i => lane 32 (s.v 5) (i / 2 * 2 + 1))),  -- vmovshdup xmm6,xmm5
  (0x234, "c5ca59db", fun s => s.vec 4 3 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 6) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 6) i)),  -- vmulss xmm3,xmm6,xmm3
  (0x238, "c5fa58c3", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 0) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 0) i)),  -- vaddss xmm0,xmm0,xmm3
  (0x23c, "c4c17a5902", fun s => s.vec 5 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,DWORD PTR [r10]
  (0x241, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0x245, "4801cf", fun s => s.set 3 7 (s.r 7 + s.r 1)),  -- add rdi,rcx
  (0x248, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x24c, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x250, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x253, "0f855bffffff", fun s => s.jump 6 436 fun a b => a != b),  -- jne 0x1b4
  (0x259, "c5f97ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0))),  -- vmovd eax,xmm7
  (0x25d, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0x260, "e9f0010000", fun s => { s with pc := 1109 }),  -- jmp 0x455
  (0x265, "0f57ff", fun s => s.sse 3 7 0),  -- xorps xmm7,xmm7
  (0x268, "b80f0f0f0f", fun s => s.keep 5 0 0xf0f0f0f),  -- mov eax,0xf0f0f0f
  (0x26d, "66440f6ec0", fun s => s.sse 5 8 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm8,eax
  (0x272, "66450f70c000", fun s => s.sse 6 8 (mk 32 4 fun i => lane 32 (s.v 8) (pick [0, 0, 0, 0] i))),  -- pshufd xmm8,xmm8,0x0
  (0x278, "b800008077", fun s => s.keep 5 0 0x77800000),  -- mov eax,0x77800000
  (0x27d, "66440f6ed8", fun s => s.sse 5 11 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm11,eax
  (0x282, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x285, "0f84c6010000", fun s => s.jump 6 1105 fun a b => a == b),  -- je 0x451
  (0x28b, "0fb707", fun s => s.keep 3 0 ((ld s.mem (s.r 7) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi]
  (0x28e, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x291, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x296, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x299, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x29d, "f3410f59eb", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 11) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm11
  (0x2a2, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x2a7, "7209", fun s => s.jump 2 690 fun a b => a.ult b),  -- jb 0x2b2
  (0x2a9, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x2ae, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x2b2, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x2b8, "660f6ef3", fun s => s.sse 4 6 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm6,ebx
  (0x2bc, "0f56ee", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 6) i)),  -- orps xmm5,xmm6
  (0x2bf, "83fa08", fun s => s.cmp 3 (wide (low (s.r 2))) 0x8),  -- cmp edx,0x8
  (0x2c2, "7427", fun s => s.jump 2 747 fun a b => a == b),  -- je 0x2eb
  (0x2c4, "f30f6f440ff0", fun s => s.sse 6 0 (mk 8 16 fun i => s.mem (s.r 7 + s.r 1 + 0xfffffffffffffff0 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [rdi+rcx*1-0x10]
  (0x2ca, "66440f6fd0", fun s => s.sse 5 10 (s.v 0)),  -- movdqa xmm10,xmm0
  (0x2cf, "66410f71d204", fun s => s.sse 6 10 (mk 16 8 fun i => lane 16 (s.v 10) i >>> 4)),  -- psrlw xmm10,0x4
  (0x2d5, "66450fdbd0", fun s => s.sse 5 10 (mk 8 16 fun i => lane 8 (s.v 10) i &&& lane 8 (s.v 8) i)),  -- pand xmm10,xmm8
  (0x2da, "66450ff8d1", fun s => s.sse 5 10 (mk 8 16 fun i => lane 8 (s.v 10) i - lane 8 (s.v 9) i)),  -- psubb xmm10,xmm9
  (0x2df, "66410fdbc0", fun s => s.sse 5 0 (mk 8 16 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- pand xmm0,xmm8
  (0x2e4, "66410ff8c1", fun s => s.sse 5 0 (mk 8 16 fun i => lane 8 (s.v 0) i - lane 8 (s.v 9) i)),  -- psubb xmm0,xmm9
  (0x2e9, "eb0b", fun s => { s with pc := 758 }),  -- jmp 0x2f6
  (0x2eb, "f30f6f4702", fun s => s.sse 5 0 (mk 8 16 fun i => s.mem (s.r 7 + 0x2 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [rdi+0x2]
  (0x2f0, "f3440f6f5712", fun s => s.sse 6 10 (mk 8 16 fun i => s.mem (s.r 7 + 0x12 + BitVec.ofNat 64 i))),  -- movdqu xmm10,XMMWORD PTR [rdi+0x12]
  (0x2f6, "f3410f6f0c24", fun s => s.sse 6 1 (mk 8 16 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12]
  (0x2fc, "660f6fd8", fun s => s.sse 4 3 (s.v 0)),  -- movdqa xmm3,xmm0
  (0x300, "660f60db", fun s => s.sse 4 3 (mk 8 16 fun i => lane 8 (s.v 3) (i / 2))),  -- punpcklbw xmm3,xmm3
  (0x304, "660f71e308", fun s => s.sse 5 3 (mk 16 8 fun i => (lane 16 (s.v 3) i).sshiftRight 8)),  -- psraw xmm3,0x8
  (0x309, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0x30d, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0x311, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0x316, "660ff5dc", fun s => s.sse 4 3 (madd 4 (s.v 3) (s.v 4))),  -- pmaddwd xmm3,xmm4
  (0x31a, "660f68c0", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) (8 + i / 2))),  -- punpckhbw xmm0,xmm0
  (0x31e, "660f71e008", fun s => s.sse 5 0 (mk 16 8 fun i => (lane 16 (s.v 0) i).sshiftRight 8)),  -- psraw xmm0,0x8
  (0x323, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x327, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x32c, "660ff5c1", fun s => s.sse 4 0 (madd 4 (s.v 0) (s.v 1))),  -- pmaddwd xmm0,xmm1
  (0x330, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x334, "f3410f6f4c2410", fun s => s.sse 7 1 (mk 8 16 fun i => s.mem (s.r 12 + 0x10 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12+0x10]
  (0x33b, "66410f6fd2", fun s => s.sse 5 2 (s.v 10)),  -- movdqa xmm2,xmm10
  (0x340, "660f60d2", fun s => s.sse 4 2 (mk 8 16 fun i => lane 8 (s.v 2) (i / 2))),  -- punpcklbw xmm2,xmm2
  (0x344, "660f71e208", fun s => s.sse 5 2 (mk 16 8 fun i => (lane 16 (s.v 2) i).sshiftRight 8)),  -- psraw xmm2,0x8
  (0x349, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0x34d, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0x351, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0x356, "660ff5d4", fun s => s.sse 4 2 (madd 4 (s.v 2) (s.v 4))),  -- pmaddwd xmm2,xmm4
  (0x35a, "660ffeda", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 2))),  -- paddd xmm3,xmm2
  (0x35e, "66450f68d2", fun s => s.sse 5 10 (mk 8 16 fun i => lane 8 (s.v 10) (8 + i / 2))),  -- punpckhbw xmm10,xmm10
  (0x363, "66410f71e208", fun s => s.sse 6 10 (mk 16 8 fun i => (lane 16 (s.v 10) i).sshiftRight 8)),  -- psraw xmm10,0x8
  (0x369, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x36d, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x372, "66440ff5d1", fun s => s.sse 5 10 (madd 4 (s.v 10) (s.v 1))),  -- pmaddwd xmm10,xmm1
  (0x377, "66410ffeda", fun s => s.sse 5 3 (addd 4 (s.v 3) (s.v 10))),  -- paddd xmm3,xmm10
  (0x37c, "660f70c34e", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [2, 3, 0, 1] i))),  -- pshufd xmm0,xmm3,0x4e
  (0x381, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x385, "660f70c3b1", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [1, 0, 3, 2] i))),  -- pshufd xmm0,xmm3,0xb1
  (0x38a, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x38e, "0f5bdb", fun s => s.sse 3 3 (mk 32 4 fun i => E.itof (lane 32 (s.v 3) i))),  -- cvtdq2ps xmm3,xmm3
  (0x391, "f3410f1032", fun s => s.sse 5 6 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- movss xmm6,DWORD PTR [r10]
  (0x396, "83fa03", fun s => s.cmp 3 (wide (low (s.r 2))) 0x3),  -- cmp edx,0x3
  (0x399, "741f", fun s => s.jump 2 954 fun a b => a == b),  -- je 0x3ba
  (0x39b, "f30f59ee", fun s => s.sse 4 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm6
  (0x39f, "f30f59dd", fun s => s.sse 4 3 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 3) i)),  -- mulss xmm3,xmm5
  (0x3a3, "f30f58fb", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm3
  (0x3a7, "4801cf", fun s => s.set 3 7 (s.r 7 + s.r 1)),  -- add rdi,rcx
  (0x3aa, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x3ae, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x3b2, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x3b5, "e9c8feffff", fun s => { s with pc := 642 }),  -- jmp 0x282
  (0x3ba, "f30f59dd", fun s => s.sse 4 3 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 3) i)),  -- mulss xmm3,xmm5
  (0x3be, "b880808080", fun s => s.keep 5 0 0x80808080),  -- mov eax,0x80808080
  (0x3c3, "660f6ee0", fun s => s.sse 4 4 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm4,eax
  (0x3c7, "660f70e400", fun s => s.sse 5 4 (mk 32 4 fun i => lane 32 (s.v 4) (pick [0, 0, 0, 0] i))),  -- pshufd xmm4,xmm4,0x0
  (0x3cc, "660fefd2", fun s => s.sse 4 2 0),  -- pxor xmm2,xmm2
  (0x3d0, "f3410f6f0424", fun s => s.sse 6 0 (mk 8 16 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [r12]
  (0x3d6, "f3410f6f4c2410", fun s => s.sse 7 1 (mk 8 16 fun i => s.mem (s.r 12 + 0x10 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12+0x10]
  (0x3dd, "660fefc4", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) i ^^^ lane 8 (s.v 4) i)),  -- pxor xmm0,xmm4
  (0x3e1, "660fefcc", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) i ^^^ lane 8 (s.v 4) i)),  -- pxor xmm1,xmm4
  (0x3e5, "660ff6c2", fun s => s.sse 4 0 (psad (s.v 0) (s.v 2))),  -- psadbw xmm0,xmm2
  (0x3e9, "660ff6ca", fun s => s.sse 4 1 (psad (s.v 1) (s.v 2))),  -- psadbw xmm1,xmm2
  (0x3ed, "660ffec1", fun s => s.sse 4 0 (addd 4 (s.v 0) (s.v 1))),  -- paddd xmm0,xmm1
  (0x3f1, "660f70c84e", fun s => s.sse 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [2, 3, 0, 1] i))),  -- pshufd xmm1,xmm0,0x4e
  (0x3f6, "660ffec1", fun s => s.sse 4 0 (addd 4 (s.v 0) (s.v 1))),  -- paddd xmm0,xmm1
  (0x3fa, "660f7ec0", fun s => s.keep 4 0 (wide (lane 32 (s.v 0) 0))),  -- movd eax,xmm0
  (0x3fe, "2d00100000", fun s => s.set 5 0 (wide (low (s.r 0) - 0x1000))),  -- sub eax,0x1000
  (0x403, "f30f2ac0", fun s => s.sse 4 0 (mk 32 4 fun i => if i = 0 then E.itof (low (s.r 0)) else lane 32 (s.v 0) i)),  -- cvtsi2ss xmm0,eax
  (0x407, "0fb74702", fun s => s.keep 4 0 ((ld s.mem (s.r 7 + 0x2) 2).setWidth 64)),  -- movzx eax,WORD PTR [rdi+0x2]
  (0x40b, "0fbfd8", fun s => s.keep 3 3 (wide (((s.r 0).setWidth 16).signExtend 32))),  -- movsx ebx,ax
  (0x40e, "25ff7f0000", fun s => s.set 5 0 (wide (low (s.r 0) &&& 0x7fff))),  -- and eax,0x7fff
  (0x413, "c1e00d", fun s => s.set 3 0 (wide (low (s.r 0) <<< 13))),  -- shl eax,0xd
  (0x416, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x41a, "f3410f59eb", fun s => s.sse 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 11) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm11
  (0x41f, "3d0000800f", fun s => s.cmp 5 (wide (low (s.r 0))) 0xf800000),  -- cmp eax,0xf800000
  (0x424, "7209", fun s => s.jump 2 1071 fun a b => a.ult b),  -- jb 0x42f
  (0x426, "0d0000807f", fun s => s.set 5 0 (wide (low (s.r 0) ||| 0x7f800000))),  -- or eax,0x7f800000
  (0x42b, "660f6ee8", fun s => s.sse 4 5 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm5,eax
  (0x42f, "81e300000080", fun s => s.set 6 3 (wide (low (s.r 3) &&& 0x80000000))),  -- and ebx,0x80000000
  (0x435, "660f6ee3", fun s => s.sse 4 4 (mk 32 1 fun _ => low (s.r 3))),  -- movd xmm4,ebx
  (0x439, "0f56ec", fun s => s.sse 3 5 (mk 32 4 fun i => lane 32 (s.v 5) i ||| lane 32 (s.v 4) i)),  -- orps xmm5,xmm4
  (0x43c, "f30f59e8", fun s => s.sse 4 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm0
  (0x440, "f30f58dd", fun s => s.sse 4 3 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 3) i)),  -- addss xmm3,xmm5
  (0x444, "f30f59de", fun s => s.sse 4 3 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 3) 0) (lane 32 (s.v 6) 0) else lane 32 (s.v 3) i)),  -- mulss xmm3,xmm6
  (0x448, "f30f58fb", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm3
  (0x44c, "e956ffffff", fun s => { s with pc := 935 }),  -- jmp 0x3a7
  (0x451, "660f7ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- movd eax,xmm7

theorem ggx_bytes (E : Env) : (ggx E).fits 0 1109 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-gguf")).map (·.code)) = some (ggx E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-gguf")).map (·.code)) = some (ggx Env.any).bytes)

theorem ggx_p0 (E : Env) (s : State) (hp : s.pc = 0x17) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x22 ∨ t.pc = 0x78) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) := by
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

theorem ggx_p1 (E : Env) (s : State) (hp : s.pc = 0x22) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x43 ∨ t.pc = 0x67) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 9 = s.r 1) ∧ (t.r 11 = s.r 2) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) := by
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

theorem ggx_p2 (E : Env) (s : State) (hp : s.pc = 0x43) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x50 ∨ t.pc = 0x67) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem ggx_p3 (E : Env) (s : State) (hp : s.pc = 0x50) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x61 ∨ t.pc = 0x67) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem ggx_p4 (E : Env) (s : State) (hp : s.pc = 0x61) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x67) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem ggx_p5 (E : Env) (s : State) (hp : s.pc = 0x67) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x78) ∧ (t.v = s.v) ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ (t.r 1 = s.r 9) ∧ (t.r 2 = s.r 11) ∧ (∀ q, q ∉ [0, 1, 2] → t.r q = s.r q) := by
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

theorem ggx_p6 (E : Env) (s : State) (hp : s.pc = 0x78) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x81 ∨ t.pc = 0x265) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r = s.r) := by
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
theorem ggx_begins (E : Env) (s : State) (hp : s.pc = 0x17) : ∃ t, Go (ggx E) s t ∧ (t.pc = 0x81 ∨ t.pc = 0x265) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := by
  have last : ∀ t, Go (ggx E) s t → t.pc = 0x78 → t.v = s.v → (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) → (∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q) →
      ∃ t, Go (ggx E) s t ∧ (t.pc = 0x81 ∨ t.pc = 0x265) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun t g h v m r => by
    obtain ⟨u, g', a, b, c, d⟩ := ggx_p6 E t h
    exact ⟨u, g.trans g', a, b.trans v, by rw [c]; exact m, by rw [d]; exact r⟩
  have mid : ∀ t, Go (ggx E) s t → t.pc = 0x67 → t.v = s.v → t.mem = s.mem → t.r 9 = s.r 1 → t.r 11 = s.r 2 → (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) →
      ∃ t, Go (ggx E) s t ∧ (t.pc = 0x81 ∨ t.pc = 0x265) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun t g h v m r9 r11 r => by
    obtain ⟨u, g', a, b, c, d, e, f⟩ := ggx_p5 E t h
    refine last u (g.trans g') a (b.trans v) (by rw [← m]; exact c) fun q hq => ?_
    by_cases h1 : q = 1
    · subst h1; rw [d, r9]
    · by_cases h2 : q = 2
      · subst h2; rw [e, r11]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [f q (by simp [hq, h1, h2]), r q (by simp [hq, h1, h2])]
  obtain ⟨t0, g0, c0, v0, m0, r0⟩ := ggx_p0 E s hp
  rcases c0 with c0 | c0
  · obtain ⟨t1, g1, c1, v1, m1, a1, b1, r1⟩ := ggx_p1 E t0 c0
    have g1 := g0.trans g1; have v1 := v1.trans v0; have m1 := m1.trans m0
    have a1 := a1.trans (r0 1 (by decide)); have b1 := b1.trans (r0 2 (by decide))
    have r1 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t1.r q = s.r q := fun q hq => (r1 q hq).trans (r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq]))
    have go : ∀ {t u : State}, t.r 9 = s.r 1 → t.r 11 = s.r 2 → (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) → (∀ q, q ∉ [0, 1, 2, 3, 8] → u.r q = t.r q) → u.r 9 = s.r 1 ∧ u.r 11 = s.r 2 ∧ ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → u.r q = s.r q := fun a b r h =>
      ⟨(h 9 (by decide)).trans a, (h 11 (by decide)).trans b, fun q hq => (h q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])).trans (r q hq)⟩
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, v2, m2, r2⟩ := ggx_p2 E t1 c1
      have g2 := g1.trans g2; have v2 := v2.trans v1; have m2 := m2.trans m1; obtain ⟨a2, b2, r2⟩ := go a1 b1 r1 r2
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, v3, m3, r3⟩ := ggx_p3 E t2 c2
        have g3 := g2.trans g3; have v3 := v3.trans v2; have m3 := m3.trans m2; obtain ⟨a3, b3, r3⟩ := go a2 b2 r2 r3
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, v4, m4, r4⟩ := ggx_p4 E t3 c3
          obtain ⟨a4, b4, r4⟩ := go a3 b3 r3 r4
          exact mid t4 (g3.trans g4) c4 (v4.trans v3) (m4.trans m3) a4 b4 r4
        · exact mid t3 g3 c3 v3 m3 a3 b3 r3
      · exact mid t2 g2 c2 v2 m2 a2 b2 r2
    · exact mid t1 g1 c1 v1 m1 a1 b1 r1
  · exact last t0 g0 c0 v0 (fun x _ => by rw [m0]) fun q hq => r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])

end Ki.Vec
