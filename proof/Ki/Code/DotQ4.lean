import Ki.Code.Blocks
/-! The loop of `dot` over blocks of 4 bits, x86-64: the instructions, then what they come to (`dot_q4_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def q4x (E : Env) : Code := [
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
  (0x64, "0f85b2000000", fun s => s.jump 6 284 fun a b => a != b),  -- jne 0x11c
  (0x6a, "c5c057ff", fun s => s.vec 4 7 0),  -- vxorps xmm7,xmm7,xmm7
  (0x6e, "b80f0f0f0f", fun s => s.keep 5 0 0xf0f0f0f),  -- mov eax,0xf0f0f0f
  (0x73, "c5796ec0", fun s => s.vec 4 8 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm8,eax
  (0x77, "c4427d58c0", fun s => s.vec 5 8 (mk 32 8 fun _ => lane 32 (s.v 8) 0)),  -- vpbroadcastd ymm8,xmm8
  (0x7c, "b801000100", fun s => s.keep 5 0 0x10001),  -- mov eax,0x10001
  (0x81, "c5796ed0", fun s => s.vec 4 10 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm10,eax
  (0x85, "c4427d58d2", fun s => s.vec 5 10 (mk 32 8 fun _ => lane 32 (s.v 10) 0)),  -- vpbroadcastd ymm10,xmm10
  (0x8a, "b808080808", fun s => s.keep 5 0 0x8080808),  -- mov eax,0x8080808
  (0x8f, "c5796ec8", fun s => s.vec 4 9 (mk 32 1 fun _ => low (s.r 0))),  -- vmovd xmm9,eax
  (0x93, "c4427d58c9", fun s => s.vec 5 9 (mk 32 8 fun _ => lane 32 (s.v 9) 0)),  -- vpbroadcastd ymm9,xmm9
  (0x98, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x9b, "7473", fun s => s.jump 2 272 fun a b => a == b),  -- je 0x110
  (0x9d, "c5fa6f07", fun s => s.vec 4 0 (mk 8 16 fun i => s.mem (s.r 7 + BitVec.ofNat 64 i))),  -- vmovdqu xmm0,XMMWORD PTR [rdi]
  (0xa1, "c5f171d004", fun s => s.vec 5 1 (mk 16 8 fun i => lane 16 (s.v 0) i >>> 4)),  -- vpsrlw xmm1,xmm0,0x4
  (0xa6, "c4e37d38c101", fun s => s.vec 6 0 (mk 8 32 fun i => if i < 16 then lane 8 (s.v 0) i else lane 8 (s.v 1) (i - 16))),  -- vinserti128 ymm0,ymm0,xmm1,0x1
  (0xac, "c4c17ddbc0", fun s => s.vec 5 0 (mk 8 32 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- vpand ymm0,ymm0,ymm8
  (0xb1, "c4c17e6f0c24", fun s => s.vec 6 1 (mk 8 32 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- vmovdqu ymm1,YMMWORD PTR [r12]
  (0xb7, "c4e27d04c1", fun s => s.vec 5 0 (maddub (s.v 0) (s.v 1))),  -- vpmaddubsw ymm0,ymm0,ymm1
  (0xbc, "c4e23504c9", fun s => s.vec 5 1 (maddub (s.v 9) (s.v 1))),  -- vpmaddubsw ymm1,ymm9,ymm1
  (0xc1, "c5fdf9c1", fun s => s.vec 4 0 (mk 16 16 fun i => lane 16 (s.v 0) i - lane 16 (s.v 1) i)),  -- vpsubw ymm0,ymm0,ymm1
  (0xc5, "c4c17df5c2", fun s => s.vec 5 0 (madd 8 (s.v 0) (s.v 10))),  -- vpmaddwd ymm0,ymm0,ymm10
  (0xca, "c4e37d39c101", fun s => s.vec 6 1 (mk 32 4 fun i => lane 32 (s.v 0) (i + 4))),  -- vextracti128 xmm1,ymm0,0x1
  (0xd0, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0xd4, "c5f970c84e", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [2, 3, 0, 1] i))),  -- vpshufd xmm1,xmm0,0x4e
  (0xd9, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0xdd, "c5f970c8b1", fun s => s.vec 5 1 (mk 32 4 fun i => lane 32 (s.v 0) (pick [1, 0, 3, 2] i))),  -- vpshufd xmm1,xmm0,0xb1
  (0xe2, "c5f9fec1", fun s => s.vec 4 0 (addd 4 (s.v 0) (s.v 1))),  -- vpaddd xmm0,xmm0,xmm1
  (0xe6, "c5fa102a", fun s => s.vec 4 5 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- vmovss xmm5,DWORD PTR [rdx]
  (0xea, "c4c152592a", fun s => s.vec 5 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (ld s.mem (s.r 10) 4) else lane 32 (s.v 5) i)),  -- vmulss xmm5,xmm5,DWORD PTR [r10]
  (0xef, "c5f85bc0", fun s => s.vec 4 0 (mk 32 4 fun i => E.itof (lane 32 (s.v 0) i))),  -- vcvtdq2ps xmm0,xmm0
  (0xf3, "c5fa59c5", fun s => s.vec 4 0 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 0) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 0) i)),  -- vmulss xmm0,xmm0,xmm5
  (0xf7, "c5c258f8", fun s => s.vec 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 0) 0) else lane 32 (s.v 7) i)),  -- vaddss xmm7,xmm7,xmm0
  (0xfb, "4883c710", fun s => s.set 4 7 (s.r 7 + 0x10)),  -- add rdi,0x10
  (0xff, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x103, "4883c204", fun s => s.set 4 2 (s.r 2 + 0x4)),  -- add rdx,0x4
  (0x107, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x10b, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x10e, "758d", fun s => s.jump 2 157 fun a b => a != b),  -- jne 0x9d
  (0x110, "c5f97ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0))),  -- vmovd eax,xmm7
  (0x114, "c5f877", fun s => { s with pc := s.pc + 3, v := fun q => half (s.v q) }),  -- vzeroupper
  (0x117, "e923010000", fun s => { s with pc := 575 }),  -- jmp 0x23f
  (0x11c, "0f57ff", fun s => s.sse 3 7 0),  -- xorps xmm7,xmm7
  (0x11f, "b80f0f0f0f", fun s => s.keep 5 0 0xf0f0f0f),  -- mov eax,0xf0f0f0f
  (0x124, "66440f6ec0", fun s => s.sse 5 8 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm8,eax
  (0x129, "66450f70c000", fun s => s.sse 6 8 (mk 32 4 fun i => lane 32 (s.v 8) (pick [0, 0, 0, 0] i))),  -- pshufd xmm8,xmm8,0x0
  (0x12f, "b808080808", fun s => s.keep 5 0 0x8080808),  -- mov eax,0x8080808
  (0x134, "66440f6ec8", fun s => s.sse 5 9 (mk 32 1 fun _ => low (s.r 0))),  -- movd xmm9,eax
  (0x139, "66450f70c900", fun s => s.sse 6 9 (mk 32 4 fun i => lane 32 (s.v 9) (pick [0, 0, 0, 0] i))),  -- pshufd xmm9,xmm9,0x0
  (0x13f, "4885f6", fun s => s.cmp 3 (s.r 6) 0),  -- test rsi,rsi
  (0x142, "0f84f3000000", fun s => s.jump 6 571 fun a b => a == b),  -- je 0x23b
  (0x148, "660fefdb", fun s => s.sse 4 3 0),  -- pxor xmm3,xmm3
  (0x14c, "f30f6f07", fun s => s.sse 4 0 (mk 8 16 fun i => s.mem (s.r 7 + BitVec.ofNat 64 i))),  -- movdqu xmm0,XMMWORD PTR [rdi]
  (0x150, "66440f6fd0", fun s => s.sse 5 10 (s.v 0)),  -- movdqa xmm10,xmm0
  (0x155, "66410f71d204", fun s => s.sse 6 10 (mk 16 8 fun i => lane 16 (s.v 10) i >>> 4)),  -- psrlw xmm10,0x4
  (0x15b, "66450fdbd0", fun s => s.sse 5 10 (mk 8 16 fun i => lane 8 (s.v 10) i &&& lane 8 (s.v 8) i)),  -- pand xmm10,xmm8
  (0x160, "66450ff8d1", fun s => s.sse 5 10 (mk 8 16 fun i => lane 8 (s.v 10) i - lane 8 (s.v 9) i)),  -- psubb xmm10,xmm9
  (0x165, "66410fdbc0", fun s => s.sse 5 0 (mk 8 16 fun i => lane 8 (s.v 0) i &&& lane 8 (s.v 8) i)),  -- pand xmm0,xmm8
  (0x16a, "66410ff8c1", fun s => s.sse 5 0 (mk 8 16 fun i => lane 8 (s.v 0) i - lane 8 (s.v 9) i)),  -- psubb xmm0,xmm9
  (0x16f, "f3410f6f0c24", fun s => s.sse 6 1 (mk 8 16 fun i => s.mem (s.r 12 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12]
  (0x175, "660f6fd0", fun s => s.sse 4 2 (s.v 0)),  -- movdqa xmm2,xmm0
  (0x179, "660f60d2", fun s => s.sse 4 2 (mk 8 16 fun i => lane 8 (s.v 2) (i / 2))),  -- punpcklbw xmm2,xmm2
  (0x17d, "660f71e208", fun s => s.sse 5 2 (mk 16 8 fun i => (lane 16 (s.v 2) i).sshiftRight 8)),  -- psraw xmm2,0x8
  (0x182, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0x186, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0x18a, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0x18f, "660ff5d4", fun s => s.sse 4 2 (madd 4 (s.v 2) (s.v 4))),  -- pmaddwd xmm2,xmm4
  (0x193, "660ffeda", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 2))),  -- paddd xmm3,xmm2
  (0x197, "660f68c0", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) (8 + i / 2))),  -- punpckhbw xmm0,xmm0
  (0x19b, "660f71e008", fun s => s.sse 5 0 (mk 16 8 fun i => (lane 16 (s.v 0) i).sshiftRight 8)),  -- psraw xmm0,0x8
  (0x1a0, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x1a4, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x1a9, "660ff5c1", fun s => s.sse 4 0 (madd 4 (s.v 0) (s.v 1))),  -- pmaddwd xmm0,xmm1
  (0x1ad, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x1b1, "66410f6fc2", fun s => s.sse 5 0 (s.v 10)),  -- movdqa xmm0,xmm10
  (0x1b6, "f3410f6f4c2410", fun s => s.sse 7 1 (mk 8 16 fun i => s.mem (s.r 12 + 0x10 + BitVec.ofNat 64 i))),  -- movdqu xmm1,XMMWORD PTR [r12+0x10]
  (0x1bd, "660f6fd0", fun s => s.sse 4 2 (s.v 0)),  -- movdqa xmm2,xmm0
  (0x1c1, "660f60d2", fun s => s.sse 4 2 (mk 8 16 fun i => lane 8 (s.v 2) (i / 2))),  -- punpcklbw xmm2,xmm2
  (0x1c5, "660f71e208", fun s => s.sse 5 2 (mk 16 8 fun i => (lane 16 (s.v 2) i).sshiftRight 8)),  -- psraw xmm2,0x8
  (0x1ca, "660f6fe1", fun s => s.sse 4 4 (s.v 1)),  -- movdqa xmm4,xmm1
  (0x1ce, "660f60e4", fun s => s.sse 4 4 (mk 8 16 fun i => lane 8 (s.v 4) (i / 2))),  -- punpcklbw xmm4,xmm4
  (0x1d2, "660f71e408", fun s => s.sse 5 4 (mk 16 8 fun i => (lane 16 (s.v 4) i).sshiftRight 8)),  -- psraw xmm4,0x8
  (0x1d7, "660ff5d4", fun s => s.sse 4 2 (madd 4 (s.v 2) (s.v 4))),  -- pmaddwd xmm2,xmm4
  (0x1db, "660ffeda", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 2))),  -- paddd xmm3,xmm2
  (0x1df, "660f68c0", fun s => s.sse 4 0 (mk 8 16 fun i => lane 8 (s.v 0) (8 + i / 2))),  -- punpckhbw xmm0,xmm0
  (0x1e3, "660f71e008", fun s => s.sse 5 0 (mk 16 8 fun i => (lane 16 (s.v 0) i).sshiftRight 8)),  -- psraw xmm0,0x8
  (0x1e8, "660f68c9", fun s => s.sse 4 1 (mk 8 16 fun i => lane 8 (s.v 1) (8 + i / 2))),  -- punpckhbw xmm1,xmm1
  (0x1ec, "660f71e108", fun s => s.sse 5 1 (mk 16 8 fun i => (lane 16 (s.v 1) i).sshiftRight 8)),  -- psraw xmm1,0x8
  (0x1f1, "660ff5c1", fun s => s.sse 4 0 (madd 4 (s.v 0) (s.v 1))),  -- pmaddwd xmm0,xmm1
  (0x1f5, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x1f9, "660f70c34e", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [2, 3, 0, 1] i))),  -- pshufd xmm0,xmm3,0x4e
  (0x1fe, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x202, "660f70c3b1", fun s => s.sse 5 0 (mk 32 4 fun i => lane 32 (s.v 3) (pick [1, 0, 3, 2] i))),  -- pshufd xmm0,xmm3,0xb1
  (0x207, "660ffed8", fun s => s.sse 4 3 (addd 4 (s.v 3) (s.v 0))),  -- paddd xmm3,xmm0
  (0x20b, "0f5bdb", fun s => s.sse 3 3 (mk 32 4 fun i => E.itof (lane 32 (s.v 3) i))),  -- cvtdq2ps xmm3,xmm3
  (0x20e, "f30f102a", fun s => s.sse 4 5 (mk 32 1 fun _ => ld s.mem (s.r 2) 4)),  -- movss xmm5,DWORD PTR [rdx]
  (0x212, "f3410f1032", fun s => s.sse 5 6 (mk 32 1 fun _ => ld s.mem (s.r 10) 4)),  -- movss xmm6,DWORD PTR [r10]
  (0x217, "f30f59ee", fun s => s.sse 4 5 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 5) 0) (lane 32 (s.v 6) 0) else lane 32 (s.v 5) i)),  -- mulss xmm5,xmm6
  (0x21b, "f30f59dd", fun s => s.sse 4 3 (mk 32 4 fun i => if i = 0 then E.mul32 (lane 32 (s.v 3) 0) (lane 32 (s.v 5) 0) else lane 32 (s.v 3) i)),  -- mulss xmm3,xmm5
  (0x21f, "f30f58fb", fun s => s.sse 4 7 (mk 32 4 fun i => if i = 0 then E.add32 (lane 32 (s.v 7) 0) (lane 32 (s.v 3) 0) else lane 32 (s.v 7) i)),  -- addss xmm7,xmm3
  (0x223, "4883c710", fun s => s.set 4 7 (s.r 7 + 0x10)),  -- add rdi,0x10
  (0x227, "4983c420", fun s => s.set 4 12 (s.r 12 + 0x20)),  -- add r12,0x20
  (0x22b, "4883c204", fun s => s.set 4 2 (s.r 2 + 0x4)),  -- add rdx,0x4
  (0x22f, "4983c204", fun s => s.set 4 10 (s.r 10 + 0x4)),  -- add r10,0x4
  (0x233, "48ffce", fun s => s.dec 3 6),  -- dec rsi
  (0x236, "e904ffffff", fun s => { s with pc := 319 }),  -- jmp 0x13f
  (0x23b, "660f7ef8", fun s => s.keep 4 0 (wide (lane 32 (s.v 7) 0)))]  -- movd eax,xmm7

theorem q4x_bytes (E : Env) : (q4x E).fits 0 575 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-q4")).map (·.code)) = some (q4x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-q4")).map (·.code)) = some (q4x Env.any).bytes)

theorem q4x_p0 (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0xb ∨ t.pc = 0x61) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) := by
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

theorem q4x_p1 (E : Env) (s : State) (hp : s.pc = 0xb) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x2c ∨ t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r 9 = s.r 1) ∧ (t.r 11 = s.r 2) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) := by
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

theorem q4x_p2 (E : Env) (s : State) (hp : s.pc = 0x2c) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x39 ∨ t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q4x_p3 (E : Env) (s : State) (hp : s.pc = 0x39) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x4a ∨ t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q4x_p4 (E : Env) (s : State) (hp : s.pc = 0x4a) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x50) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (∀ q, q ∉ [0, 1, 2, 3, 8] → t.r q = s.r q) := by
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

theorem q4x_p5 (E : Env) (s : State) (hp : s.pc = 0x50) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x61) ∧ (t.v = s.v) ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ (t.r 1 = s.r 9) ∧ (t.r 2 = s.r 11) ∧ (∀ q, q ∉ [0, 1, 2] → t.r q = s.r q) := by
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

theorem q4x_p6 (E : Env) (s : State) (hp : s.pc = 0x61) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x6a ∨ t.pc = 0x11c) ∧ (t.v = s.v) ∧ (t.mem = s.mem) ∧ (t.r = s.r) := by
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
theorem q4x_begins (E : Env) (s : State) (hp : s.pc = 0x0) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x6a ∨ t.pc = 0x11c) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := by
  have last : ∀ t, Go (q4x E) s t → t.pc = 0x61 → t.v = s.v → (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) → (∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q) →
      ∃ t, Go (q4x E) s t ∧ (t.pc = 0x6a ∨ t.pc = 0x11c) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun t g h v m r => by
    obtain ⟨u, g', a, b, c, d⟩ := q4x_p6 E t h
    exact ⟨u, g.trans g', a, b.trans v, by rw [c]; exact m, by rw [d]; exact r⟩
  have mid : ∀ t, Go (q4x E) s t → t.pc = 0x50 → t.v = s.v → t.mem = s.mem → t.r 9 = s.r 1 → t.r 11 = s.r 2 → (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) →
      ∃ t, Go (q4x E) s t ∧ (t.pc = 0x6a ∨ t.pc = 0x11c) ∧ t.v = s.v ∧ (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 3, 8, 9, 11] → t.r q = s.r q := fun t g h v m r9 r11 r => by
    obtain ⟨u, g', a, b, c, d, e, f⟩ := q4x_p5 E t h
    refine last u (g.trans g') a (b.trans v) (by rw [← m]; exact c) fun q hq => ?_
    by_cases h1 : q = 1
    · subst h1; rw [d, r9]
    · by_cases h2 : q = 2
      · subst h2; rw [e, r11]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [f q (by simp [hq, h1, h2]), r q (by simp [hq, h1, h2])]
  obtain ⟨t0, g0, c0, v0, m0, r0⟩ := q4x_p0 E s hp
  rcases c0 with c0 | c0
  · obtain ⟨t1, g1, c1, v1, m1, a1, b1, r1⟩ := q4x_p1 E t0 c0
    have g1 := g0.trans g1; have v1 := v1.trans v0; have m1 := m1.trans m0
    have a1 := a1.trans (r0 1 (by decide)); have b1 := b1.trans (r0 2 (by decide))
    have r1 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t1.r q = s.r q := fun q hq => (r1 q hq).trans (r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq]))
    have go : ∀ {t u : State}, t.r 9 = s.r 1 → t.r 11 = s.r 2 → (∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → t.r q = s.r q) → (∀ q, q ∉ [0, 1, 2, 3, 8] → u.r q = t.r q) → u.r 9 = s.r 1 ∧ u.r 11 = s.r 2 ∧ ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 11] → u.r q = s.r q := fun a b r h =>
      ⟨(h 9 (by decide)).trans a, (h 11 (by decide)).trans b, fun q hq => (h q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])).trans (r q hq)⟩
    rcases c1 with c1 | c1
    · obtain ⟨t2, g2, c2, v2, m2, r2⟩ := q4x_p2 E t1 c1
      have g2 := g1.trans g2; have v2 := v2.trans v1; have m2 := m2.trans m1; obtain ⟨a2, b2, r2⟩ := go a1 b1 r1 r2
      rcases c2 with c2 | c2
      · obtain ⟨t3, g3, c3, v3, m3, r3⟩ := q4x_p3 E t2 c2
        have g3 := g2.trans g3; have v3 := v3.trans v2; have m3 := m3.trans m2; obtain ⟨a3, b3, r3⟩ := go a2 b2 r2 r3
        rcases c3 with c3 | c3
        · obtain ⟨t4, g4, c4, v4, m4, r4⟩ := q4x_p4 E t3 c3
          obtain ⟨a4, b4, r4⟩ := go a3 b3 r3 r4
          exact mid t4 (g3.trans g4) c4 (v4.trans v3) (m4.trans m3) a4 b4 r4
        · exact mid t3 g3 c3 v3 m3 a3 b3 r3
      · exact mid t2 g2 c2 v2 m2 a2 b2 r2
    · exact mid t1 g1 c1 v1 m1 a1 b1 r1
  · exact last t0 g0 c0 v0 (fun x _ => by rw [m0]) fun q hq => r0 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])

theorem q4x_z0 (E : Env) (s : State) (hp : s.pc = 0x6a) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x6e) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) := by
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

theorem q4x_z1 (E : Env) (s : State) (hp : s.pc = 0x6e) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x7c) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 8) i = 15#8) := by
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

theorem q4x_z2 (E : Env) (s : State) (hp : s.pc = 0x7c) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x8a) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8], t.v q = s.v q) ∧ (∀ i < 16, lane 16 (t.v 10) i = 1#16) := by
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
    exact lane_16_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q4x_z3 (E : Env) (s : State) (hp : s.pc = 0x8a) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x98) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 10], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 9) i = 8#8) := by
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
    exact lane_8_32 (n := 8) _ _ (by rfl) (by omega) (by omega)

theorem q4x_z4 (E : Env) (s : State) (hp : s.pc = 0x98) : ∃ t, Go (q4x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x110 else 0x9d) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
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

theorem q4x_a0 (E : Env) (s : State) (hp : s.pc = 0x6a) : ∃ t, Go (q4x E) s t ∧ t.pc = (if s.r 6 = 0 then 0x110 else 0x9d) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ t.mem = s.mem ∧ lane 32 (t.v 7) 0 = 0 ∧
    (∀ i < 32, lane 8 (t.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (t.v 9) i = 8#8) ∧ ∀ i < 16, lane 16 (t.v 10) i = 1#16 := by
  obtain ⟨t0, g0, p0, r0, m0, a0⟩ := q4x_z0 E s hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q4x_z1 E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q4x_z2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q4x_z3 E t2 p2
  obtain ⟨t4, g4, p4, r4, v4, m4⟩ := q4x_z4 E t3 p3
  have r : ∀ q, q ∉ [0] → t3.r q = s.r q := fun q hq => by rw [r3 q hq, r2 q hq, r1 q hq, r0]
  refine ⟨t4, (((g0.trans g1).trans g2).trans g3).trans g4, by rw [p4, r 6 (by decide)], fun q hq => by rw [r4, r q hq], by rw [m4, m3, m2, m1, m0], ?_, ?_, ?_, ?_⟩
  · rw [v4, v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), a0]
  · rw [v4, v3 8 (by decide), v2 8 (by decide)]; exact a1
  · rw [v4]; exact a3
  · rw [v4, v3 10 (by decide)]; exact a2

theorem q4x_a1 (E : Env) (s : State) (h8 : ∀ i < 32, lane 8 (s.v 8) i = 15#8) (hp : s.pc = 0x9d) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0xb7) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (∀ i < 32, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i)) ∧ (∀ i < 32, lane 8 (t.v 0) i = if i < 16 then s.mem (s.r 7 + BitVec.ofNat 64 i) &&& 15#8 else s.mem (s.r 7 + BitVec.ofNat 64 (i - 16)) >>> 4) := by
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
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp only at h8
    by_cases h : i < 16
    · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h, h8 i hi]
    · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h, h8 i hi, shifted]

theorem q4x_a1b (E : Env) (s : State) (h10 : ∀ i < 16, lane 16 (s.v 10) i = 1#16) (hp : s.pc = 0xb7) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0xca) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (∀ k < 8, lane 32 (t.v 0) k = (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 0) (2 * (2 * k))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k))).toInt + ((lane 8 (s.v 0) (2 * (2 * k) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k) + 1)).toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 9) (2 * (2 * k))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k))).toInt + ((lane 8 (s.v 9) (2 * (2 * k) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k) + 1)).toInt)))).signExtend 32 + (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 0) (2 * (2 * k + 1))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1))).toInt + ((lane 8 (s.v 0) (2 * (2 * k + 1) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1) + 1)).toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (s.v 9) (2 * (2 * k + 1))).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1))).toInt + ((lane 8 (s.v 9) (2 * (2 * k + 1) + 1)).toNat : Int) * (lane 8 (s.v 1) (2 * (2 * k + 1) + 1)).toInt)))).signExtend 32) := by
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
  · intro k hk
    simp only at h10
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, madd, maddub, h10, one_mul16]

theorem q4x_a2 (E : Env) (s : State) (hp : s.pc = 0xca) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0xe6) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 0) 0 = (lane 32 (s.v 0) 0 + lane 32 (s.v 0) (0 + 4)) + (lane 32 (s.v 0) 1 + lane 32 (s.v 0) (1 + 4)) + (lane 32 (s.v 0) 2 + lane 32 (s.v 0) (2 + 4)) + (lane 32 (s.v 0) 3 + lane 32 (s.v 0) (3 + 4))) := by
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

theorem q4x_a3 (E : Env) (s : State) (hp : s.pc = 0xe6) : ∃ t, Go (q4x E) s t ∧ (t.pc = if s.r 6 - 1 = 0 then 0x110 else 0x9d) ∧ (t.r 6 = s.r 6 - 1) ∧ (∀ p ∈ ([(7, 16), (12, 32), (2, 4), (10, 4)] : Moves), t.r p.1 = s.r p.1 + p.2) ∧ (∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9, 10], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (E.itof (lane 32 (s.v 0) 0)) (E.mul32 (ld s.mem (s.r 2) 4) (ld s.mem (s.r 10) 4)))) := by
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

theorem q4x_avx_body (E : Env) : Body (q4x E) E 0x9d 0x110 6 7 [(7, 16), (12, 32), (2, 4), (10, 4)] [0, 2, 6, 7, 10, 12] (fun s => (∀ i < 32, lane 8 (s.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (s.v 9) i = 8#8) ∧ ∀ i < 16, lane 16 (s.v 10) i = 1#16) (fun m r => E.mul32 (E.itof (bsum (w4 8) m (r 7) (r 12))) (E.mul32 (ld m (r 2) 4) (ld m (r 10) 4))) := by
  intro s hp hK
  obtain ⟨k8, k9, k10⟩ := hK
  obtain ⟨t0, g0, p0, r0, m0, v0, b0, a0⟩ := q4x_a1 E s k8 hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q4x_a1b E t0 (by rw [v0 10 (by decide)]; exact k10) p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q4x_a2 E t1 p1
  obtain ⟨t3, g3, p3, c3, d3, r3, m3, v3, a3⟩ := q4x_a3 E t2 p2
  have er := (r2.trans r1).trans r0; have em := (m2.trans m1).trans m0
  have ev : ∀ q ∈ [8, 9, 10], t3.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v3 q (by simp [hq]), v2 q (by simp; omega), v1 q (by simp; omega), v0 q (by simp; omega)]
  rw [er] at p3 c3
  have a1 : ∀ k < 8, lane 32 (t1.v 0) k = quad (fun t => ((w4 8) s.mem (s.r 7) (t) * w8 s.mem (s.r 12) (t))) (2 * k) + quad (fun t => ((w4 8) s.mem (s.r 7) (t) * w8 s.mem (s.r 12) (t))) (2 * k + 1) := fun k hk => by
    have q : ∀ j < 16, (BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (t0.v 0) (2 * (j))).toNat : Int) * (lane 8 (t0.v 1) (2 * (j))).toInt + ((lane 8 (t0.v 0) (2 * (j) + 1)).toNat : Int) * (lane 8 (t0.v 1) (2 * (j) + 1)).toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 (((lane 8 (t0.v 9) (2 * (j))).toNat : Int) * (lane 8 (t0.v 1) (2 * (j))).toInt + ((lane 8 (t0.v 9) (2 * (j) + 1)).toNat : Int) * (lane 8 (t0.v 1) (2 * (j) + 1)).toInt)))).signExtend 32 = quad (fun t => ((w4 8) s.mem (s.r 7) (t) * w8 s.mem (s.r 12) (t))) j := fun j hj => by
      have n : ∀ i < 32, (lane 8 (t0.v 0) i).toNat ≤ 15 := fun i hi => by rw [a0 i hi]; split; exact le15_low _; exact le15_high _
      have h9 : ∀ i < 32, lane 8 (t0.v 9) i = 8#8 := by rw [v0 9 (by decide)]; exact k9
      have w : ∀ i < 32, (lane 8 (t0.v 0) i).setWidth 32 - (8#8).setWidth 32 = w4 8 s.mem (s.r 7) i := fun i hi => by rw [a0 i hi]; rfl
      rw [h9 _ (by omega), h9 _ (by omega), pair _ _ _ _ _ (n _ (by omega)) (n _ (by omega)) (by decide), w _ (by omega), w _ (by omega), b0 _ (by omega), b0 _ (by omega)]
      rfl
    rw [a1 k hk, q _ (by omega), q _ (by omega)]
  refine ⟨t3, ((g0.trans g1).trans g2).trans g3, p3, c3, fun p hp => by rw [d3 p hp, er], ⟨m3.trans em, fun q hq => by rw [r3 q hq, er]⟩, ?_, ?_⟩
  · show (∀ i < 32, lane 8 (t3.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (t3.v 9) i = 8#8) ∧ ∀ i < 16, lane 16 (t3.v 10) i = 1#16
    rw [ev 8 (by decide), ev 9 (by decide), ev 10 (by decide)]; exact ⟨k8, k9, k10⟩
  rw [a3, a2, v2 7 (by decide), v1 7 (by decide), v0 7 (by decide), er, em, a1 0 (by omega), a1 1 (by omega), a1 2 (by omega), a1 3 (by omega), a1 (0 + 4) (by omega), a1 (1 + 4) (by omega), a1 (2 + 4) (by omega), a1 (3 + 4) (by omega)]
  congr 3
  exact sum16 (fun t => w4 8 s.mem (s.r 7) t * w8 s.mem (s.r 12) t)

theorem q4x_s0 (E : Env) (s : State) (hp : s.pc = 0x11c) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x13f) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (lane 32 (t.v 7) 0 = 0) ∧ ((∀ i < 16, lane 8 (t.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (t.v 9) i = 8#8) := by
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
  · simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, lane_zero]
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [low_const (n := 4) _ 15#8 (by intro k hk; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick0]; rfl) hi]
    · rw [low_const (n := 4) _ 8#8 (by intro k hk; simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, pick0]; rfl) hi]

theorem q4x_st (E : Env) (s : State) (hp : s.pc = 0x13f) : ∃ t, Go (q4x E) s t ∧ (t.pc = if s.r 6 = 0 then 0x23b else 0x148) ∧ (t.r = s.r) ∧ (t.v = s.v) ∧ (t.mem = s.mem) := by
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

theorem q4x_h1 (E : Env) (s : State) (hp : s.pc = 0x148) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x155) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = 0) ∧ (∀ i < 16, lane 8 (t.v 0) i = s.mem (s.r 7 + BitVec.ofNat 64 i)) ∧ (∀ i < 16, lane 8 (t.v 10) i = s.mem (s.r 7 + BitVec.ofNat 64 i)) := by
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

theorem q4x_h2 (E : Env) (s : State) (h8 : ∀ i < 16, lane 8 (s.v 8) i = 15#8) (h9 : ∀ i < 16, lane 8 (s.v 9) i = 8#8) (hp : s.pc = 0x155) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x165) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 3, 7, 8, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 10) i = (lane 8 (s.v 10) i >>> 4) - 8#8) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp only at h8 h9
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h8 i hi, h9 i hi]
    rw [shifted _ (by omega) (by omega)]

theorem q4x_h3 (E : Env) (s : State) (h8 : ∀ i < 16, lane 8 (s.v 8) i = 15#8) (h9 : ∀ i < 16, lane 8 (s.v 9) i = 8#8) (hp : s.pc = 0x165) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x175) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 7, 8, 9, 10], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 0) i = (lane 8 (s.v 0) i &&& 15#8) - 8#8) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i)) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro i hi
    simp only at h8 h9
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, h8 i hi, h9 i hi]
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]

theorem q4x_s1 (E : Env) (s : State) (h8 : ∀ i < 16, lane 8 (s.v 8) i = 15#8) (h9 : ∀ i < 16, lane 8 (s.v 9) i = 8#8) (hp : s.pc = 0x148) : ∃ t, Go (q4x E) s t ∧ t.pc = 0x175 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = 0) ∧ (∀ i < 16, lane 8 (t.v 0) i = (s.mem (s.r 7 + BitVec.ofNat 64 i) &&& 15#8) - 8#8) ∧
    (∀ i < 16, lane 8 (t.v 10) i = (s.mem (s.r 7 + BitVec.ofNat 64 i) >>> 4) - 8#8) ∧ ∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 i) := by
  obtain ⟨t1, g1, p1, r1, m1, v1, z1, a1, b1⟩ := q4x_h1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, b2⟩ := q4x_h2 E t1 (by rw [v1 8 (by decide)]; exact h8) (by rw [v1 9 (by decide)]; exact h9) p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3, c3⟩ := q4x_h3 E t2 (by rw [v2 8 (by decide), v1 8 (by decide)]; exact h8) (by rw [v2 9 (by decide), v1 9 (by decide)]; exact h9) p2
  refine ⟨t3, (g1.trans g2).trans g3, p3, (r3.trans r2).trans r1, (m3.trans m2).trans m1, fun q hq => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp [hq])]
  · rw [v3 3 (by decide), v2 3 (by decide)]; exact z1
  · rw [a3 i hi, v2 0 (by decide), a1 i hi]
  · rw [v3 10 (by decide), b2 i hi, b1 i hi]
  · rw [c3 i hi, m2, m1, r2, r1]

theorem q4x_s2 (E : Env) (s : State) (hp : s.pc = 0x175) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x197) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8, 9, 10], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32)) := by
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
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero])
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem q4x_s3 (E : Env) (s : State) (hp : s.pc = 0x197) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x1b1) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9, 10], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32)) := by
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
  · intro k hk
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, addd, madd, lane_twice, lane_twice', spread, sext_sext]

theorem q4x_s4 (E : Env) (s : State) (hp : s.pc = 0x1b1) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x1bd) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [3, 7, 8, 9], t.v q = s.v q) ∧ (∀ i < 16, lane 8 (t.v 0) i = lane 8 (s.v 10) i) ∧ (∀ i < 16, lane 8 (t.v 1) i = s.mem (s.r 12 + BitVec.ofNat 64 (16 + i))) := by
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
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero]
  · intro i hi
    simp (disch := first | omega | bv_omega | fail) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓set_same, ↓lane_sse', ↓keep_v, ↓keep_r, ↓keep_same, ↓keep_mem, ↓vec_v, ↓vec_same, ↓vec_r, ↓vec_mem, ↓cmp_r, ↓cmp_v, ↓cmp_mem, ↓jump_r, ↓jump_v, ↓jump_mem, ↓store4_r, ↓store4_v, ↓store4_mem, ↓dec_v, ↓dec_mem, ↓dec_same, ↓dec_r, lane_mk, low_wide', ne_eq, ↓reduceIte, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
    try rfl

theorem q4x_s5 (E : Env) (s : State) (hp : s.pc = 0x1bd) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x1df) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [0, 1, 7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (2 * k)).signExtend 32 * (lane 8 (s.v 1) (2 * k)).signExtend 32 + (lane 8 (s.v 0) ((2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) ((2 * k + 1))).signExtend 32)) := by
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

theorem q4x_s6 (E : Env) (s : State) (hp : s.pc = 0x1df) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x1f9) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k + ((lane 8 (s.v 0) (8 + 2 * k)).signExtend 32 * (lane 8 (s.v 1) (8 + 2 * k)).signExtend 32 + (lane 8 (s.v 0) (8 + (2 * k + 1))).signExtend 32 * (lane 8 (s.v 1) (8 + (2 * k + 1))).signExtend 32)) := by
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

theorem q4x_s7 (E : Env) (s : State) (hp : s.pc = 0x1f9) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x20e) ∧ (t.r = s.r) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [7, 8, 9], t.v q = s.v q) ∧ (lane 32 (t.v 3) 0 = E.itof (lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)) := by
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

theorem q4x_s8 (E : Env) (s : State) (hp : s.pc = 0x20e) : ∃ t, Go (q4x E) s t ∧ (t.pc = 0x13f) ∧ (t.r 6 = s.r 6 - 1) ∧ (∀ p ∈ ([(7, 16), (12, 32), (2, 4), (10, 4)] : Moves), t.r p.1 = s.r p.1 + p.2) ∧ (∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t.r q = s.r q) ∧ (t.mem = s.mem) ∧ (∀ q ∈ [8, 9], t.v q = s.v q) ∧ (lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (E.mul32 (lane 32 (s.v 3) 0) (E.mul32 (ld s.mem (s.r 2) 4) (ld s.mem (s.r 10) 4)))) := by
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

theorem q4x_sse_body (E : Env) : Body (q4x E) E 0x148 0x23b 6 7 [(7, 16), (12, 32), (2, 4), (10, 4)] [0, 2, 6, 7, 10, 12] (fun s => (∀ i < 16, lane 8 (s.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (s.v 9) i = 8#8) (fun m r => E.mul32 (E.itof (bsum (w4 8) m (r 7) (r 12))) (E.mul32 (ld m (r 2) 4) (ld m (r 10) 4))) := by
  intro s hp hK
  obtain ⟨k8, k9⟩ := hK
  obtain ⟨t1, g1, p1, r1, m1, v1, z1, a1, e1, b1⟩ := q4x_s1 E s k8 k9 hp
  obtain ⟨t2, g2, p2, r2, m2, v2, z2⟩ := q4x_s2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, z3⟩ := q4x_s3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4, b4⟩ := q4x_s4 E t3 p3
  obtain ⟨t5, g5, p5, r5, m5, v5, z5⟩ := q4x_s5 E t4 p4
  obtain ⟨t6, g6, p6, r6, m6, v6, z6⟩ := q4x_s6 E t5 p5
  obtain ⟨t7, g7, p7, r7, m7, v7, z7⟩ := q4x_s7 E t6 p6
  obtain ⟨t8, g8, p8, c8, d8, r8, m8, v8, z8⟩ := q4x_s8 E t7 p7
  obtain ⟨t9, g9, p9, r9, v9, m9⟩ := q4x_st E t8 p8
  have e3 := (r3.trans r2).trans r1; have f3 := (m3.trans m2).trans m1
  have er := (((r7.trans r6).trans r5).trans r4).trans e3
  have em := (((m7.trans m6).trans m5).trans m4).trans f3
  have ev : ∀ q ∈ [7, 8, 9], t7.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v7 q (by simp [hq]), v6 q (by simp [hq]), v5 q (by simp; omega), v4 q (by simp; omega), v3 q (by simp; omega), v2 q (by simp; omega), v1 q (by simp [hq])]
  rw [er] at c8
  rw [c8] at p9
  refine ⟨t9, (((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).trans g9, p9, by rw [r9, c8], fun p hp => by rw [r9, d8 p hp, er], ⟨(m9.trans m8).trans em, fun q hq => by rw [r9, r8 q hq, er]⟩, ?_, ?_⟩
  · show (∀ i < 16, lane 8 (t9.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (t9.v 9) i = 8#8
    rw [v9, v8 8 (by decide), v8 9 (by decide), ev 8 (by decide), ev 9 (by decide)]; exact ⟨k8, k9⟩
  rw [v9, z8, z7, ev 7 (by decide), er, em]
  congr 3
  refine sum32 _ (fun k => lane 32 (t6.v 3) k) fun k hk => ?_
  show lane 32 (t6.v 3) k = _
  rw [z6 k hk, z5 k hk, v4 3 (by decide), z3 k hk, z2 k hk, z1 k hk, v2 0 (by decide), v2 1 (by decide), v5 0 (by decide), v5 1 (by decide)]
  rw [a1 _ (by omega), a1 _ (by omega), a1 _ (by omega), a1 _ (by omega), b1 _ (by omega), b1 _ (by omega), b1 _ (by omega), b1 _ (by omega)]
  rw [a4 _ (by omega), a4 _ (by omega), a4 _ (by omega), a4 _ (by omega), b4 _ (by omega), b4 _ (by omega), b4 _ (by omega), b4 _ (by omega)]
  rw [v3 10 (by decide), v2 10 (by decide), e1 _ (by omega), e1 _ (by omega), e1 _ (by omega), e1 _ (by omega), e3, f3]
  simp only [nib_low', nib_high']
  have l : ∀ i < 16, (s.mem (s.r 7 + BitVec.ofNat 64 i) &&& 15#8).setWidth 32 - 8 = w4 8 s.mem (s.r 7) i := fun i hi => by simp only [w4, hi, ↓reduceIte]
  have h : ∀ i < 16, (s.mem (s.r 7 + BitVec.ofNat 64 i) >>> 4).setWidth 32 - 8 = w4 8 s.mem (s.r 7) (16 + i) := fun i hi => by
    have h1 : ¬ 16 + i < 16 := by omega
    simp only [w4, h1, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [l _ (by omega), l _ (by omega), l _ (by omega), l _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), show (0 : BitVec 32) + _ = _ from BitVec.zero_add _]
  simp only [quad, w8, Nat.mul_add, Nat.reduceMul, ← Nat.add_assoc, Nat.reduceAdd]
  try rfl

theorem q4x_fin (E : Env) (s : State) (hp : s.pc = 0x23b) : ∃ t, Go (q4x E) s t ∧ (t.pc = 575) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

theorem q4x_fina (E : Env) (s : State) (hp : s.pc = 0x110) : ∃ t, Go (q4x E) s t ∧ (t.pc = 575) ∧ (t.r 0 = wide (lane 32 (s.v 7) 0)) ∧ (∀ q, q ∉ [0] → t.r q = s.r q) ∧ (t.mem = s.mem) := by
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

/-- The loop of `dot` over blocks of 4 bits on x86-64, wherever it is run from: rdi and r12 hold where the first blocks of a and b begin, rdx and r10 where their
scales, rsi how many blocks there are. It comes to its end; rax is `dotq` of them, whatever the operations on numbers with a point give and whatever `cpuid` answers;
of the memory only the 4 bytes at 0x7ffffc may have changed (none of the numbers lies there), of the registers those of the list and the vectors. -/
theorem dot_q4_x86 (E : Env) (s : State) (hp : s.pc = 0)
    (ha : ∀ k < (s.r 6).toNat, ∀ i < 16, 4 ≤ (s.r 7 + BitVec.ofNat 64 k * 16 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ k < (s.r 6).toNat, ∀ i < 32, 4 ≤ (s.r 12 + BitVec.ofNat 64 k * 32 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsa : ∀ k < (s.r 6).toNat, ∀ i < 4, 4 ≤ (s.r 2 + BitVec.ofNat 64 k * 4 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hsb : ∀ k < (s.r 6).toNat, ∀ i < 4, 4 ≤ (s.r 10 + BitVec.ofNat 64 k * 4 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t, Go (q4x E) s t ∧ t.pc = 575 ∧ t.r 0 = wide (dotq E (fun x y => E.mul32 y x) (w4 8) 16 s.mem (s.r 7) (s.r 12) (s.r 2) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨t, g, c, vt, mt, rt⟩ := q4x_begins E s hp
  have e6 := rt 6 (by decide); have e7 := rt 7 (by decide); have e12 := rt 12 (by decide); have e2 := rt 2 (by decide); have e10 := rt 10 (by decide)
  have same : dotq E (fun x y => E.mul32 y x) (w4 8) 16 t.mem (t.r 7) (t.r 12) (t.r 2) (t.r 10) (t.r 6).toNat = dotq E (fun x y => E.mul32 y x) (w4 8) 16 s.mem (s.r 7) (s.r 12) (s.r 2) (s.r 10) (s.r 6).toNat := by
    rw [e6, e7, e12, e2, e10]
    exact dotq_congr _ _ _ _ _ _ _ _ _ _ _ (fun k hk => bsum_congr (fun i hi => by simp only [w4]; split; rw [mt _ (ha k hk _ (by omega))]; rw [mt _ (ha k hk _ (by omega))]) fun i hi => mt _ (hb k hk i hi))
      (fun k hk => ld_congr fun i hi => mt _ (hsa k hk i hi)) fun k hk => ld_congr fun i hi => mt _ (hsb k hk i hi)
  have hv : ∀ (m : W → BitVec 8) (r r' : Nat → W), (∀ p ∈ ([(7, 16), (12, 32), (2, 4), (10, 4)] : Moves), r p.1 = r' p.1) → E.mul32 (E.itof (bsum (w4 8) m (r 7) (r 12))) (E.mul32 (ld m (r 2) 4) (ld m (r 10) 4)) = E.mul32 (E.itof (bsum (w4 8) m (r' 7) (r' 12))) (E.mul32 (ld m (r' 2) 4) (ld m (r' 10) 4)) := fun m r r' h => by
    have a := h (7, 16) (by simp); have b := h (12, 32) (by simp); have c := h (2, 4) (by simp); have d := h (10, 4) (by simp)
    simp only at a b c d
    rw [a, b, c, d]
  have hmv : ∀ p ∈ ([(7, 16), (12, 32), (2, 4), (10, 4)] : Moves), ([(7, 16), (12, 32), (2, 4), (10, 4)] : Moves).lookup p.1 = some p.2 := by decide
  rcases c with c | c
  · obtain ⟨u, g1, p1, r1, m1, z1, k1⟩ := q4x_a0 E t c
    have r1' := r1
    have f6 := r1' 6 (by decide)
    obtain ⟨w, g2, p2, k2, z2⟩ := outer (q4x_avx_body E) hv hmv u (by rw [p1, f6]) k1
    obtain ⟨z, g3, p3, x3, r3, m3⟩ := q4x_fina E w p2
    refine ⟨z, ((g.trans g1).trans g2).trans g3, p3, ?_, fun x hx => by rw [m3, k2.mem, m1, mt x hx], fun q hq => ?_⟩
    · rw [x3, z2, z1]; dsimp only; rw [← same, m1, r1' 7 (by decide), r1' 12 (by decide), r1' 2 (by decide), r1' 10 (by decide), f6]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), r1' q (by simp [hq]), rt q (by simp [hq])]
  · obtain ⟨u0, g0, p0, r0, m0, z0, k0⟩ := q4x_s0 E t c
    obtain ⟨u, g1, p1, r1, v1, m1⟩ := q4x_st E u0 p0
    have r1' : ∀ q, q ∉ [0] → u.r q = t.r q := fun q hq => by rw [r1, r0 q hq]
    have f6 := r1' 6 (by decide)
    obtain ⟨w, g2, p2, k2, z2⟩ := outer (q4x_sse_body E) hv hmv u (by rw [p1, r1]) (by show (∀ i < 16, lane 8 (u.v 8) i = 15#8) ∧ ∀ i < 16, lane 8 (u.v 9) i = 8#8; rw [v1]; exact k0)
    obtain ⟨z, g3, p3, x3, r3, m3⟩ := q4x_fin E w p2
    refine ⟨z, (((g.trans g0).trans g1).trans g2).trans g3, p3, ?_, fun x hx => by rw [m3, k2.mem, m1, m0, mt x hx], fun q hq => ?_⟩
    · rw [x3, z2, v1, z0]; dsimp only; rw [← same, m1, m0, r1' 7 (by decide), r1' 12 (by decide), r1' 2 (by decide), r1' 10 (by decide), f6]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r3 q (by simp [hq]), k2.r q (by simp [hq]), r1' q (by simp [hq]), rt q (by simp [hq])]

end Ki.Vec
