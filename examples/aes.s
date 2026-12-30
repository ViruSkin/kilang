# (aes-mid a b), (aes-end a b), (clmul a b), (clmul-hi a b), (cpu-aes): kic.ki emits these words. Assembled with llvm-mc -triple=aarch64 -mattr=+crypto,
# -triple=riscv64 -mattr=+zkne,+zbc, -triple=x86_64. a is in x0 / a0 / rax, b in x1 / a1 / rbx, the result in the first.
## a_aes-mid.s
fmov d0,x0
mov v0.d[1],x1
movi v1.2d,#0
aese v0.16b,v1.16b
aesmc v0.16b,v0.16b
fmov x0,d0
## a_aes-end.s
fmov d0,x0
mov v0.d[1],x1
movi v1.2d,#0
aese v0.16b,v1.16b
fmov x0,d0
## a_clmul.s
fmov d0,x0
fmov d1,x1
pmull v0.1q,v0.1d,v1.1d
fmov x0,d0
## a_clmul-hi.s
fmov d0,x0
fmov d1,x1
pmull v0.1q,v0.1d,v1.1d
umov x0,v0.d[1]
## a_cpu-aes.s
mrs x0,ID_AA64ISAR0_EL1
ubfx x0,x0,#4,#4
cmp x0,#1
cset x0,hi
## r_aes-mid.s
aes64esm a0,a0,a1
## r_aes-end.s
aes64es a0,a0,a1
## r_clmul.s
clmul a0,a0,a1
## r_clmul-hi.s
clmulh a0,a0,a1
## cpu-aes on RISC-V: 0. A program cannot ask its processor there
li a0, 0
## x_aes-mid.s (Intel syntax)
movq xmm0,rax
movq xmm1,rbx
punpcklqdq xmm0,xmm1
pxor xmm1,xmm1
aesenc xmm0,xmm1
movq rax,xmm0
## x_aes-end.s (Intel syntax)
movq xmm0,rax
movq xmm1,rbx
punpcklqdq xmm0,xmm1
pxor xmm1,xmm1
aesenclast xmm0,xmm1
movq rax,xmm0
## x_clmul.s (Intel syntax)
movq xmm0,rax
movq xmm1,rbx
pclmulqdq xmm0,xmm1,0
movq rax,xmm0
## x_clmul-hi.s (Intel syntax)
movq xmm0,rax
movq xmm1,rbx
pclmulqdq xmm0,xmm1,0
psrldq xmm0,8
movq rax,xmm0
## x_cpu-aes.s (Intel syntax)
mov eax,1
cpuid
and ecx,0x2000002
xor eax,eax
cmp ecx,0x2000002
sete al
