# (mul-hi a b), (bit-len x), (div-wide h l d): kic.ki emits these words. Assembled with clang for aarch64, riscv64 (rv64im) and x86_64. The operands are in
# x0, x1, x2 / a0, a1, a2 / rax, rbx, rsi, the result in the first. div-wide: the quotient of h * 2^64 + l by d, or all ones if h >= d.
## a_mul-hi.s
umulh x0,x0,x1
## a_bit-len.s
clz x0,x0
mov x1,#64
sub x0,x1,x0
## a_div-wide.s
cmp x0,x2
b.hs 8f
clz x3,x2
lsl x2,x2,x3
lsl x0,x0,x3
lsr x4,x1,#1
eor x5,x3,#63
lsr x4,x4,x5
orr x0,x0,x4
lsl x1,x1,x3
lsr x6,x2,#32
mov w7,w2
lsr x4,x1,#32
udiv x3,x0,x6
msub x5,x3,x6,x0
1:
lsr x8,x3,#32
cbnz x8,2f
mul x8,x3,x7
orr x16,x4,x5,lsl #32
cmp x8,x16
b.ls 3f
2:
sub x3,x3,#1
add x5,x5,x6
lsr x8,x5,#32
cbz x8,1b
3:
add x0,x4,x0,lsl #32
msub x0,x3,x2,x0
mov x17,x3
mov w4,w1
udiv x3,x0,x6
msub x5,x3,x6,x0
4:
lsr x8,x3,#32
cbnz x8,5f
mul x8,x3,x7
orr x16,x4,x5,lsl #32
cmp x8,x16
b.ls 6f
5:
sub x3,x3,#1
add x5,x5,x6
lsr x8,x5,#32
cbz x8,4b
6:
add x0,x3,x17,lsl #32
b 9f
8:
mov x0,#-1
9:
## r_mul-hi.s
mulhu a0,a0,a1
## r_bit-len.s
li a1,0
li t0,32
1:
srl t1,a0,t0
beqz t1,2f
mv a0,t1
add a1,a1,t0
2:
srli t0,t0,1
bnez t0,1b
add a0,a0,a1
## r_div-wide.s
bgeu a0,a2,8f
1:
bltz a2,2f
slli a2,a2,1
slli a0,a0,1
srli t0,a1,63
or a0,a0,t0
slli a1,a1,1
j 1b
2:
srli a6,a2,32
slli a7,a2,32
srli a7,a7,32
srli a4,a1,32
divu a3,a0,a6
mul a5,a3,a6
sub a5,a0,a5
3:
srli t0,a3,32
bnez t0,4f
mul t0,a3,a7
slli t1,a5,32
or t1,t1,a4
bgeu t1,t0,5f
4:
addi a3,a3,-1
add a5,a5,a6
srli t0,a5,32
beqz t0,3b
5:
slli a0,a0,32
add a0,a0,a4
mul t0,a3,a2
sub a0,a0,t0
slli t2,a3,32
slli a4,a1,32
srli a4,a4,32
divu a3,a0,a6
mul a5,a3,a6
sub a5,a0,a5
6:
srli t0,a3,32
bnez t0,7f
mul t0,a3,a7
slli t1,a5,32
or t1,t1,a4
bgeu t1,t0,9f
7:
addi a3,a3,-1
add a5,a5,a6
srli t0,a5,32
beqz t0,6b
9:
add a0,a3,t2
j 9f
8:
li a0,-1
9:
## x_mul-hi.s (Intel syntax)
mul rbx
mov rax,rdx
## x_bit-len.s (Intel syntax)
mov rcx,-1
bsr rdx,rax
cmovz rdx,rcx
lea rax,[rdx+1]
## x_div-wide.s (Intel syntax)
cmp rax,rsi
jae 8f
mov rdx,rax
mov rax,rbx
div rsi
jmp 9f
8:
mov rax,-1
9:
