# The code that kic emits for dot over i8 and for (dot a i b j n) (dot-i8, dot-args5 in kic.ki).
# Assembled with llvm-mc -triple=aarch64 / -triple=riscv64 -mattr=+a,+m,-c,-relax, and GNU as for x86-64.
## a_p5.s
.text
    ldr x3, [sp], #16
    ldr x1, [sp], #16
    ldr x2, [sp], #16
    ldr x6, [sp], #16
    mov x4, x0
    ldr x5, [x6]
    cmp x4, x5
    b.hi 9f
    sub x5, x5, x4
    cmp x2, x5
    b.hi 9f
    ldr x5, [x1]
    cmp x4, x5
    b.hi 9f
    sub x5, x5, x4
    cmp x3, x5
    b.ls 1f
9:  mov x0, #3
    mov x8, #94
    svc #0
1:  add x6, x6, #8
    add x1, x1, #8
## a_i8.s
.text
    movz x5, #1, lsl #16
    cmp x4, x5
    b.ls 1f
    mov x0, #3
    mov x8, #94
    svc #0
1:  and x6, x4, #0xfffffffffffffff0
    eor v3.16b, v3.16b, v3.16b
    mov x5, #0
2:  cmp x5, x6
    b.hs 3f
    ldr q0, [x2, x5]
    ldr q1, [x3, x5]
    smull v4.8h, v0.8b, v1.8b
    smull2 v5.8h, v0.16b, v1.16b
    sadalp v3.4s, v4.8h
    sadalp v3.4s, v5.8h
    add x5, x5, #16
    b 2b
3:  addv s3, v3.4s
    fmov w0, s3
4:  cmp x5, x4
    b.hs 5f
    ldrsb w1, [x2, x5]
    ldrsb w7, [x3, x5]
    madd w0, w1, w7, w0
    add x5, x5, #1
    b 4b
5:  sxtw x0, w0
## r_p5.s
.option norelax
.text
    ld a3, 0(sp)
    ld a1, 16(sp)
    ld a2, 32(sp)
    ld a6, 48(sp)
    addi sp, sp, 64
    mv a4, a0
    ld a5, 0(a6)
    bltu a5, a4, 9f
    sub a5, a5, a4
    bltu a5, a2, 9f
    ld a5, 0(a1)
    bltu a5, a4, 9f
    sub a5, a5, a4
    bgeu a5, a3, 1f
9:  li a0, 3
    li a7, 94
    ecall
1:  addi a6, a6, 8
    addi a1, a1, 8
## r_i8.s
.option norelax
.text
    lui a5, 16
    bgeu a5, a4, 1f
    li a0, 3
    li a7, 94
    ecall
1:  li a0, 0
    li a5, 0
2:  bgeu a5, a4, 3f
    add a1, a2, a5
    lb a1, 0(a1)
    add a6, a3, a5
    lb a6, 0(a6)
    mul a1, a1, a6
    addw a0, a0, a1
    addi a5, a5, 1
    j 2b
3:
## x_i8.s
.intel_syntax noprefix
.text
    cmp r8, 0x10000
    jbe 1f
    mov edi, 3
    mov eax, 231
    syscall
1:  mov r10, r8
    and r10, -16
    pxor xmm3, xmm3
    xor r9d, r9d
2:  cmp r9, r10
    jae 3f
    movdqu xmm0, [rsi+r9]
    movdqu xmm1, [rdi+r9]
    movdqa xmm2, xmm0
    punpcklbw xmm2, xmm2
    psraw xmm2, 8
    movdqa xmm4, xmm1
    punpcklbw xmm4, xmm4
    psraw xmm4, 8
    pmaddwd xmm2, xmm4
    paddd xmm3, xmm2
    punpckhbw xmm0, xmm0
    psraw xmm0, 8
    punpckhbw xmm1, xmm1
    psraw xmm1, 8
    pmaddwd xmm0, xmm1
    paddd xmm3, xmm0
    add r9, 16
    jmp 2b
3:  pshufd xmm0, xmm3, 0x4e
    paddd xmm3, xmm0
    pshufd xmm0, xmm3, 0xb1
    paddd xmm3, xmm0
    movd eax, xmm3
4:  cmp r9, r8
    jae 5f
    movsx ecx, byte ptr [rsi+r9]
    movsx edx, byte ptr [rdi+r9]
    imul ecx, edx
    add eax, ecx
    inc r9
    jmp 4b
5:  movsxd rax, eax
