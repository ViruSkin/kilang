# The code that kic emits for dot over i8, for (dot a i b j n) for (dot a i sa si b j sb sj n) over i8 and u8 and for (dot f o t b j sb sj n) over blocks of a GGUF file (dot-i8, dot-args5, dot-q8, dot-q4, dot-gguf in kic.ki).
# Assembled with llvm-mc -triple=aarch64 / -triple=riscv64 -mattr=+a,+m,+f,-c,-relax, and GNU as for x86-64.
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
1:
    mov eax, dword ptr [0x7ffffc]
    test eax, eax
    jnz 52f
    mov r9, rcx
    mov r11, rdx
    mov r10d, 1
    mov eax, 1
    cpuid
    and ecx, 0x18000000
    cmp ecx, 0x18000000
    jne 51f
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne 51f
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz 51f
    mov r10d, 2
51: mov dword ptr [0x7ffffc], r10d
    mov eax, r10d
    mov rcx, r9
    mov rdx, r11
52: cmp eax, 2
    jne 50f
    mov r10, r8
    and r10, -32
    vpxor xmm3, xmm3, xmm3
    xor r9d, r9d
53: cmp r9, r10
    jae 54f
    vpmovsxbw ymm0, xmmword ptr [rsi+r9]
    vpmovsxbw ymm1, xmmword ptr [rdi+r9]
    vpmaddwd ymm0, ymm0, ymm1
    vpmovsxbw ymm1, xmmword ptr [rsi+r9+16]
    vpmovsxbw ymm2, xmmword ptr [rdi+r9+16]
    vpmaddwd ymm1, ymm1, ymm2
    vpaddd ymm3, ymm3, ymm0
    vpaddd ymm3, ymm3, ymm1
    add r9, 32
    jmp 53b
54: vextracti128 xmm1, ymm3, 1
    vpaddd xmm3, xmm3, xmm1
    vzeroupper
    jmp 3f
50: mov r10, r8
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
## a_q8.s
.text
    mov x4, x0
    ldr x9, [sp], #16
    ldr x10, [sp], #16
    ldr x11, [sp], #16
    ldr x12, [sp], #16
    ldr x13, [sp], #16
    ldr x14, [sp], #16
    ldr x15, [sp], #16
    ldr x1, [sp], #16
    tst x4, #31
    b.ne 9f
    lsr x5, x4, #5
    ldr x6, [x1]
    cmp x4, x6
    b.hi 9f
    sub x6, x6, x4
    cmp x15, x6
    b.hi 9f
    ldr x6, [x12]
    cmp x4, x6
    b.hi 9f
    sub x6, x6, x4
    cmp x11, x6
    b.hi 9f
    ldr x6, [x14]
    cmp x5, x6
    b.hi 9f
    sub x6, x6, x5
    cmp x13, x6
    b.hi 9f
    ldr x6, [x10]
    cmp x5, x6
    b.hi 9f
    sub x6, x6, x5
    cmp x9, x6
    b.ls 1f
9:  mov x0, #3
    mov x8, #94
    svc #0
1:  add x2, x1, #8
    add x2, x2, x15
    add x3, x12, #8
    add x3, x3, x11
    add x14, x14, #8
    add x14, x14, x13, lsl #2
    add x10, x10, #8
    add x10, x10, x9, lsl #2
    fmov s7, wzr
2:  cbz x5, 3f
    ldp q0, q1, [x2], #32
    ldp q2, q4, [x3], #32
    smull v5.8h, v0.8b, v2.8b
    smull2 v6.8h, v0.16b, v2.16b
    saddlp v3.4s, v5.8h
    sadalp v3.4s, v6.8h
    smull v5.8h, v1.8b, v4.8b
    smull2 v6.8h, v1.16b, v4.16b
    sadalp v3.4s, v5.8h
    sadalp v3.4s, v6.8h
    addv s3, v3.4s
    scvtf s3, s3
    ldr s5, [x14], #4
    ldr s6, [x10], #4
    fmul s5, s5, s6
    fmul s3, s5, s3
    fadd s7, s7, s3
    sub x5, x5, #1
    b 2b
3:  fmov w0, s7
## r_q8.s
.option norelax
.text
    mv a4, a0
    ld t0, 0(sp)
    ld t1, 16(sp)
    ld t2, 32(sp)
    ld t3, 48(sp)
    ld t4, 64(sp)
    ld t5, 80(sp)
    ld t6, 96(sp)
    ld a1, 112(sp)
    addi sp, sp, 128
    andi a5, a4, 31
    bnez a5, 9f
    srli a5, a4, 5
    ld a6, 0(a1)
    bltu a6, a4, 9f
    sub a6, a6, a4
    bltu a6, t6, 9f
    ld a6, 0(t3)
    bltu a6, a4, 9f
    sub a6, a6, a4
    bltu a6, t2, 9f
    ld a6, 0(t5)
    bltu a6, a5, 9f
    sub a6, a6, a5
    bltu a6, t4, 9f
    ld a6, 0(t1)
    bltu a6, a5, 9f
    sub a6, a6, a5
    bgeu a6, t0, 1f
9:  li a0, 3
    li a7, 94
    ecall
1:  addi a2, a1, 8
    add a2, a2, t6
    addi a3, t3, 8
    add a3, a3, t2
    slli t4, t4, 2
    addi t5, t5, 8
    add t5, t5, t4
    slli t0, t0, 2
    addi t1, t1, 8
    add t1, t1, t0
    fmv.w.x ft3, zero
2:  beqz a5, 3f
    li a6, 32
    li a0, 0
4:  lb a7, 0(a2)
    lb t0, 0(a3)
    mul a7, a7, t0
    addw a0, a0, a7
    addi a2, a2, 1
    addi a3, a3, 1
    addi a6, a6, -1
    bnez a6, 4b
    fcvt.s.w ft0, a0
    flw ft1, 0(t5)
    flw ft2, 0(t1)
    fmul.s ft1, ft1, ft2
    fmul.s ft0, ft1, ft0
    fadd.s ft3, ft3, ft0
    addi t5, t5, 4
    addi t1, t1, 4
    addi a5, a5, -1
    j 2b
3:  fmv.x.w a0, ft3
    slli a0, a0, 32
    srli a0, a0, 32
## x_q8.s
.intel_syntax noprefix
.text
    mov r8, rax
    mov r9, [rsp]
    mov r10, [rsp+16]
    mov r11, [rsp+32]
    mov r12, [rsp+48]
    mov rcx, [rsp+64]
    mov rdx, [rsp+80]
    mov rbx, [rsp+96]
    mov rdi, [rsp+112]
    add rsp, 128
    test r8, 31
    jnz 9f
    mov rsi, r8
    shr rsi, 5
    mov rax, [rdi]
    cmp r8, rax
    ja 9f
    sub rax, r8
    cmp rbx, rax
    ja 9f
    mov rax, [r12]
    cmp r8, rax
    ja 9f
    sub rax, r8
    cmp r11, rax
    ja 9f
    mov rax, [rdx]
    cmp rsi, rax
    ja 9f
    sub rax, rsi
    cmp rcx, rax
    ja 9f
    mov rax, [r10]
    cmp rsi, rax
    ja 9f
    sub rax, rsi
    cmp r9, rax
    jbe 1f
9:  mov edi, 3
    mov eax, 231
    syscall
1:  lea rdi, [rdi+rbx+8]
    lea r12, [r12+r11+8]
    lea rdx, [rdx+rcx*4+8]
    lea r10, [r10+r9*4+8]
    mov eax, dword ptr [0x7ffffc]
    test eax, eax
    jnz 52f
    mov r9, rcx
    mov r11, rdx
    mov r8d, 1
    mov eax, 1
    cpuid
    and ecx, 0x18000000
    cmp ecx, 0x18000000
    jne 51f
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne 51f
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz 51f
    mov r8d, 2
51: mov dword ptr [0x7ffffc], r8d
    mov eax, r8d
    mov rcx, r9
    mov rdx, r11
52: cmp eax, 2
    jne 50f
    vxorps xmm7, xmm7, xmm7
    test rsi, rsi
    jz 54f
53:
    vpmovsxbw ymm0, xmmword ptr [rdi]
    vpmovsxbw ymm1, xmmword ptr [r12]
    vpmaddwd ymm0, ymm0, ymm1
    vpmovsxbw ymm1, xmmword ptr [rdi+16]
    vpmovsxbw ymm2, xmmword ptr [r12+16]
    vpmaddwd ymm1, ymm1, ymm2
    vpaddd ymm0, ymm0, ymm1
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
    vmovss xmm5, dword ptr [rdx]
    vmulss xmm5, xmm5, dword ptr [r10]
    vcvtdq2ps xmm0, xmm0
    vmulss xmm0, xmm0, xmm5
    vaddss xmm7, xmm7, xmm0
    add rdi, 32
    add r12, 32
    add rdx, 4
    add r10, 4
    dec rsi
    jnz 53b
54: vmovd eax, xmm7
    vzeroupper
    jmp 59f
50: xorps xmm7, xmm7
2:  test rsi, rsi
    jz 3f
    pxor xmm3, xmm3
    movdqu xmm0, [rdi]
    movdqu xmm1, [r12]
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
    movdqu xmm0, [rdi+16]
    movdqu xmm1, [r12+16]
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
    pshufd xmm0, xmm3, 0x4e
    paddd xmm3, xmm0
    pshufd xmm0, xmm3, 0xb1
    paddd xmm3, xmm0
    cvtdq2ps xmm3, xmm3
    movss xmm5, [rdx]
    movss xmm6, [r10]
    mulss xmm5, xmm6
    mulss xmm3, xmm5
    addss xmm7, xmm3
    add rdi, 32
    add r12, 32
    add rdx, 4
    add r10, 4
    dec rsi
    jmp 2b
3:  movd eax, xmm7
59:
## a_q4.s
.text
    mov x4, x0
    ldr x9, [sp], #16
    ldr x10, [sp], #16
    ldr x11, [sp], #16
    ldr x12, [sp], #16
    ldr x13, [sp], #16
    ldr x14, [sp], #16
    ldr x15, [sp], #16
    ldr x1, [sp], #16
    tst x4, #31
    b.ne 9f
    tst x15, #1
    b.ne 9f
    lsr x5, x4, #5
    lsr x16, x15, #1
    ldr x6, [x1]
    cmp x16, x6
    b.hi 9f
    sub x6, x6, x16
    cmp x6, x4, lsr #1
    b.lo 9f
    ldr x6, [x12]
    cmp x4, x6
    b.hi 9f
    sub x6, x6, x4
    cmp x11, x6
    b.hi 9f
    ldr x6, [x14]
    cmp x5, x6
    b.hi 9f
    sub x6, x6, x5
    cmp x13, x6
    b.hi 9f
    ldr x6, [x10]
    cmp x5, x6
    b.hi 9f
    sub x6, x6, x5
    cmp x9, x6
    b.ls 1f
9:  mov x0, #3
    mov x8, #94
    svc #0
1:  add x2, x1, #8
    add x2, x2, x16
    add x3, x12, #8
    add x3, x3, x11
    add x14, x14, #8
    add x14, x14, x13, lsl #2
    add x10, x10, #8
    add x10, x10, x9, lsl #2
    fmov s7, wzr
2:  cbz x5, 3f
    ldr q0, [x2], #16
    ldp q2, q4, [x3], #32
    movi v5.16b, #15
    and v1.16b, v0.16b, v5.16b
    ushr v0.16b, v0.16b, #4
    movi v5.16b, #8
    sub v1.16b, v1.16b, v5.16b
    sub v0.16b, v0.16b, v5.16b
    smull v5.8h, v1.8b, v2.8b
    smull2 v6.8h, v1.16b, v2.16b
    saddlp v3.4s, v5.8h
    sadalp v3.4s, v6.8h
    smull v5.8h, v0.8b, v4.8b
    smull2 v6.8h, v0.16b, v4.16b
    sadalp v3.4s, v5.8h
    sadalp v3.4s, v6.8h
    addv s3, v3.4s
    scvtf s3, s3
    ldr s5, [x14], #4
    ldr s6, [x10], #4
    fmul s5, s5, s6
    fmul s3, s5, s3
    fadd s7, s7, s3
    sub x5, x5, #1
    b 2b
3:  fmov w0, s7
## r_q4.s
.option norelax
.text
    mv a4, a0
    ld t0, 0(sp)
    ld t1, 16(sp)
    ld t2, 32(sp)
    ld t3, 48(sp)
    ld t4, 64(sp)
    ld t5, 80(sp)
    ld t6, 96(sp)
    ld a1, 112(sp)
    addi sp, sp, 128
    andi a5, a4, 31
    bnez a5, 9f
    andi a5, t6, 1
    bnez a5, 9f
    srli a5, a4, 5
    srli t6, t6, 1
    ld a6, 0(a1)
    bltu a6, t6, 9f
    sub a6, a6, t6
    srli a7, a4, 1
    bltu a6, a7, 9f
    ld a6, 0(t3)
    bltu a6, a4, 9f
    sub a6, a6, a4
    bltu a6, t2, 9f
    ld a6, 0(t5)
    bltu a6, a5, 9f
    sub a6, a6, a5
    bltu a6, t4, 9f
    ld a6, 0(t1)
    bltu a6, a5, 9f
    sub a6, a6, a5
    bgeu a6, t0, 1f
9:  li a0, 3
    li a7, 94
    ecall
1:  addi a2, a1, 8
    add a2, a2, t6
    addi a3, t3, 8
    add a3, a3, t2
    slli t4, t4, 2
    addi t5, t5, 8
    add t5, t5, t4
    slli t0, t0, 2
    addi t1, t1, 8
    add t1, t1, t0
    fmv.w.x ft3, zero
2:  beqz a5, 3f
    li a6, 16
    li a0, 0
4:  lbu a7, 0(a2)
    andi t0, a7, 15
    addi t0, t0, -8
    lb t2, 0(a3)
    mul t0, t0, t2
    addw a0, a0, t0
    srli a7, a7, 4
    addi a7, a7, -8
    lb t2, 16(a3)
    mul a7, a7, t2
    addw a0, a0, a7
    addi a2, a2, 1
    addi a3, a3, 1
    addi a6, a6, -1
    bnez a6, 4b
    addi a3, a3, 16
    fcvt.s.w ft0, a0
    flw ft1, 0(t5)
    flw ft2, 0(t1)
    fmul.s ft1, ft1, ft2
    fmul.s ft0, ft1, ft0
    fadd.s ft3, ft3, ft0
    addi t5, t5, 4
    addi t1, t1, 4
    addi a5, a5, -1
    j 2b
3:  fmv.x.w a0, ft3
    slli a0, a0, 32
    srli a0, a0, 32
## x_q4.s
.intel_syntax noprefix
.text
    mov r8, rax
    mov r9, [rsp]
    mov r10, [rsp+16]
    mov r11, [rsp+32]
    mov r12, [rsp+48]
    mov rcx, [rsp+64]
    mov rdx, [rsp+80]
    mov rbx, [rsp+96]
    mov rdi, [rsp+112]
    add rsp, 128
    test r8, 31
    jnz 9f
    test rbx, 1
    jnz 9f
    mov rsi, r8
    shr rsi, 5
    shr rbx, 1
    mov rax, [rdi]
    cmp rbx, rax
    ja 9f
    sub rax, rbx
    add rax, rax
    cmp r8, rax
    ja 9f
    mov rax, [r12]
    cmp r8, rax
    ja 9f
    sub rax, r8
    cmp r11, rax
    ja 9f
    mov rax, [rdx]
    cmp rsi, rax
    ja 9f
    sub rax, rsi
    cmp rcx, rax
    ja 9f
    mov rax, [r10]
    cmp rsi, rax
    ja 9f
    sub rax, rsi
    cmp r9, rax
    jbe 1f
9:  mov edi, 3
    mov eax, 231
    syscall
1:  lea rdi, [rdi+rbx+8]
    lea r12, [r12+r11+8]
    lea rdx, [rdx+rcx*4+8]
    lea r10, [r10+r9*4+8]
    mov eax, dword ptr [0x7ffffc]
    test eax, eax
    jnz 52f
    mov r9, rcx
    mov r11, rdx
    mov r8d, 1
    mov eax, 1
    cpuid
    and ecx, 0x18000000
    cmp ecx, 0x18000000
    jne 51f
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne 51f
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz 51f
    mov r8d, 2
51: mov dword ptr [0x7ffffc], r8d
    mov eax, r8d
    mov rcx, r9
    mov rdx, r11
52: cmp eax, 2
    jne 50f
    vxorps xmm7, xmm7, xmm7
    mov eax, 0x0f0f0f0f
    vmovd xmm8, eax
    vpbroadcastd ymm8, xmm8
    mov eax, 0x00010001
    vmovd xmm10, eax
    vpbroadcastd ymm10, xmm10
    mov eax, 0x08080808
    vmovd xmm9, eax
    vpbroadcastd ymm9, xmm9
    test rsi, rsi
    jz 54f
53:
    vmovdqu xmm0, xmmword ptr [rdi]
    vpsrlw xmm1, xmm0, 4
    vinserti128 ymm0, ymm0, xmm1, 1
    vpand ymm0, ymm0, ymm8
    vmovdqu ymm1, ymmword ptr [r12]
    vpmaddubsw ymm0, ymm0, ymm1
    vpmaddubsw ymm1, ymm9, ymm1
    vpsubw ymm0, ymm0, ymm1
    vpmaddwd ymm0, ymm0, ymm10
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
    vmovss xmm5, dword ptr [rdx]
    vmulss xmm5, xmm5, dword ptr [r10]
    vcvtdq2ps xmm0, xmm0
    vmulss xmm0, xmm0, xmm5
    vaddss xmm7, xmm7, xmm0
    add rdi, 16
    add r12, 32
    add rdx, 4
    add r10, 4
    dec rsi
    jnz 53b
54: vmovd eax, xmm7
    vzeroupper
    jmp 59f
50: xorps xmm7, xmm7
    mov eax, 0x0f0f0f0f
    movd xmm8, eax
    pshufd xmm8, xmm8, 0
    mov eax, 0x08080808
    movd xmm9, eax
    pshufd xmm9, xmm9, 0
2:  test rsi, rsi
    jz 3f
    pxor xmm3, xmm3
    movdqu xmm0, [rdi]
    movdqa xmm10, xmm0
    psrlw xmm10, 4
    pand xmm10, xmm8
    psubb xmm10, xmm9
    pand xmm0, xmm8
    psubb xmm0, xmm9
    movdqu xmm1, [r12]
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
    movdqa xmm0, xmm10
    movdqu xmm1, [r12+16]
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
    pshufd xmm0, xmm3, 0x4e
    paddd xmm3, xmm0
    pshufd xmm0, xmm3, 0xb1
    paddd xmm3, xmm0
    cvtdq2ps xmm3, xmm3
    movss xmm5, [rdx]
    movss xmm6, [r10]
    mulss xmm5, xmm6
    mulss xmm3, xmm5
    addss xmm7, xmm3
    add rdi, 16
    add r12, 32
    add rdx, 4
    add r10, 4
    dec rsi
    jmp 2b
3:  movd eax, xmm7
59:
## a_gg.s
.text
    mov x4, x0
    ldr x9, [sp], #16
    ldr x10, [sp], #16
    ldr x11, [sp], #16
    ldr x12, [sp], #16
    ldr x13, [sp], #16
    ldr x15, [sp], #16
    ldr x1, [sp], #16
    tst x4, #31
    b.ne 9f
    mov x14, #18
    cmp x13, #2
    b.eq 7f
    mov x14, #20
    cmp x13, #3
    b.eq 7f
    mov x14, #34
    cmp x13, #8
    b.ne 9f
7:  lsr x5, x4, #5
    ldr x6, [x12]
    cmp x4, x6
    b.hi 9f
    sub x6, x6, x4
    cmp x11, x6
    b.hi 9f
    ldr x6, [x10]
    cmp x5, x6
    b.hi 9f
    sub x6, x6, x5
    cmp x9, x6
    b.hi 9f
    mul x16, x5, x14
    ldr x6, [x1]
    cmp x16, x6
    b.hi 9f
    sub x6, x6, x16
    cmp x15, x6
    b.ls 1f
9:  mov x0, #3
    mov x8, #94
    svc #0
1:  add x2, x1, x15
    add x2, x2, #8
    add x3, x12, x11
    add x3, x3, #8
    lsl x9, x9, #2
    add x10, x10, x9
    add x10, x10, #8
PIECE:
    movi v16.16b, #8
    cmp x13, #2
    b.eq 7f
    movi v16.16b, #0
7:
    movi v17.16b, #15
    fmov s7, wzr
2:  cbz x5, 3f
    ldp q2, q4, [x3], #32
    cmp x13, #8
    b.eq 5f
    add x6, x2, x14
    ldur q0, [x6, #-16]
    and v1.16b, v0.16b, v17.16b
    ushr v0.16b, v0.16b, #4
    sub v1.16b, v1.16b, v16.16b
    sub v0.16b, v0.16b, v16.16b
    b 6f
5:  ldur q1, [x2, #2]
    ldur q0, [x2, #18]
6:  smull v5.8h, v1.8b, v2.8b
    smull2 v6.8h, v1.16b, v2.16b
    saddlp v3.4s, v5.8h
    sadalp v3.4s, v6.8h
    smull v5.8h, v0.8b, v4.8b
    smull2 v6.8h, v0.16b, v4.16b
    sadalp v3.4s, v5.8h
    sadalp v3.4s, v6.8h
    addv s3, v3.4s
    scvtf s3, s3
    ldr h5, [x2]
    fcvt s5, h5
    ldr s6, [x10], #4
    cmp x13, #3
    b.eq 8f
    fmul s5, s5, s6
    fmul s3, s5, s3
0:  fadd s7, s7, s3
    add x2, x2, x14
    sub x5, x5, #1
    b 2b
8:  fmul s3, s5, s3
    saddlp v2.8h, v2.16b
    sadalp v2.8h, v4.16b
    saddlv s2, v2.8h
    scvtf s2, s2
    ldr h5, [x2, #2]
    fcvt s5, h5
    fmul s5, s5, s2
    fadd s3, s3, s5
    fmul s3, s6, s3
    b 0b
3:  fmov w0, s7
## r_gg.s
.option norelax
.text
    mv a4, a0
    ld t0, 0(sp)
    ld t1, 16(sp)
    ld t2, 32(sp)
    ld t3, 48(sp)
    ld t4, 64(sp)
    ld t6, 80(sp)
    ld a1, 96(sp)
    addi sp, sp, 112
    andi a5, a4, 31
    bnez a5, 9f
    li t5, 18
    li a5, 2
    beq t4, a5, 7f
    li t5, 20
    li a5, 3
    beq t4, a5, 7f
    li t5, 34
    li a5, 8
    bne t4, a5, 9f
7:  srli a5, a4, 5
    ld a6, 0(t3)
    bltu a6, a4, 9f
    sub a6, a6, a4
    bltu a6, t2, 9f
    ld a6, 0(t1)
    bltu a6, a5, 9f
    sub a6, a6, a5
    bltu a6, t0, 9f
    mul a7, a5, t5
    ld a6, 0(a1)
    bltu a6, a7, 9f
    sub a6, a6, a7
    bgeu a6, t6, 1f
9:  li a0, 3
    li a7, 94
    ecall
1:  add a2, a1, t6
    addi a2, a2, 8
    add a3, t3, t2
    addi a3, a3, 8
    slli t0, t0, 2
    add t1, t1, t0
    addi t1, t1, 8
PIECE:
    fmv.w.x ft3, zero
    lui a6, 0x77800
    fmv.w.x ft4, a6
2:  beqz a5, 3f
    lbu a6, 0(a2)
    lb a7, 1(a2)
    slli a7, a7, 8
    or a7, a7, a6
    slli a6, a7, 49
    srli a6, a6, 36
    fmv.w.x ft1, a6
    fmul.s ft1, ft1, ft4
    lui t0, 0xf800
    bltu a6, t0, 4f
    lui t0, 0x7f800
    or a6, a6, t0
    fmv.w.x ft1, a6
4:  fmv.w.x ft2, a7
    fsgnj.s ft1, ft1, ft2
    li a0, 0
    li t0, 8
    beq t4, t0, 5f
    add a1, a2, t5
    addi a1, a1, -16
    li a6, 16
    li t3, 8
    li t0, 2
    beq t4, t0, 4f
    li t3, 0
4:  lbu a7, 0(a1)
    andi t0, a7, 15
    sub t0, t0, t3
    lb t2, 0(a3)
    mul t0, t0, t2
    addw a0, a0, t0
    srli a7, a7, 4
    sub a7, a7, t3
    lb t2, 16(a3)
    mul a7, a7, t2
    addw a0, a0, a7
    addi a1, a1, 1
    addi a3, a3, 1
    addi a6, a6, -1
    bnez a6, 4b
    addi a3, a3, 16
    j 6f
5:  addi a1, a2, 2
    li a6, 32
4:  lb a7, 0(a1)
    lb t0, 0(a3)
    mul a7, a7, t0
    addw a0, a0, a7
    addi a1, a1, 1
    addi a3, a3, 1
    addi a6, a6, -1
    bnez a6, 4b
6:  fcvt.s.w ft0, a0
    flw ft2, 0(t1)
    li t0, 3
    beq t4, t0, 8f
    fmul.s ft1, ft1, ft2
    fmul.s ft0, ft1, ft0
0:  fadd.s ft3, ft3, ft0
    add a2, a2, t5
    addi t1, t1, 4
    addi a5, a5, -1
    j 2b
8:  fmul.s ft0, ft1, ft0
    li a0, 0
    li a6, 32
4:  addi a3, a3, -1
    lb t0, 0(a3)
    addw a0, a0, t0
    addi a6, a6, -1
    bnez a6, 4b
    addi a3, a3, 32
    lbu a6, 2(a2)
    lb a7, 3(a2)
    slli a7, a7, 8
    or a7, a7, a6
    slli a6, a7, 49
    srli a6, a6, 36
    fmv.w.x ft1, a6
    fmul.s ft1, ft1, ft4
    lui t0, 0xf800
    bltu a6, t0, 4f
    lui t0, 0x7f800
    or a6, a6, t0
    fmv.w.x ft1, a6
4:  slli a7, a7, 16
    fmv.w.x ft5, a7
    fsgnj.s ft1, ft1, ft5
    fcvt.s.w ft5, a0
    fmul.s ft1, ft1, ft5
    fadd.s ft0, ft0, ft1
    fmul.s ft0, ft2, ft0
    j 0b
3:  fmv.x.w a0, ft3
    slli a0, a0, 32
    srli a0, a0, 32
## x_gg.s
.intel_syntax noprefix
.text
    mov r8, rax
    mov r9, [rsp]
    mov r10, [rsp+16]
    mov r11, [rsp+32]
    mov r12, [rsp+48]
    mov rdx, [rsp+64]
    mov rbx, [rsp+80]
    mov rdi, [rsp+96]
    add rsp, 112
    test r8, 31
    jnz 9f
    mov ecx, 18
    cmp rdx, 2
    je 7f
    mov ecx, 20
    cmp rdx, 3
    je 7f
    mov ecx, 34
    cmp rdx, 8
    jne 9f
7:  mov rsi, r8
    shr rsi, 5
    mov rax, [r12]
    cmp r8, rax
    ja 9f
    sub rax, r8
    cmp r11, rax
    ja 9f
    mov rax, [r10]
    cmp rsi, rax
    ja 9f
    sub rax, rsi
    cmp r9, rax
    ja 9f
    mov r8, rsi
    imul r8, rcx
    mov rax, [rdi]
    cmp r8, rax
    ja 9f
    sub rax, r8
    cmp rbx, rax
    jbe 1f
9:  mov edi, 3
    mov eax, 231
    syscall
1:  lea rdi, [rdi+rbx+8]
    lea r12, [r12+r11+8]
    lea r10, [r10+r9*4+8]
    xor eax, eax
    cmp edx, 2
    jne 77f
    mov eax, 0x08080808
77: movd xmm9, eax
    pshufd xmm9, xmm9, 0
    mov eax, dword ptr [0x7ffffc]
    test eax, eax
    jnz 52f
    mov r9, rcx
    mov r11, rdx
    mov r8d, 1
    mov eax, 1
    cpuid
    and ecx, 0x18000000
    cmp ecx, 0x18000000
    jne 51f
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne 51f
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz 51f
    mov r8d, 2
51: mov dword ptr [0x7ffffc], r8d
    mov eax, r8d
    mov rcx, r9
    mov rdx, r11
52: cmp eax, 2
    jne 50f
    vxorps xmm7, xmm7, xmm7
    mov eax, 0x0f0f0f0f
    vmovd xmm8, eax
    vpbroadcastd ymm8, xmm8
    mov eax, 0x00010001
    vmovd xmm10, eax
    vpbroadcastd ymm10, xmm10
    vpbroadcastb ymm9, xmm9
    vpcmpeqb ymm11, ymm11, ymm11
    vpabsb ymm11, ymm11
    test rsi, rsi
    jz 54f
    cmp edx, 8
    je 55f
    cmp edx, 3
    je 56f
53:
    vmovdqu xmm0, xmmword ptr [rdi+2]
    vpsrlw xmm1, xmm0, 4
    vinserti128 ymm0, ymm0, xmm1, 1
    vpand ymm0, ymm0, ymm8
    vmovdqu ymm1, ymmword ptr [r12]
    vpmaddubsw ymm0, ymm0, ymm1
    vpmaddubsw ymm1, ymm9, ymm1
    vpsubw ymm0, ymm0, ymm1
    vpmaddwd ymm0, ymm0, ymm10
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
    vmovd xmm5, dword ptr [rdi]
    vcvtph2ps xmm5, xmm5
    vmulss xmm5, xmm5, dword ptr [r10]
    vcvtdq2ps xmm0, xmm0
    vmulss xmm0, xmm0, xmm5
    vaddss xmm7, xmm7, xmm0
    add rdi, rcx
    add r12, 32
    add r10, 4
    dec rsi
    jnz 53b
    jmp 54f
55:
    vpmovsxbw ymm0, xmmword ptr [rdi+2]
    vpmovsxbw ymm1, xmmword ptr [r12]
    vpmaddwd ymm0, ymm0, ymm1
    vpmovsxbw ymm1, xmmword ptr [rdi+18]
    vpmovsxbw ymm2, xmmword ptr [r12+16]
    vpmaddwd ymm1, ymm1, ymm2
    vpaddd ymm0, ymm0, ymm1
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
    vmovd xmm5, dword ptr [rdi]
    vcvtph2ps xmm5, xmm5
    vmulss xmm5, xmm5, dword ptr [r10]
    vcvtdq2ps xmm0, xmm0
    vmulss xmm0, xmm0, xmm5
    vaddss xmm7, xmm7, xmm0
    add rdi, rcx
    add r12, 32
    add r10, 4
    dec rsi
    jnz 55b
    jmp 54f
56:
    vmovdqu xmm0, xmmword ptr [rdi+4]
    vpsrlw xmm1, xmm0, 4
    vinserti128 ymm0, ymm0, xmm1, 1
    vpand ymm0, ymm0, ymm8
    vmovdqu ymm1, ymmword ptr [r12]
    vpmaddubsw ymm0, ymm0, ymm1
    vpmaddubsw ymm3, ymm11, ymm1
    vpmaddwd ymm3, ymm3, ymm10
    vpmaddwd ymm0, ymm0, ymm10
    vextracti128 xmm1, ymm0, 1
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0x4e
    vpaddd xmm0, xmm0, xmm1
    vpshufd xmm1, xmm0, 0xb1
    vpaddd xmm0, xmm0, xmm1
    vextracti128 xmm1, ymm3, 1
    vpaddd xmm3, xmm3, xmm1
    vpshufd xmm1, xmm3, 0x4e
    vpaddd xmm3, xmm3, xmm1
    vpshufd xmm1, xmm3, 0xb1
    vpaddd xmm3, xmm3, xmm1
    vmovd xmm5, dword ptr [rdi]
    vcvtph2ps xmm5, xmm5
    vcvtdq2ps xmm0, xmm0
    vcvtdq2ps xmm3, xmm3
    vmulss xmm0, xmm0, xmm5
    vmovshdup xmm6, xmm5
    vmulss xmm3, xmm6, xmm3
    vaddss xmm0, xmm0, xmm3
    vmulss xmm0, xmm0, dword ptr [r10]
    vaddss xmm7, xmm7, xmm0
    add rdi, rcx
    add r12, 32
    add r10, 4
    dec rsi
    jnz 56b
54: vmovd eax, xmm7
    vzeroupper
    jmp 59f
50: xorps xmm7, xmm7
    mov eax, 0x0f0f0f0f
    movd xmm8, eax
    pshufd xmm8, xmm8, 0
    mov eax, 0x77800000
    movd xmm11, eax
2:  test rsi, rsi
    jz 3f
    movzx eax, word ptr [rdi]
    movsx ebx, ax
    and eax, 0x7fff
    shl eax, 13
    movd xmm5, eax
    mulss xmm5, xmm11
    cmp eax, 0x0f800000
    jb 4f
    or eax, 0x7f800000
    movd xmm5, eax
4:  and ebx, 0x80000000
    movd xmm6, ebx
    orps xmm5, xmm6
    cmp edx, 8
    je 5f
    movdqu xmm0, [rdi+rcx-16]
    movdqa xmm10, xmm0
    psrlw xmm10, 4
    pand xmm10, xmm8
    psubb xmm10, xmm9
    pand xmm0, xmm8
    psubb xmm0, xmm9
    jmp 6f
5:  movdqu xmm0, [rdi+2]
    movdqu xmm10, [rdi+18]
6:  movdqu xmm1, [r12]
    movdqa xmm3, xmm0
    punpcklbw xmm3, xmm3
    psraw xmm3, 8
    movdqa xmm4, xmm1
    punpcklbw xmm4, xmm4
    psraw xmm4, 8
    pmaddwd xmm3, xmm4
    punpckhbw xmm0, xmm0
    psraw xmm0, 8
    punpckhbw xmm1, xmm1
    psraw xmm1, 8
    pmaddwd xmm0, xmm1
    paddd xmm3, xmm0
    movdqu xmm1, [r12+16]
    movdqa xmm2, xmm10
    punpcklbw xmm2, xmm2
    psraw xmm2, 8
    movdqa xmm4, xmm1
    punpcklbw xmm4, xmm4
    psraw xmm4, 8
    pmaddwd xmm2, xmm4
    paddd xmm3, xmm2
    punpckhbw xmm10, xmm10
    psraw xmm10, 8
    punpckhbw xmm1, xmm1
    psraw xmm1, 8
    pmaddwd xmm10, xmm1
    paddd xmm3, xmm10
    pshufd xmm0, xmm3, 0x4e
    paddd xmm3, xmm0
    pshufd xmm0, xmm3, 0xb1
    paddd xmm3, xmm0
    cvtdq2ps xmm3, xmm3
    movss xmm6, [r10]
    cmp edx, 3
    je 8f
    mulss xmm5, xmm6
    mulss xmm3, xmm5
    addss xmm7, xmm3
0:  add rdi, rcx
    add r12, 32
    add r10, 4
    dec rsi
    jmp 2b
8:  mulss xmm3, xmm5
    mov eax, 0x80808080
    movd xmm4, eax
    pshufd xmm4, xmm4, 0
    pxor xmm2, xmm2
    movdqu xmm0, [r12]
    movdqu xmm1, [r12+16]
    pxor xmm0, xmm4
    pxor xmm1, xmm4
    psadbw xmm0, xmm2
    psadbw xmm1, xmm2
    paddd xmm0, xmm1
    pshufd xmm1, xmm0, 0x4e
    paddd xmm0, xmm1
    movd eax, xmm0
    sub eax, 4096
    cvtsi2ss xmm0, eax
    movzx eax, word ptr [rdi+2]
    movsx ebx, ax
    and eax, 0x7fff
    shl eax, 13
    movd xmm5, eax
    mulss xmm5, xmm11
    cmp eax, 0x0f800000
    jb 4f
    or eax, 0x7f800000
    movd xmm5, eax
4:  and ebx, 0x80000000
    movd xmm4, ebx
    orps xmm5, xmm4
    mulss xmm5, xmm0
    addss xmm3, xmm5
    mulss xmm3, xmm6
    addss xmm7, xmm3
    jmp 0b
3:  movd eax, xmm7
59:
