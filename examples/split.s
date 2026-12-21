# The code that kic emits for (split a k l r body) (split-start, split-end in kic.ki).
# Assembled with llvm-mc -triple=aarch64 / -triple=riscv64 -mattr=+a,+m,-c,-relax (and again with --defsym BARE=1
# for no operating system: its words differ where they do) and GNU as for x86-64. SZ is the size of an element (put in
# by kic; 0x12345678 on x86-64).
# r, the rest of a from k on, is put after the free address for arrays (x28 / s11 / r15), its length in the 8 bytes
# before its elements, and before them the size of the pages moved (0: copied), the free address before the split and
# the address the pages came from. When the whole pages of r are 64 KiB or more they are moved there (mremap with
# MREMAP_FIXED, the place chosen so that the elements lie at the same offset in a page) and only the bytes of the pages
# at its two ends copied; split-end copies those back, moves the pages back and maps fresh pages where they were (mmap).
# a cannot be used in body, so its pages may be away meanwhile. Else (or if mremap fails, as on a system without it),
# r is a copy, copied back at the end.
## a1.s
.text
    ldr x2, [x1]
    cmp x0, x2
    b.ls 1f
    mov x0, #3
    mov x8, #94
    svc #0
1:  sub x9, x2, x0
SZ: movz x5, #0
    add x11, x1, #8
    madd x11, x0, x5, x11
    str x0, [x1]
    mul x5, x9, x5
    mov x6, x28
.ifdef BARE
    .word 3534749703
    .word 3573751839
.else
    mrs x7, tpidr_el0
    ldr x7, [x7, #8]
.endif
    add x10, x11, #4095
    and x10, x10, #0xfffffffffffff000
    add x12, x11, x5
    and x12, x12, #0xfffffffffffff000
    sub x13, x12, x10
    cmp x13, #16, lsl #12
.ifdef BARE
    b 7f
.else
    b.lt 7f
.endif
    add x14, x6, #4095
    and x14, x14, #0xfffffffffffff000
    and x15, x11, #4095
    add x14, x14, x15
    add x14, x14, #1, lsl #12
    add x15, x14, x5
    add x15, x15, #15
    and x15, x15, #0xfffffffffffffff0
    cmp x15, x7
    b.hi 9f
    str x9, [x14, #-8]
    str x13, [x14, #-16]
    str x6, [x14, #-24]
    str x10, [x14, #-32]
    mov x2, x11
    mov x3, x14
    sub x4, x10, x11
2:  cbz x4, 3f
    ldrb w0, [x2], #1
    strb w0, [x3], #1
    sub x4, x4, #1
    b 2b
3:  mov x2, x12
    sub x3, x12, x11
    add x3, x3, x14
    add x4, x11, x5
    sub x4, x4, x12
4:  cbz x4, 5f
    ldrb w0, [x2], #1
    strb w0, [x3], #1
    sub x4, x4, #1
    b 4b
5:  sub x4, x10, x11
    add x4, x4, x14
    mov x0, x10
    mov x1, x13
    mov x2, x13
    mov x3, #3
    mov x8, #216
    svc #0
    sub x4, x10, x11
    add x4, x4, x14
    cmp x0, x4
    b.ne 7f
    mov x28, x15
    sub x0, x14, #8
    b 8f
7:  add x14, x6, #40
    add x15, x14, x5
    add x15, x15, #15
    and x15, x15, #0xfffffffffffffff0
    cmp x15, x7
    b.hi 9f
    str x9, [x14, #-8]
    str xzr, [x14, #-16]
    str x6, [x14, #-24]
    mov x28, x15
    mov x2, x11
    mov x3, x14
    lsr x4, x5, #3
10: cbz x4, 11f
    ldr x0, [x2], #8
    str x0, [x3], #8
    sub x4, x4, #1
    b 10b
11: and x4, x5, #7
12: cbz x4, 13f
    ldrb w0, [x2], #1
    strb w0, [x3], #1
    sub x4, x4, #1
    b 12b
13: sub x0, x14, #8
    b 8f
9:  mov x0, #3
.ifdef BARE
    mov x8, #94
.else
    mov x8, #93
.endif
    svc #0
8:
## a2.s
.text
    ldr x9, [x6]
    add x2, x0, x9
    str x2, [x1]
SZ: movz x5, #0
    add x11, x1, #8
    madd x11, x0, x5, x11
    mul x5, x9, x5
    add x14, x6, #8
    ldr x13, [x6, #-8]
    cbz x13, 7f
    ldr x10, [x6, #-24]
    add x12, x10, x13
    mov x2, x14
    mov x3, x11
    sub x4, x10, x11
2:  cbz x4, 3f
    ldrb w0, [x2], #1
    strb w0, [x3], #1
    sub x4, x4, #1
    b 2b
3:  sub x2, x12, x11
    add x2, x2, x14
    mov x3, x12
    add x4, x11, x5
    sub x4, x4, x12
4:  cbz x4, 5f
    ldrb w0, [x2], #1
    strb w0, [x3], #1
    sub x4, x4, #1
    b 4b
5:  sub x15, x10, x11
    add x15, x15, x14
    mov x0, x15
    mov x1, x13
    mov x2, x13
    mov x3, #3
    mov x4, x10
    mov x8, #216
    svc #0
    cmp x0, x10
    b.ne 9f
    mov x0, x15
    mov x1, x13
    mov x2, #3
    mov x3, #0x4032
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cmp x0, x15
    b.ne 9f
    b 8f
7:  mov x2, x14
    mov x3, x11
    lsr x4, x5, #3
10: cbz x4, 11f
    ldr x0, [x2], #8
    str x0, [x3], #8
    sub x4, x4, #1
    b 10b
11: and x4, x5, #7
12: cbz x4, 13f
    ldrb w0, [x2], #1
    strb w0, [x3], #1
    sub x4, x4, #1
    b 12b
13: b 8f
9:  mov x0, #3
.ifdef BARE
    mov x8, #94
.else
    mov x8, #93
.endif
    svc #0
8:  ldr x28, [x6, #-16]
    ldr x0, [sp], #16
## r1.s
.option norelax
.text
    ld a2, 0(a1)
    bgeu a2, a0, 1f
    li a0, 3
    li a7, 94
    ecall
1:  sub t0, a2, a0
SZ: addi a5, zero, 0
    addi t2, a1, 8
    mul a7, a0, a5
    add t2, t2, a7
    sd a0, 0(a1)
    mul a5, t0, a5
    mv a6, s11
.ifdef BARE
    lui t6, 0x5fe00
    slli t6, t6, 1
.else
    ld t6, 8(tp)
    nop
.endif
    addi t1, t2, 2047
    addi t1, t1, 2047
    addi t1, t1, 1
    srli t1, t1, 12
    slli t1, t1, 12
    add t3, t2, a5
    srli t3, t3, 12
    slli t3, t3, 12
    sub t4, t3, t1
    lui a7, 16
.ifdef BARE
    j 7f
.else
    blt t4, a7, 7f
.endif
    lui a7, 1
    add t5, a6, a7
    addi t5, t5, -1
    srli t5, t5, 12
    slli t5, t5, 12
    add t5, t5, a7
    slli a7, t2, 52
    srli a7, a7, 52
    add t5, t5, a7
    add a7, t5, a5
    addi a7, a7, 15
    andi a7, a7, -16
    bltu t6, a7, 9f
    sd t0, -8(t5)
    sd t4, -16(t5)
    sd a6, -24(t5)
    sd t1, -32(t5)
    mv a2, t2
    mv a3, t5
    sub a4, t1, t2
2:  beqz a4, 3f
    lb a0, 0(a2)
    sb a0, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    j 2b
3:  mv a2, t3
    sub a3, t3, t2
    add a3, a3, t5
    add a4, t2, a5
    sub a4, a4, t3
4:  beqz a4, 5f
    lb a0, 0(a2)
    sb a0, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    j 4b
5:  sub a4, t1, t2
    add a4, a4, t5
    mv a0, t1
    mv a1, t4
    mv a2, t4
    li a3, 3
    li a7, 216
    ecall
    sub a4, t1, t2
    add a4, a4, t5
    bne a0, a4, 7f
    add a7, t5, a5
    addi a7, a7, 15
    andi s11, a7, -16
    addi a0, t5, -8
    j 8f
7:  addi t5, a6, 40
    add a7, t5, a5
    addi a7, a7, 15
    andi a7, a7, -16
    bltu t6, a7, 9f
    sd t0, -8(t5)
    sd zero, -16(t5)
    sd a6, -24(t5)
    mv s11, a7
    mv a2, t2
    mv a3, t5
    srli a4, a5, 3
10: beqz a4, 11f
    ld a0, 0(a2)
    sd a0, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi a4, a4, -1
    j 10b
11: andi a4, a5, 7
12: beqz a4, 13f
    lb a0, 0(a2)
    sb a0, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    j 12b
13: addi a0, t5, -8
    j 8f
9:  li a0, 3
.ifdef BARE
    li a7, 94
.else
    li a7, 93
.endif
    ecall
8:
## r2.s
.option norelax
.text
    ld t0, 0(a6)
    add a2, a0, t0
    sd a2, 0(a1)
SZ: addi a5, zero, 0
    addi t2, a1, 8
    mul a7, a0, a5
    add t2, t2, a7
    mul a5, t0, a5
    addi t5, a6, 8
    ld t4, -8(a6)
    beqz t4, 7f
    ld t1, -24(a6)
    add t3, t1, t4
    mv a2, t5
    mv a3, t2
    sub a4, t1, t2
2:  beqz a4, 3f
    lb a0, 0(a2)
    sb a0, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    j 2b
3:  sub a2, t3, t2
    add a2, a2, t5
    mv a3, t3
    add a4, t2, a5
    sub a4, a4, t3
4:  beqz a4, 5f
    lb a0, 0(a2)
    sb a0, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    j 4b
5:  sub a0, t1, t2
    add a0, a0, t5
    mv a1, t4
    mv a2, t4
    li a3, 3
    mv a4, t1
    li a7, 216
    ecall
    bne a0, t1, 9f
    sub a0, t1, t2
    add a0, a0, t5
    mv a1, t4
    li a2, 3
    li a3, 0x4032
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    sub a4, t1, t2
    add a4, a4, t5
    bne a0, a4, 9f
    j 8f
7:  mv a2, t5
    mv a3, t2
    srli a4, a5, 3
10: beqz a4, 11f
    ld a0, 0(a2)
    sd a0, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi a4, a4, -1
    j 10b
11: andi a4, a5, 7
12: beqz a4, 13f
    lb a0, 0(a2)
    sb a0, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    j 12b
13: j 8f
9:  li a0, 3
.ifdef BARE
    li a7, 94
.else
    li a7, 93
.endif
    ecall
8:  ld s11, -16(a6)
    ld a0, 0(sp)
    addi sp, sp, 16
## x1.s
.intel_syntax noprefix
.text
    mov rsi, [rbx]
    cmp rax, rsi
    jbe 1f
    mov edi, 3
    mov eax, 231
    syscall
1:  mov rdi, rsi
    sub rdi, rax
    mov [rbx], rax
    mov r9d, 0x12345678
    imul rax, r9
    lea rsi, [rbx+rax+8]
    mov rdx, rdi
    imul rdx, r9
    mov r8, r15
    lea rcx, [rsi+4095]
    and rcx, -4096
    lea r10, [rsi+rdx]
    and r10, -4096
    mov r9, r10
    sub r9, rcx
    cmp r9, 65536
    jl 7f
    lea r12, [r8+4095]
    and r12, -4096
    mov rax, rsi
    and rax, 4095
    lea r12, [r12+rax+4096]
    lea rax, [r12+rdx+15]
    and rax, -16
    cmp rax, fs:[8]
    ja 9f
    mov [r12-8], rdi
    mov [r12-16], r9
    mov [r12-24], r8
    mov [r12-32], rcx
    mov [r12-40], rsi
    mov [r12-48], rdx
    mov [r12-56], rax
    mov rdi, r12
    sub rcx, rsi
    rep movsb
    mov rsi, r10
    mov rdi, r10
    sub rdi, [r12-40]
    add rdi, r12
    mov rcx, [r12-40]
    add rcx, [r12-48]
    sub rcx, r10
    rep movsb
    push r11
    mov rdi, [r12-32]
    mov rsi, [r12-16]
    mov rdx, rsi
    mov r10d, 3
    mov r8, rdi
    sub r8, [r12-40]
    add r8, r12
    mov eax, 25
    syscall
    pop r11
    mov rcx, [r12-32]
    sub rcx, [r12-40]
    add rcx, r12
    cmp rax, rcx
    jne 6f
    mov r15, [r12-56]
    lea rax, [r12-8]
    jmp 8f
6:  mov rdi, [r12-8]
    mov r8, [r12-24]
    mov rsi, [r12-40]
    mov rdx, [r12-48]
7:  lea r12, [r8+40]
    lea rax, [r12+rdx+15]
    and rax, -16
    cmp rax, fs:[8]
    ja 9f
    mov r15, rax
    mov [r12-8], rdi
    mov qword ptr [r12-16], 0
    mov [r12-24], r8
    mov rdi, r12
    mov rcx, rdx
    rep movsb
    lea rax, [r12-8]
    jmp 8f
9:  mov edi, 3
    mov eax, 60
    syscall
8:
## x2.s
.intel_syntax noprefix
.text
    mov rdx, [r10]
    lea rsi, [rax+rdx]
    mov [rbx], rsi
    mov r9d, 0x12345678
    imul rax, r9
    lea rdi, [rbx+rax+8]
    imul rdx, r9
    lea r12, [r10+8]
    mov r9, [r10-8]
    test r9, r9
    jz 7f
    mov rsi, r12
    mov rcx, [r12-32]
    sub rcx, rdi
    rep movsb
    mov rdi, [r12-32]
    add rdi, [r12-16]
    mov rsi, rdi
    sub rsi, [r12-40]
    add rsi, r12
    mov rcx, [r12-40]
    add rcx, [r12-48]
    sub rcx, rdi
    rep movsb
    push r11
    mov rdi, [r12-32]
    sub rdi, [r12-40]
    add rdi, r12
    mov rsi, [r12-16]
    mov rdx, rsi
    mov r10d, 3
    mov r8, [r12-32]
    mov eax, 25
    syscall
    cmp rax, [r12-32]
    jne 9f
    mov rdi, [r12-32]
    sub rdi, [r12-40]
    add rdi, r12
    mov rsi, [r12-16]
    mov edx, 3
    mov r10d, 0x4032
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    pop r11
    mov rdi, [r12-32]
    sub rdi, [r12-40]
    add rdi, r12
    cmp rax, rdi
    jne 9f
    jmp 8f
7:  mov rsi, r12
    mov rcx, rdx
    rep movsb
    jmp 8f
9:  mov edi, 3
    mov eax, 60
    syscall
8:  mov r15, [r12-24]
    mov rax, [rsp]
    add rsp, 16
