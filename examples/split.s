# The code that kic emits for (split a k l r body) (split-start, split-end in kic.ki).
# Assembled with llvm-mc -triple=aarch64 / -triple=riscv64 -mattr=+a,+m,-c,-relax (and again with --defsym BARE=1
# for no operating system: its words differ where they do) and GNU as for x86-64. The size of an element is in
# x4 / a4 (0x12345678 in the code for x86-64).
# r, the rest of a from k on, is put after the free address for arrays (x28 / s11 / r15), its length in the 8 bytes
# before its elements, and before them the size of the pages moved (0: copied) and the free address before the split.
# A copy, of x16 / t0 bytes from x2 / a2 on to x3 / a3 on, is a piece of its own that ends with x17 / t1 at 0: 8 bytes at a time where it can. When the whole pages of r are 64 KiB or more they are moved there (mremap with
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
    str x0, [x1]
    mul x5, x0, x4
    add x11, x1, x5
    add x11, x11, #8
    mul x5, x9, x4
    mov x6, x28
.ifndef BARE
    add x10, x11, #4095
    and x10, x10, #0xfffffffffffff000
    add x12, x11, x5
    and x12, x12, #0xfffffffffffff000
    sub x13, x12, x10
    cmp x13, #16, lsl #12
    b.lt 7f
    add x14, x6, #4095
    and x14, x14, #0xfffffffffffff000
    and x15, x11, #4095
    add x14, x14, x15
    add x14, x14, #1, lsl #12
    add x15, x14, x5
    add x15, x15, #15
    and x15, x15, #0xfffffffffffffff0
.ifdef BARE
    .word 3534764551
    .word 4181737703
.else
    mrs x7, tpidr_el0
    ldr x7, [x7, #8]
.endif
    cmp x15, x7
    b.hi 9f
    str x9, [x14, #-8]
    str x13, [x14, #-16]
    str x6, [x14, #-24]
    mov x2, x11
    mov x3, x14
    sub x16, x10, x11
    sub x17, x3, x2
    lsr x17, x17, #3
    cbz x17, 22f
21: lsr x17, x16, #3
    cbz x17, 22f
    ldr x17, [x2], #8
    str x17, [x3], #8
    sub x16, x16, #8
    b 21b
22: cbz x16, 23f
    ldrb w17, [x2], #1
    strb w17, [x3], #1
    sub x16, x16, #1
    b 22b
23: mov x17, #0
    mov x2, x12
    sub x3, x12, x11
    add x3, x3, x14
    add x16, x11, x5
    sub x16, x16, x12
    sub x17, x3, x2
    lsr x17, x17, #3
    cbz x17, 22f
21: lsr x17, x16, #3
    cbz x17, 22f
    ldr x17, [x2], #8
    str x17, [x3], #8
    sub x16, x16, #8
    b 21b
22: cbz x16, 23f
    ldrb w17, [x2], #1
    strb w17, [x3], #1
    sub x16, x16, #1
    b 22b
23: mov x17, #0
    mov x0, x10
    mov x1, x13
    mov x2, x13
    mov x3, #3
    sub x4, x10, x11
    add x4, x4, x14
    mov x8, #216
    svc #0
    sub x4, x10, x11
    add x4, x4, x14
    cmp x0, x4
    b.ne 6f
    mov x28, x15
    sub x0, x14, #8
    b 8f
6:  ldr x9, [x14, #-8]
    ldr x6, [x14, #-24]
.endif
7:  add x14, x6, #40
    add x15, x14, x5
    add x15, x15, #15
    and x15, x15, #0xfffffffffffffff0
.ifdef BARE
    .word 3534764551
    .word 4181737703
.else
    mrs x7, tpidr_el0
    ldr x7, [x7, #8]
.endif
    cmp x15, x7
    b.hi 9f
    str x9, [x14, #-8]
    str xzr, [x14, #-16]
    str x6, [x14, #-24]
    mov x28, x15
    mov x2, x11
    mov x3, x14
    mov x16, x5
    sub x17, x3, x2
    lsr x17, x17, #3
    cbz x17, 22f
21: lsr x17, x16, #3
    cbz x17, 22f
    ldr x17, [x2], #8
    str x17, [x3], #8
    sub x16, x16, #8
    b 21b
22: cbz x16, 23f
    ldrb w17, [x2], #1
    strb w17, [x3], #1
    sub x16, x16, #1
    b 22b
23: mov x17, #0
    sub x0, x14, #8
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
    mul x5, x0, x4
    add x11, x1, x5
    add x11, x11, #8
    mul x5, x9, x4
    add x14, x6, #8
.ifndef BARE
    ldr x13, [x6, #-8]
    cbz x13, 7f
    add x10, x11, #4095
    and x10, x10, #0xfffffffffffff000
    mov x2, x14
    mov x3, x11
    sub x16, x10, x11
    sub x17, x3, x2
    lsr x17, x17, #3
    cbz x17, 22f
21: lsr x17, x16, #3
    cbz x17, 22f
    ldr x17, [x2], #8
    str x17, [x3], #8
    sub x16, x16, #8
    b 21b
22: cbz x16, 23f
    ldrb w17, [x2], #1
    strb w17, [x3], #1
    sub x16, x16, #1
    b 22b
23: mov x17, #0
    add x12, x10, x13
    mov x3, x12
    sub x2, x12, x11
    add x2, x2, x14
    add x16, x11, x5
    sub x16, x16, x12
    sub x17, x3, x2
    lsr x17, x17, #3
    cbz x17, 22f
21: lsr x17, x16, #3
    cbz x17, 22f
    ldr x17, [x2], #8
    str x17, [x3], #8
    sub x16, x16, #8
    b 21b
22: cbz x16, 23f
    ldrb w17, [x2], #1
    strb w17, [x3], #1
    sub x16, x16, #1
    b 22b
23: mov x17, #0
    sub x15, x10, x11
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
    mov x17, x0          // out of a core dump again
    mov x0, x15
    mov x2, #16
    mov x8, #233
    svc #0
    mov x0, x17
    cmp x0, x15
    b.ne 9f
    b 8f
.endif
7:  mov x2, x14
    mov x3, x11
    mov x16, x5
    sub x17, x3, x2
    lsr x17, x17, #3
    cbz x17, 22f
21: lsr x17, x16, #3
    cbz x17, 22f
    ldr x17, [x2], #8
    str x17, [x3], #8
    sub x16, x16, #8
    b 21b
22: cbz x16, 23f
    ldrb w17, [x2], #1
    strb w17, [x3], #1
    sub x16, x16, #1
    b 22b
23: mov x17, #0
.ifndef BARE
    b 8f
9:  mov x0, #3
    mov x8, #93
    svc #0
.endif
8:  ldr x28, [x14, #-24]
    ldr x0, [sp], #16
## r1.s
.option norelax
.text
    ld a2, 0(a1)
    bgeu a2, a0, 1f
    li a0, 3
    li a7, 94
    ecall
1:  sub t2, a2, a0
    sd a0, 0(a1)
    mul a7, a0, a4
    add t3, a1, a7
    addi t3, t3, 8
    mul t4, t2, a4
    mv a4, s11
.ifndef BARE
    lui a2, 1
    addi a2, a2, -1
    lui a3, 0xfffff
    add t6, t3, a2
    and t6, t6, a3
    add a6, t3, t4
    and a6, a6, a3
    sub a5, a6, t6
    lui a7, 16
    blt a5, a7, 7f
    add t5, a4, a2
    and t5, t5, a3
    and a7, t3, a2
    add t5, t5, a7
    lui a7, 1
    add t5, t5, a7
    add a7, t5, t4
    addi a7, a7, 15
    andi a7, a7, -16
.ifdef BARE
    lui a0, 0x60d80
    slli a0, a0, 1
    ld a0, 128(a0)
.else
    ld a0, 8(tp)
.endif
    bltu a0, a7, 9f
    sd t2, -8(t5)
    sd a5, -16(t5)
    sd a4, -24(t5)
    mv a2, t3
    mv a3, t5
    sub t0, t6, t3
    or t1, a2, a3
    andi t1, t1, 7
    bnez t1, 22f
21: srli t1, t0, 3
    beqz t1, 22f
    ld t1, 0(a2)
    sd t1, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi t0, t0, -8
    j 21b
22: beqz t0, 23f
    lbu t1, 0(a2)
    sb t1, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi t0, t0, -1
    j 22b
23: li t1, 0
    mv a2, a6
    sub a3, a6, t3
    add a3, a3, t5
    add t0, t3, t4
    sub t0, t0, a6
    or t1, a2, a3
    andi t1, t1, 7
    bnez t1, 22f
21: srli t1, t0, 3
    beqz t1, 22f
    ld t1, 0(a2)
    sd t1, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi t0, t0, -8
    j 21b
22: beqz t0, 23f
    lbu t1, 0(a2)
    sb t1, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi t0, t0, -1
    j 22b
23: li t1, 0
    mv a0, t6
    mv a1, a5
    mv a2, a5
    li a3, 3
    sub a4, t6, t3
    add a4, a4, t5
    li a7, 216
    ecall
    sub a4, t6, t3
    add a4, a4, t5
    bne a0, a4, 6f
    add a7, t5, t4
    addi a7, a7, 15
    andi s11, a7, -16
    addi a0, t5, -8
    j 8f
6:  ld t2, -8(t5)
    ld a4, -24(t5)
.endif
7:  addi t5, a4, 40
    add a7, t5, t4
    addi a7, a7, 15
    andi a7, a7, -16
.ifdef BARE
    lui a0, 0x60d80
    slli a0, a0, 1
    ld a0, 128(a0)
.else
    ld a0, 8(tp)
.endif
    bltu a0, a7, 9f
    sd t2, -8(t5)
    sd zero, -16(t5)
    sd a4, -24(t5)
    mv s11, a7
    mv a2, t3
    mv a3, t5
    mv t0, t4
    or t1, a2, a3
    andi t1, t1, 7
    bnez t1, 22f
21: srli t1, t0, 3
    beqz t1, 22f
    ld t1, 0(a2)
    sd t1, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi t0, t0, -8
    j 21b
22: beqz t0, 23f
    lbu t1, 0(a2)
    sb t1, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi t0, t0, -1
    j 22b
23: li t1, 0
    addi a0, t5, -8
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
    ld t2, 0(a6)
    add a2, a0, t2
    sd a2, 0(a1)
    mul a7, a0, a4
    add t3, a1, a7
    addi t3, t3, 8
    mul t4, t2, a4
    addi t5, a6, 8
.ifndef BARE
    ld a5, -8(a6)
    beqz a5, 7f
    lui a2, 1
    addi a2, a2, -1
    lui a3, 0xfffff
    add t6, t3, a2
    and t6, t6, a3
    mv a2, t5
    mv a3, t3
    sub t0, t6, t3
    or t1, a2, a3
    andi t1, t1, 7
    bnez t1, 22f
21: srli t1, t0, 3
    beqz t1, 22f
    ld t1, 0(a2)
    sd t1, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi t0, t0, -8
    j 21b
22: beqz t0, 23f
    lbu t1, 0(a2)
    sb t1, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi t0, t0, -1
    j 22b
23: li t1, 0
    add a6, t6, a5
    mv a3, a6
    sub a2, a6, t3
    add a2, a2, t5
    add t0, t3, t4
    sub t0, t0, a6
    or t1, a2, a3
    andi t1, t1, 7
    bnez t1, 22f
21: srli t1, t0, 3
    beqz t1, 22f
    ld t1, 0(a2)
    sd t1, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi t0, t0, -8
    j 21b
22: beqz t0, 23f
    lbu t1, 0(a2)
    sb t1, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi t0, t0, -1
    j 22b
23: li t1, 0
    sub t2, t6, t3
    add t2, t2, t5
    mv a0, t2
    mv a1, a5
    mv a2, a5
    li a3, 3
    mv a4, t6
    li a7, 216
    ecall
    bne a0, t6, 9f
    mv a0, t2
    mv a1, a5
    li a2, 3
    lui a3, 4
    addi a3, a3, 0x32
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    mv a6, a0            # out of a core dump again
    mv a0, t2
    li a2, 16
    li a7, 233
    ecall
    mv a0, a6
    bne a0, t2, 9f
    j 8f
.endif
7:  mv a2, t5
    mv a3, t3
    mv t0, t4
    or t1, a2, a3
    andi t1, t1, 7
    bnez t1, 22f
21: srli t1, t0, 3
    beqz t1, 22f
    ld t1, 0(a2)
    sd t1, 0(a3)
    addi a2, a2, 8
    addi a3, a3, 8
    addi t0, t0, -8
    j 21b
22: beqz t0, 23f
    lbu t1, 0(a2)
    sb t1, 0(a3)
    addi a2, a2, 1
    addi a3, a3, 1
    addi t0, t0, -1
    j 22b
23: li t1, 0
.ifndef BARE
    j 8f
9:  li a0, 3
    li a7, 93
    ecall
.endif
8:  ld s11, -24(t5)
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
    mov r8, rdi
    lea rax, [rdi+4095]
    and rax, -4096
    mov rsi, r12
    mov rcx, rax
    sub rcx, rdi
    rep movsb
    lea r10, [rax+r9]
    mov rdi, r10
    mov rsi, r10
    sub rsi, r8
    add rsi, r12
    lea rcx, [r8+rdx]
    sub rcx, r10
    rep movsb
    push r11
    mov rdi, rax
    sub rdi, r8
    add rdi, r12
    mov rsi, r9
    mov rdx, r9
    mov r8, rax
    mov r10d, 3
    mov eax, 25
    syscall
    cmp rax, r8
    jne 9f
    mov edx, 3
    mov r10d, 0x4032
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    pop r11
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
