# Arrays on the heap: (box (new-arr n x)), unbox of one, grow! of one (box-arr, free-arr, grow-arr in kic.ki). An array of n elements of s bytes takes a cell
# of 8 + max(n, 1) s bytes from the lists of box.s, which go on for it: after 65536 the sizes 2^17 to 2^35 (k from 71 to 89).
#   new    the number n on the stack; the value x (x0) stays. x1: where the first element goes; on the stack that place and how many bytes follow it
#   fill   after the first element was written: the others are copies of it. x0: the array
#   free   the array in x0 goes to its list
#   grow   on the stack n and under it the place of the word that leads to the array. x0: where the first new element goes, 0 if there is none; if there is
#          one, on the stack what fill needs (x0 after it is then of no use). In place while the cell is large enough, else copied and the old one freed.
# On x86-64 all is given in registers and nothing is on the stack (each part says which), so that ki-check code can take them for pieces.
# x_ x86-64 (GNU as), a_ AArch64, r_ RISC-V (llvm-mc); 0x11111111 (0x11111) stands for s: box-code puts it in.
## x_new
# a cell for n elements into rax: rax n, rbx s
.intel_syntax noprefix
.text
    mov rcx, rax
    test rcx, rcx
    jne 61f
    inc ecx
61: mov rdx, rcx
    shr rdx, 36
    je 62f
    mov edi, 3
    mov eax, 60
    syscall
62: imul rcx, rbx
    add rcx, 8
    cmp rcx, 1024
    ja 71f
    add rcx, 15
    and rcx, -16
    mov rsi, rcx
    shr rcx, 1
    lea rdi, [rcx+144]
    jmp 73f
71: dec rcx
    bsr rcx, rcx
    inc ecx
    cmp ecx, 35
    jbe 72f
    mov edi, 3
    mov eax, 60
    syscall
72: mov esi, 1
    shl rsi, cl
    lea rdi, [rcx*8+576]
73:
    mov rcx, fs:[8]
    cmp qword ptr [rcx+144], 0
    je 81f
    mov rax, [rcx+rdi]
    test rax, rax
    je 81f
    mov rdx, [rax]
    mov [rcx+rdi], rdx
    jmp 84f
81: mov rax, [rcx+128]
    test rax, rax
    jne 83f
    mov rdx, rcx
    shr rdx, 32
    je 82f
    movabs rax, 0x3c00000000
    movabs rdx, 0x3000000000
    jmp 85f
82: mov eax, 0x40000000
    mov edx, 0x30000000
85: mov [rcx+136], rdx
83: mov rdx, rax
    sub rdx, [rcx+136]
    cmp rdx, rsi
    jae 86f
    mov edi, 3
    mov eax, 60
    syscall
86: sub rax, rsi
    mov [rcx+128], rax
84:
## x_fill
# the elements after number rsi become copies of it: rax the array, rbx s
.intel_syntax noprefix
.text
    mov rcx, [rax]
    sub rcx, rsi
    jbe 9f
    dec rcx
    imul rcx, rbx
    imul rsi, rbx
    lea rsi, [rax+rsi+8]
    lea rdi, [rsi+rbx]
    rep movsb
9:
## x_free
# the array rax goes to its list: rbx s
.intel_syntax noprefix
.text
    mov r8, rax
    mov rcx, [rax]
    test rcx, rcx
    jne 61f
    inc ecx
61: mov rdx, rcx
    shr rdx, 36
    je 62f
    mov edi, 3
    mov eax, 60
    syscall
62: imul rcx, rbx
    add rcx, 8
    cmp rcx, 1024
    ja 71f
    add rcx, 15
    and rcx, -16
    mov rsi, rcx
    shr rcx, 1
    lea rdi, [rcx+144]
    jmp 73f
71: dec rcx
    bsr rcx, rcx
    inc ecx
    cmp ecx, 35
    jbe 72f
    mov edi, 3
    mov eax, 60
    syscall
72: mov esi, 1
    shl rsi, cl
    lea rdi, [rcx*8+576]
73:
    mov rcx, fs:[8]
    cmp qword ptr [rcx+144], 0
    jne 92f
    mov edx, 712
91: mov qword ptr [rcx+rdx+144], 0
    sub rdx, 8
    jne 91b
    mov qword ptr [rcx+144], 1
92: mov rdx, [rcx+rdi]
    mov [r8], rdx
    mov [rcx+rdi], r8
## x_grow
# rbx the place of the word that leads to the array, rax n, rsi s. rax: 0 if it has n elements, else 1 + how many it had
.intel_syntax noprefix
.text
    mov r9, rbx
    mov r8, rax
    mov rbx, rsi
    mov r10, [r9]
    mov r11, [r10]
    xor eax, eax
    cmp r8, r11
    jbe 9f
    mov rcx, r11
    test rcx, rcx
    jne 61f
    inc ecx
61: mov rdx, rcx
    shr rdx, 36
    je 62f
    mov edi, 3
    mov eax, 60
    syscall
62: imul rcx, rbx
    add rcx, 8
    cmp rcx, 1024
    ja 71f
    add rcx, 15
    and rcx, -16
    mov rsi, rcx
    shr rcx, 1
    lea rdi, [rcx+144]
    jmp 73f
71: dec rcx
    bsr rcx, rcx
    inc ecx
    cmp ecx, 35
    jbe 72f
    mov edi, 3
    mov eax, 60
    syscall
72: mov esi, 1
    shl rsi, cl
    lea rdi, [rcx*8+576]
73:
    mov rax, rdi
    mov rcx, r8
    test rcx, rcx
    jne 61f
    inc ecx
61: mov rdx, rcx
    shr rdx, 36
    je 62f
    mov edi, 3
    mov eax, 60
    syscall
62: imul rcx, rbx
    add rcx, 8
    cmp rcx, 1024
    ja 71f
    add rcx, 15
    and rcx, -16
    mov rsi, rcx
    shr rcx, 1
    lea rdi, [rcx+144]
    jmp 73f
71: dec rcx
    bsr rcx, rcx
    inc ecx
    cmp ecx, 35
    jbe 72f
    mov edi, 3
    mov eax, 60
    syscall
72: mov esi, 1
    shl rsi, cl
    lea rdi, [rcx*8+576]
73:
    cmp rax, rdi
    je 5f
    mov rcx, fs:[8]
    cmp qword ptr [rcx+144], 0
    je 81f
    mov rax, [rcx+rdi]
    test rax, rax
    je 81f
    mov rdx, [rax]
    mov [rcx+rdi], rdx
    jmp 84f
81: mov rax, [rcx+128]
    test rax, rax
    jne 83f
    mov rdx, rcx
    shr rdx, 32
    je 82f
    movabs rax, 0x3c00000000
    movabs rdx, 0x3000000000
    jmp 85f
82: mov eax, 0x40000000
    mov edx, 0x30000000
85: mov [rcx+136], rdx
83: mov rdx, rax
    sub rdx, [rcx+136]
    cmp rdx, rsi
    jae 86f
    mov edi, 3
    mov eax, 60
    syscall
86: sub rax, rsi
    mov [rcx+128], rax
84:
    mov rsi, r10
    mov rdi, rax
    mov rcx, r11
    imul rcx, rbx
    add rcx, 8
    rep movsb
    mov [r9], rax
    mov rcx, r11
    test rcx, rcx
    jne 61f
    inc ecx
61: mov rdx, rcx
    shr rdx, 36
    je 62f
    mov edi, 3
    mov eax, 60
    syscall
62: imul rcx, rbx
    add rcx, 8
    cmp rcx, 1024
    ja 71f
    add rcx, 15
    and rcx, -16
    mov rsi, rcx
    shr rcx, 1
    lea rdi, [rcx+144]
    jmp 73f
71: dec rcx
    bsr rcx, rcx
    inc ecx
    cmp ecx, 35
    jbe 72f
    mov edi, 3
    mov eax, 60
    syscall
72: mov esi, 1
    shl rsi, cl
    lea rdi, [rcx*8+576]
73:
    mov rcx, fs:[8]
    cmp qword ptr [rcx+144], 0
    jne 92f
    mov edx, 712
91: mov qword ptr [rcx+rdx+144], 0
    sub rdx, 8
    jne 91b
    mov qword ptr [rcx+144], 1
92: mov rdx, [rcx+rdi]
    mov [r10], rdx
    mov [rcx+rdi], r10
    mov r10, [r9]
5:  mov [r10], r8
    lea rax, [r11+1]
9:
## a_new
.text
    ldr x16, [sp]
    mov x12, x16
    cmp x12, #0
    csinc x12, x12, xzr, ne
    lsr x13, x12, #36
    cbz x13, 62f
    mov x0, #3
    mov x8, #93
    svc #0
62:
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x12, x12, x10
    add x12, x12, #8
    cmp x12, #1024
    b.hi 71f
    add x12, x12, #15
    and x13, x12, #0xfffffffffffffff0
    lsr x14, x13, #1
    add x14, x14, #144
    b 73f
71: sub x12, x12, #1
    clz x14, x12
    mov x15, #64
    sub x14, x15, x14
    cmp x14, #35
    b.ls 72f
    mov x0, #3
    mov x8, #93
    svc #0
72: mov x13, #1
    lsl x13, x13, x14
    lsl x14, x14, #3
    add x14, x14, #576
73:
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #144]
    cbz x10, 81f
    ldr x1, [x9, x14]
    cbz x1, 81f
    ldr x10, [x1]
    str x10, [x9, x14]
    b 84f
81: ldr x1, [x9, #128]
    cbnz x1, 83f
    movz x1, #0x3c, lsl #32
    movz x10, #0x30, lsl #32
    lsr x11, x9, #32
    cbnz x11, 85f
    movz x1, #0x4000, lsl #16
    movz x10, #0x3000, lsl #16
85: str x10, [x9, #136]
83: ldr x10, [x9, #136]
    sub x10, x1, x10
    cmp x10, x13
    b.hs 86f
    mov x0, #3
    mov x8, #93
    svc #0
86: sub x1, x1, x13
    str x1, [x9, #128]
84:
    str x16, [x1], #8
    cmp x16, #0
    csinc x16, x16, xzr, ne
    sub x16, x16, #1
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x16, x16, x10
    stp x1, x16, [sp]
## a_fill
.text
    ldp x2, x3, [sp], #16
    sub x0, x2, #8
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    add x4, x2, x10
1:  cbz x3, 2f
    ldrb w5, [x2], #1
    strb w5, [x4], #1
    sub x3, x3, #1
    b 1b
2:
## a_free
.text
    mov x1, x0
    ldr x12, [x0]
    cmp x12, #0
    csinc x12, x12, xzr, ne
    lsr x13, x12, #36
    cbz x13, 62f
    mov x0, #3
    mov x8, #93
    svc #0
62:
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x12, x12, x10
    add x12, x12, #8
    cmp x12, #1024
    b.hi 71f
    add x12, x12, #15
    and x13, x12, #0xfffffffffffffff0
    lsr x14, x13, #1
    add x14, x14, #144
    b 73f
71: sub x12, x12, #1
    clz x14, x12
    mov x15, #64
    sub x14, x15, x14
    cmp x14, #35
    b.ls 72f
    mov x0, #3
    mov x8, #93
    svc #0
72: mov x13, #1
    lsl x13, x13, x14
    lsl x14, x14, #3
    add x14, x14, #576
73:
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #144]
    cbnz x10, 92f
    add x10, x9, #144
    add x11, x9, #856
91: str xzr, [x10, #8]!
    cmp x10, x11
    b.lo 91b
    mov x10, #1
    str x10, [x9, #144]
92: ldr x10, [x9, x14]
    str x10, [x1]
    str x1, [x9, x14]
## a_grow
.text
    ldr x16, [sp], #16
    ldr x17, [sp], #16
    ldr x2, [x17]
    ldr x3, [x2]
    mov x0, #0
    cmp x16, x3
    b.ls 9f
    mov x12, x3
    cmp x12, #0
    csinc x12, x12, xzr, ne
    lsr x13, x12, #36
    cbz x13, 62f
    mov x0, #3
    mov x8, #93
    svc #0
62:
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x12, x12, x10
    add x12, x12, #8
    cmp x12, #1024
    b.hi 71f
    add x12, x12, #15
    and x13, x12, #0xfffffffffffffff0
    lsr x14, x13, #1
    add x14, x14, #144
    b 73f
71: sub x12, x12, #1
    clz x14, x12
    mov x15, #64
    sub x14, x15, x14
    cmp x14, #35
    b.ls 72f
    mov x0, #3
    mov x8, #93
    svc #0
72: mov x13, #1
    lsl x13, x13, x14
    lsl x14, x14, #3
    add x14, x14, #576
73:
    mov x4, x14
    mov x12, x16
    cmp x12, #0
    csinc x12, x12, xzr, ne
    lsr x13, x12, #36
    cbz x13, 62f
    mov x0, #3
    mov x8, #93
    svc #0
62:
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x12, x12, x10
    add x12, x12, #8
    cmp x12, #1024
    b.hi 71f
    add x12, x12, #15
    and x13, x12, #0xfffffffffffffff0
    lsr x14, x13, #1
    add x14, x14, #144
    b 73f
71: sub x12, x12, #1
    clz x14, x12
    mov x15, #64
    sub x14, x15, x14
    cmp x14, #35
    b.ls 72f
    mov x0, #3
    mov x8, #93
    svc #0
72: mov x13, #1
    lsl x13, x13, x14
    lsl x14, x14, #3
    add x14, x14, #576
73:
    cmp x4, x14
    b.eq 5f
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #144]
    cbz x10, 81f
    ldr x1, [x9, x14]
    cbz x1, 81f
    ldr x10, [x1]
    str x10, [x9, x14]
    b 84f
81: ldr x1, [x9, #128]
    cbnz x1, 83f
    movz x1, #0x3c, lsl #32
    movz x10, #0x30, lsl #32
    lsr x11, x9, #32
    cbnz x11, 85f
    movz x1, #0x4000, lsl #16
    movz x10, #0x3000, lsl #16
85: str x10, [x9, #136]
83: ldr x10, [x9, #136]
    sub x10, x1, x10
    cmp x10, x13
    b.hs 86f
    mov x0, #3
    mov x8, #93
    svc #0
86: sub x1, x1, x13
    str x1, [x9, #128]
84:
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x5, x3, x10
    add x5, x5, #8
    mov x6, x2
    mov x7, x1
1:  ldrb w10, [x6], #1
    strb w10, [x7], #1
    sub x5, x5, #1
    cbnz x5, 1b
    str x1, [x17]
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #144]
    cbnz x10, 92f
    add x10, x9, #144
    add x11, x9, #856
91: str xzr, [x10, #8]!
    cmp x10, x11
    b.lo 91b
    mov x10, #1
    str x10, [x9, #144]
92: ldr x10, [x9, x4]
    str x10, [x2]
    str x2, [x9, x4]
    mov x2, x1
5:  str x16, [x2]
    movz x10, #0x1111
    movk x10, #0x1, lsl #16
    mul x0, x3, x10
    add x0, x0, x2
    add x0, x0, #8
    sub x16, x16, x3
    sub x16, x16, #1
    mul x16, x16, x10
    stp x0, x16, [sp, #-16]!
9:
## r_new
.option norelax
.text
    ld a2, 0(sp)
    mv t3, a2
    bnez t3, 61f
    li t3, 1
61: srli t4, t3, 36
    beqz t4, 62f
    li a0, 3
    li a7, 93
    ecall
62:
    lui t1, 0x11
    addi t1, t1, 0x111
    mul t3, t3, t1
    addi t3, t3, 8
    li t4, 1024
    bltu t4, t3, 71f
    addi t3, t3, 15
    andi t4, t3, -16
    srli t5, t4, 1
    addi t5, t5, 144
    j 73f
71: li t5, 664
    slli t4, t4, 1
74: bgeu t4, t3, 72f
    slli t4, t4, 1
    addi t5, t5, 8
    j 74b
72: li t6, 856
    bgeu t6, t5, 73f
    li a0, 3
    li a7, 93
    ecall
73:
    ld t0, 8(tp)
    ld t1, 144(t0)
    beqz t1, 81f
    add t2, t0, t5
    ld a1, 0(t2)
    beqz a1, 81f
    ld t1, 0(a1)
    sd t1, 0(t2)
    j 84f
81: ld a1, 128(t0)
    bnez a1, 83f
    li a1, 0x40000000
    li t1, 0x30000000
    srli t2, t0, 32
    beqz t2, 85f
    li a1, 15
    slli a1, a1, 34
    li t1, 3
    slli t1, t1, 36
85: sd t1, 136(t0)
83: ld t1, 136(t0)
    sub t1, a1, t1
    bgeu t1, t4, 86f
    li a0, 3
    li a7, 93
    ecall
86: sub a1, a1, t4
    sd a1, 128(t0)
84:
    sd a2, 0(a1)
    addi a1, a1, 8
    bnez a2, 1f
    li a2, 1
1:  addi a2, a2, -1
    lui t1, 0x11
    addi t1, t1, 0x111
    mul a2, a2, t1
    sd a1, 0(sp)
    sd a2, 8(sp)
## r_fill
.option norelax
.text
    ld a2, 0(sp)
    ld a3, 8(sp)
    addi sp, sp, 16
    addi a0, a2, -8
    lui t1, 0x11
    addi t1, t1, 0x111
    add a4, a2, t1
1:  beqz a3, 2f
    lbu t1, 0(a2)
    sb t1, 0(a4)
    addi a2, a2, 1
    addi a4, a4, 1
    addi a3, a3, -1
    j 1b
2:
## r_free
.option norelax
.text
    mv a1, a0
    ld t3, 0(a0)
    bnez t3, 61f
    li t3, 1
61: srli t4, t3, 36
    beqz t4, 62f
    li a0, 3
    li a7, 93
    ecall
62:
    lui t1, 0x11
    addi t1, t1, 0x111
    mul t3, t3, t1
    addi t3, t3, 8
    li t4, 1024
    bltu t4, t3, 71f
    addi t3, t3, 15
    andi t4, t3, -16
    srli t5, t4, 1
    addi t5, t5, 144
    j 73f
71: li t5, 664
    slli t4, t4, 1
74: bgeu t4, t3, 72f
    slli t4, t4, 1
    addi t5, t5, 8
    j 74b
72: li t6, 856
    bgeu t6, t5, 73f
    li a0, 3
    li a7, 93
    ecall
73:
    ld t0, 8(tp)
    ld t1, 144(t0)
    bnez t1, 92f
    addi t1, t0, 144
    addi t2, t0, 856
91: addi t1, t1, 8
    sd zero, 0(t1)
    bltu t1, t2, 91b
    li t1, 1
    sd t1, 144(t0)
92: add t2, t0, t5
    ld t1, 0(t2)
    sd t1, 0(a1)
    sd a1, 0(t2)
## r_grow
.option norelax
.text
    ld a2, 0(sp)
    ld a3, 16(sp)
    addi sp, sp, 32
    ld a4, 0(a3)
    ld a5, 0(a4)
    li a0, 0
    bgeu a5, a2, 9f
    mv t3, a5
    bnez t3, 61f
    li t3, 1
61: srli t4, t3, 36
    beqz t4, 62f
    li a0, 3
    li a7, 93
    ecall
62:
    lui t1, 0x11
    addi t1, t1, 0x111
    mul t3, t3, t1
    addi t3, t3, 8
    li t4, 1024
    bltu t4, t3, 71f
    addi t3, t3, 15
    andi t4, t3, -16
    srli t5, t4, 1
    addi t5, t5, 144
    j 73f
71: li t5, 664
    slli t4, t4, 1
74: bgeu t4, t3, 72f
    slli t4, t4, 1
    addi t5, t5, 8
    j 74b
72: li t6, 856
    bgeu t6, t5, 73f
    li a0, 3
    li a7, 93
    ecall
73:
    mv a6, t5
    mv t3, a2
    bnez t3, 61f
    li t3, 1
61: srli t4, t3, 36
    beqz t4, 62f
    li a0, 3
    li a7, 93
    ecall
62:
    lui t1, 0x11
    addi t1, t1, 0x111
    mul t3, t3, t1
    addi t3, t3, 8
    li t4, 1024
    bltu t4, t3, 71f
    addi t3, t3, 15
    andi t4, t3, -16
    srli t5, t4, 1
    addi t5, t5, 144
    j 73f
71: li t5, 664
    slli t4, t4, 1
74: bgeu t4, t3, 72f
    slli t4, t4, 1
    addi t5, t5, 8
    j 74b
72: li t6, 856
    bgeu t6, t5, 73f
    li a0, 3
    li a7, 93
    ecall
73:
    beq a6, t5, 5f
    ld t0, 8(tp)
    ld t1, 144(t0)
    beqz t1, 81f
    add t2, t0, t5
    ld a1, 0(t2)
    beqz a1, 81f
    ld t1, 0(a1)
    sd t1, 0(t2)
    j 84f
81: ld a1, 128(t0)
    bnez a1, 83f
    li a1, 0x40000000
    li t1, 0x30000000
    srli t2, t0, 32
    beqz t2, 85f
    li a1, 15
    slli a1, a1, 34
    li t1, 3
    slli t1, t1, 36
85: sd t1, 136(t0)
83: ld t1, 136(t0)
    sub t1, a1, t1
    bgeu t1, t4, 86f
    li a0, 3
    li a7, 93
    ecall
86: sub a1, a1, t4
    sd a1, 128(t0)
84:
    lui t1, 0x11
    addi t1, t1, 0x111
    mul t3, a5, t1
    addi t3, t3, 8
    mv t4, a4
    mv t6, a1
1:  lbu t1, 0(t4)
    sb t1, 0(t6)
    addi t4, t4, 1
    addi t6, t6, 1
    addi t3, t3, -1
    bnez t3, 1b
    sd a1, 0(a3)
    ld t0, 8(tp)
    ld t1, 144(t0)
    bnez t1, 92f
    addi t1, t0, 144
    addi t2, t0, 856
91: addi t1, t1, 8
    sd zero, 0(t1)
    bltu t1, t2, 91b
    li t1, 1
    sd t1, 144(t0)
92: add t2, t0, a6
    ld t1, 0(t2)
    sd t1, 0(a4)
    sd a4, 0(t2)
    mv a4, a1
5:  sd a2, 0(a4)
    lui t1, 0x11
    addi t1, t1, 0x111
    mul a0, a5, t1
    add a0, a0, a4
    addi a0, a0, 8
    sub a2, a2, a5
    addi a2, a2, -1
    mul a2, a2, t1
    addi sp, sp, -16
    sd a0, 0(sp)
    sd a2, 8(sp)
9:
