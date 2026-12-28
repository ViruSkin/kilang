# The memory of (box e): the code kic emits to take a cell and to give it back (alloc-b, free-b in kic.ki), and what a guard and a branch of par do
# about it (box-guard, box-job). x_ x86-64 (GNU as), a_ AArch64, r_ RISC-V (llvm-mc); each part is a file of its own: split at the lines ##.
#
# At the end of the memory for arrays of a thread (the word 8 bytes after the thread register), after the record of a guard (guard.s), lie
#   128  the free address for cells, downwards; 0 as long as nothing was taken      136  the lowest one
#   144  1 when the lists below are in use                                          144 + 8 k  the first free cell of the size k, 0 for none
# A cell is of 16 k bytes for k to 64, then of 2048, 4096, ... 65536 (k from 65 to 70; those of arrays, arr.s, to 89). A free one begins with the address of the next.
# The main thread has 48 GiB from 0x3000000000 on, up to 240 GiB (a program has 256 GiB of addresses on RISC-V with Sv39, and its stack is at their end; 256 MiB from 0x30000000 on if the memory at 64 GiB could not be had), a worker of par what
# lies after its memory for arrays. (0x11111111 stands for the bytes of a cell, 0x22222222 for 144 + 8 k: box-code puts them in.)
## x_take
# the cell into rax: rsi its bytes, rdi 144 + 8 k
.intel_syntax noprefix
.text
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
## x_give
# the cell rbx goes to its list: rdi 144 + 8 k
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    cmp qword ptr [rcx+144], 0
    jne 92f
    mov edx, 712
91: mov qword ptr [rcx+rdx+144], 0
    sub rdx, 8
    jne 91b
    mov qword ptr [rcx+144], 1
92: mov rdx, [rcx+rdi]
    mov [rbx], rdx
    mov [rcx+rdi], rbx
## x_in
# after x_enter of a guard: the record before it at [rsp]. Its cells come from the same memory, at most as many bytes as it may take for arrays;
# its lists are its own. rcx, rdx, rsi
.intel_syntax noprefix
.text
    mov rcx, [rsp]
    mov rdx, [rcx+128]
    test rdx, rdx
    jne 1f
    mov rdx, rcx
    shr rdx, 32
    je 2f
    movabs rdx, 0x3c00000000
    movabs rsi, 0x3000000000
    jmp 3f
2:  mov edx, 0x40000000
    mov esi, 0x30000000
3:  mov [rcx+128], rdx
    mov [rcx+136], rsi
1:  mov rsi, [rcx+136]
    mov rcx, fs:[8]
    mov [rcx+128], rdx
    sub rdx, rcx
    add rdx, [rcx+48]
    cmp rdx, rsi
    cmovl rdx, rsi
    mov [rcx+136], rdx
    mov qword ptr [rcx+144], 0
## x_out
# before x_leave of a guard whose value holds a cell: the cells taken in it stay taken
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    mov rdx, [rcx+128]
    mov rcx, [rsp]
    mov [rcx+128], rdx
## x_job
# where a branch begins that may run in a worker: [rsp] the base of the worker, or 0 and [rsp+40] the end of the memory for arrays before the par
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    mov rdx, [rsp]
    test rdx, rdx
    je 1f
    add rdx, 0x7f000000
    mov [rcx+128], rdx
    sub rdx, 0x3e000000
    mov [rcx+136], rdx
    jmp 2f
1:  mov rdx, [rsp+40]
    cmp rdx, rcx
    je 3f
    mov rdx, [rdx+128]
    mov [rcx+128], rdx
    mov rdx, [rsp+40]
    mov rdx, [rdx+136]
    mov [rcx+136], rdx
2:  mov qword ptr [rcx+144], 0
3:
## a_take
.text
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #144]
    cbz x10, 1f
    ldr x1, [x9, #0x238]
    cbz x1, 1f
    ldr x10, [x1]
    str x10, [x9, #0x238]
    b 4f
1:  ldr x1, [x9, #128]
    cbnz x1, 3f
    movz x1, #0x3c, lsl #32
    movz x10, #0x30, lsl #32
    lsr x11, x9, #32
    cbnz x11, 5f
    movz x1, #0x4000, lsl #16
    movz x10, #0x3000, lsl #16
5:  str x10, [x9, #136]
3:  movz x10, #0x1111
    movk x10, #0x1, lsl #16
    sub x1, x1, x10
    ldr x10, [x9, #136]
    cmp x1, x10
    b.hs 6f
    mov x0, #3
    mov x8, #93
    svc #0
6:  str x1, [x9, #128]
4:
## a_give
.text
    ldr x1, [sp], #16
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #144]
    cbnz x10, 2f
    add x10, x9, #144
    add x11, x9, #856
1:  str xzr, [x10, #8]!
    cmp x10, x11
    b.lo 1b
    mov x10, #1
    str x10, [x9, #144]
2:  ldr x10, [x9, #0x238]
    str x10, [x1]
    str x1, [x9, #0x238]
## a_in
.text
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [sp]
    ldp x11, x12, [x10, #128]
    cbnz x11, 1f
    movz x11, #0x3c, lsl #32
    movz x12, #0x30, lsl #32
    lsr x13, x10, #32
    cbnz x13, 2f
    movz x11, #0x4000, lsl #16
    movz x12, #0x3000, lsl #16
2:  stp x11, x12, [x10, #128]
1:  ldr x13, [x9, #48]
    sub x13, x9, x13
    sub x13, x11, x13
    cmp x13, x12
    csel x12, x12, x13, lt
    stp x11, x12, [x9, #128]
    str xzr, [x9, #144]
## a_out
.text
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [sp]
    ldr x11, [x9, #128]
    str x11, [x10, #128]
## a_job
# x29 is the frame of the worker, 0xfffbe0 after its base; 1040 bytes on its state, 5 if there is no worker: 1032 bytes on the stack before the par then, and
# there at 88 the end of the memory for arrays
.text
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr w10, [x29, #1040]
    cmp w10, #5
    b.eq 1f
    movz x10, #0x7e00, lsl #16
    add x11, x29, x10
    movz x10, #0x0420
    add x11, x11, x10
    str x11, [x9, #128]
    movz x10, #0x3e00, lsl #16
    sub x11, x11, x10
    str x11, [x9, #136]
    b 2f
1:  ldr x10, [x29, #1032]
    ldr x10, [x10, #88]
    cmp x10, x9
    b.eq 3f
    ldp x11, x12, [x10, #128]
    stp x11, x12, [x9, #128]
2:  str xzr, [x9, #144]
3:
## r_take
.option norelax
.text
    ld t0, 8(tp)
    ld t1, 144(t0)
    beqz t1, 1f
    ld a1, 0x238(t0)
    beqz a1, 1f
    ld t1, 0(a1)
    sd t1, 0x238(t0)
    j 4f
1:  ld a1, 128(t0)
    bnez a1, 3f
    li a1, 0x40000000
    li t1, 0x30000000
    srli t2, t0, 32
    beqz t2, 5f
    li a1, 15
    slli a1, a1, 34
    li t1, 3
    slli t1, t1, 36
5:  sd t1, 136(t0)
3:  lui t1, 0x11
    addi t1, t1, 0x111
    sub a1, a1, t1
    ld t1, 136(t0)
    bgeu a1, t1, 6f
    li a0, 3
    li a7, 93
    ecall
6:  sd a1, 128(t0)
4:
## r_give
.option norelax
.text
    ld a1, 0(sp)
    addi sp, sp, 16
    ld t0, 8(tp)
    ld t1, 144(t0)
    bnez t1, 2f
    addi t1, t0, 144
    addi t2, t0, 856
1:  addi t1, t1, 8
    sd zero, 0(t1)
    bltu t1, t2, 1b
    li t1, 1
    sd t1, 144(t0)
2:  ld t1, 0x238(t0)
    sd t1, 0(a1)
    sd a1, 0x238(t0)
## r_in
.option norelax
.text
    ld t0, 8(tp)
    ld t1, 0(sp)
    ld t2, 128(t1)
    ld t3, 136(t1)
    bnez t2, 1f
    li t2, 0x40000000
    li t3, 0x30000000
    srli t4, t1, 32
    beqz t4, 2f
    li t2, 15
    slli t2, t2, 34
    li t3, 3
    slli t3, t3, 36
2:  sd t2, 128(t1)
    sd t3, 136(t1)
1:  sd t2, 128(t0)
    ld t4, 48(t0)
    sub t4, t0, t4
    sub t4, t2, t4
    bge t3, t4, 3f
    mv t3, t4
3:  sd t3, 136(t0)
    sd zero, 144(t0)
## r_out
.option norelax
.text
    ld t0, 8(tp)
    ld t1, 0(sp)
    ld t2, 128(t0)
    sd t2, 128(t1)
## r_job
.option norelax
.text
    ld t0, 8(tp)
    lw t1, 1040(s0)
    li t2, 5
    beq t1, t2, 1f
    li t1, 0x7e000420
    add t1, s0, t1
    sd t1, 128(t0)
    lui t2, 0x3e000
    sub t1, t1, t2
    sd t1, 136(t0)
    j 2f
1:  ld t1, 1032(s0)
    ld t1, 88(t1)
    beq t1, t0, 3f
    ld t2, 128(t1)
    sd t2, 128(t0)
    ld t2, 136(t1)
    sd t2, 136(t0)
2:  sd zero, 144(t0)
3:
