# The first thing after the start-up of a program with an operating system (stop-init in kic.ki puts it before the code of stop.s): room for the values of structs and
# enums and for the stack that ends only where the memory of the machine does. The values get 2^42 bytes of addresses, or the largest half, quarter ... of that the
# system gives (pages are given as they are touched); if it gives none, the 32 MiB of the start-up stay. The stack gets a quarter of the memory of the machine, so that a
# recursion without an end stops before the machine does (its lowest MiB is no memory: SIGSEGV, taken on the old stack, says out of memory and ends the program with 3); 1 GiB where the system does not say (sysinfo); if there is no room, the stack stays what it is. Neither
# goes into a core dump.
# Before that the memory for arrays: 16 TiB from 2^44 on, and 16 TiB for (box e) after them, where the machine has so many addresses, in place of the 176 GiB of the
# start-up: x28 / s11 / r15 the free address, the limit in the word at 0x800008, and after it the two ends of the memory for cells (box.s).
# They stay out of a core dump too, and so does what the start-up set aside: the system goes through every page of addresses that is to be in it.
# GNU as for x86-64, llvm-mc for the others; the parts are split at the lines ##.
## x86
.intel_syntax noprefix
    movabs rdi, 0x1000000000
    movabs rsi, 0x2c00000000
    mov edx, 16
    mov eax, 28
    syscall
    movabs rdi, 0x100000000000
    lea rsi, [rdi+rdi]
    mov edx, 3
    mov r10d, 0x104022
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    cmp rax, rdi
    jne 1f
    mov r15, rdi
    lea rcx, [rdi+rdi]
    lea rdx, [rcx+rdi]
    lea rbx, [rcx-65536]
    mov [0x800008], rbx
    mov [rbx+128], rdx
    mov [rbx+136], rcx
    movabs rdi, 0x1000000000
    movabs rsi, 0x2c00000000
    mov eax, 11
    syscall
    mov rdi, r15
    lea rsi, [r15+r15]
    mov edx, 16
    mov eax, 28
    syscall
1:  movabs r12, 0x40000000000
1:  xor edi, edi
    mov rsi, r12
    mov edx, 3
    mov r10d, 0x4022
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    test rax, rax
    jns 2f
    shr r12, 1
    bt r12, 26
    jnc 1b
    jmp 3f
2:  mov r14, rax
    lea r13, [rax+r12]
    mov rdi, rax
    mov rsi, r12
    mov edx, 16
    mov eax, 28
    syscall
3:  sub rsp, 128
    mov rdi, rsp
    mov eax, 99
    syscall
    mov r12d, 0x40000000
    test rax, rax
    jne 4f
    mov r12, [rsp+32]
    mov eax, [rsp+104]
    imul r12, rax
    shr r12, 2
    and r12, -65536
4:  add rsp, 128
    xor edi, edi
    mov rsi, r12
    mov edx, 3
    mov r10d, 0x4022
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    test rax, rax
    js 5f
    mov rbx, rax
    mov rdi, rax
    mov rsi, r12
    mov edx, 16
    mov eax, 28
    syscall
    mov rdi, rbx
    mov esi, 0x100000
    xor edx, edx
    mov eax, 10
    syscall
    lea r12, [rbx+r12-24]
    lea rax, [rsp-0x50000]
    sub rsp, 32
    mov [rsp], rax
    mov qword ptr [rsp+8], 0
    mov qword ptr [rsp+16], 0x40000
    mov rdi, rsp
    xor esi, esi
    mov eax, 131
    syscall
    lea rax, [rip+6f]
    mov [rsp], rax
    mov qword ptr [rsp+8], 0x0c000004
    mov [rsp+16], rax
    mov qword ptr [rsp+24], 0
    mov edi, 11
    mov rsi, rsp
    xor edx, edx
    mov r10d, 8
    mov eax, 13
    syscall
    add rsp, 32
    pop rcx
    mov rsp, r12
    mov [rsp], rcx
5:  jmp 8f
6:  mov rcx, fs:[8]     # in a guard: its error 4
    mov rax, [rcx+8]
    test rax, rax
    jz 9f
    mov qword ptr [rcx+56], -1
    mov [rdx+168], rax
    add rsp, 8
    mov eax, 15
    syscall
9:  mov edi, 2
    lea rsi, [rip+7f]
    mov edx, 27
    mov eax, 1
    syscall
    mov eax, 231        # in this order: kic takes the other one for a stop
    mov edi, 3
    syscall
7:  .ascii "ki: out of memory (exit 3)\n"
8:
## arm
    movz x1, #0x2c, lsl #32
    movz x0, #0x10, lsl #32
    mov x2, #16
    mov x8, #233
    svc #0
    movz x0, #0x1000, lsl #32
    movz x1, #0x2000, lsl #32
    mov x2, #3
    movz x3, #0x4022
    movk x3, #0x10, lsl #16
    movn x4, #0
    mov x5, #0
    mov x8, #222
    svc #0
    movz x9, #0x1000, lsl #32
    cmp x0, x9
    b.ne 1f
    mov x28, x9
    movz x10, #0x2000, lsl #32
    add x11, x10, x9
    sub x12, x10, #16, lsl #12
    movz x13, #0x80, lsl #16
    str x12, [x13, #8]
    str x11, [x12, #128]
    str x10, [x12, #136]
    movz x0, #0x10, lsl #32
    movz x1, #0x2c, lsl #32
    mov x8, #215
    svc #0
    mov x1, x10
    mov x0, x28
    mov x2, #16
    mov x8, #233
    svc #0
1:  movz x9, #0x400, lsl #32
1:  mov x0, #0
    mov x1, x9
    mov x2, #3
    movz x3, #0x4022
    movn x4, #0
    mov x5, #0
    mov x8, #222
    svc #0
    tbz x0, #63, 2f
    lsr x9, x9, #1
    tbz x9, #26, 1b
    b 3f
2:  mov x26, x0
    add x25, x0, x9
    mov x1, x9
    mov x2, #16
    mov x8, #233
    svc #0
3:  sub sp, sp, #128
    mov x0, sp
    mov x8, #179
    svc #0
    movz x9, #0x4000, lsl #16
    cbnz x0, 4f
    ldr x9, [sp, #32]
    ldr w10, [sp, #104]
    mul x9, x9, x10
    lsr x9, x9, #2
    and x9, x9, #0xffffffffffff0000
4:  add sp, sp, #128
    mov x0, #0
    mov x1, x9
    mov x2, #3
    movz x3, #0x4022
    movn x4, #0
    mov x5, #0
    mov x8, #222
    svc #0
    tbnz x0, #63, 5f
    mov x10, x0
    mov x1, x9
    mov x2, #16
    mov x8, #233
    svc #0
    mov x0, x10
    mov x1, #0x100000
    mov x2, #0
    mov x8, #226
    svc #0
    sub x0, sp, #0x50, lsl #12
    sub sp, sp, #32
    mov x1, #0x40000
    stp x0, xzr, [sp]
    str x1, [sp, #16]
    mov x0, sp
    mov x1, #0
    mov x8, #132
    svc #0
    adr x0, 6f
    movz x1, #0x0800, lsl #16
    movk x1, #4
    stp x0, x1, [sp]
    stp xzr, xzr, [sp, #16]
    mov x0, #11
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    add x10, x10, x9
    sub sp, x10, #32
5:  b 8f
6:  mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x10, [x9, #8]
    cbz x10, 9f
    mov x11, #-1
    str x11, [x9, #56]
    str x10, [x2, #440]
    mov x8, #139
    svc #0
9:  mov x0, #2
    adr x1, 7f
    mov x2, #27
    mov x8, #64
    svc #0
    mov x8, #94
    mov x0, #3
    svc #0
7:  .ascii "ki: out of memory (exit 3)\n"
    .balign 4
8:
## rv
    .option norvc
    .option norelax
    li a0, 1
    slli a0, a0, 36
    li a1, 11
    slli a1, a1, 34
    li a2, 16
    li a7, 233
    ecall
    li t0, 1
    slli t0, t0, 44
    mv a0, t0
    slli a1, t0, 1
    li a2, 3
    lui a3, 0x104
    addi a3, a3, 0x22
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    bne a0, t0, 1f
    mv s11, t0
    slli t1, t0, 1
    add t2, t1, t0
    lui t3, 16
    sub t3, t1, t3
    lui t4, 0x800
    sd t3, 8(t4)
    sd t2, 128(t3)
    sd t1, 136(t3)
    li a0, 1
    slli a0, a0, 36
    li a1, 11
    slli a1, a1, 34
    li a7, 215
    ecall
    mv a1, t1
    mv a0, s11
    li a2, 16
    li a7, 233
    ecall
1:  li t0, 1
    slli t0, t0, 42
1:  li a0, 0
    mv a1, t0
    li a2, 3
    lui a3, 4
    addi a3, a3, 0x22
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    bgez a0, 2f
    srli t0, t0, 1
    srli t1, t0, 26
    andi t1, t1, 1
    beqz t1, 1b
    j 3f
2:  mv s9, a0
    add s8, a0, t0
    mv a1, t0
    li a2, 16
    li a7, 233
    ecall
3:  addi sp, sp, -128
    mv a0, sp
    li a7, 179
    ecall
    lui t0, 0x40000
    bnez a0, 4f
    ld t0, 32(sp)
    lwu t1, 104(sp)
    mul t0, t0, t1
    srli t0, t0, 18
    slli t0, t0, 16
4:  addi sp, sp, 128
    li a0, 0
    mv a1, t0
    li a2, 3
    lui a3, 4
    addi a3, a3, 0x22
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    bltz a0, 5f
    mv t1, a0
    mv a1, t0
    li a2, 16
    li a7, 233
    ecall
    mv a0, t1
    lui a1, 0x100
    li a2, 0
    li a7, 226
    ecall
    lui a0, 0x50
    sub a0, sp, a0
    addi sp, sp, -32
    lui a1, 0x40
    sd a0, 0(sp)
    sd x0, 8(sp)
    sd a1, 16(sp)
    mv a0, sp
    li a1, 0
    li a7, 132
    ecall
L:  auipc a0, 0
    addi a0, a0, 64          # to 6
    lui a1, 0x8000
    addi a1, a1, 4
    sd a0, 0(sp)
    sd a1, 8(sp)
    sd x0, 16(sp)
    li a0, 11
    mv a1, sp
    li a2, 0
    li a3, 8
    li a7, 134
    ecall
    add t1, t1, t0
    addi sp, t1, -32
5:  j 8f
6:  ld t0, 8(tp)
    ld t1, 8(t0)
    beqz t1, 9f
    li t2, -1
    sd t2, 56(t0)
    sd t1, 176(a2)
    li a7, 139
    ecall
9:  li a0, 2
M:  auipc a1, 0
    addi a1, a1, 32          # to 7
    li a2, 27
    li a7, 64
    ecall
    li a7, 94
    li a0, 3
    ecall
7:  .ascii "ki: out of memory (exit 3)\n"
    .balign 4
8:
