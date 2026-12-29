# A worker has 2^39 bytes of addresses (2^37 on RISC-V, for which the numbers below are), pages given as they are touched. Its base lies 2^36 after their start: below it the values of structs and enums from the start on
# (60 GiB) and the stack (4 GiB, from 16 MiB above the base downwards; the lowest MiB of these is no memory, so that a recursion without an end stops there); from the base on 16 MiB, 1 GiB for arrays, and the last 32 GiB for the memory of (box e) (box.s).
# For its arrays it has 512 GiB more (128 GiB on RISC-V), mapped on their own, as many as the first thread, so that map-file in a thread takes a file of any
# length; the 1 GiB is used where these cannot be had. Which of the two it is, the end of the arrays says (0xfffff8 of the worker): it is
# 0x40ff0000 from its base, or 0x1fffff0000 from where the 128 GiB begin.
# The code that kic emits for (par a b) (par-go, par-end, par-wait in kic.ki), for the three targets.
# Assembled with llvm-mc -triple=aarch64 / -triple=riscv64 -mattr=+a,-c,-relax, and GNU as for x86-64;
# On x86-64 the state of a worker is 0 done, 1 to run, 2 done and the worker sleeps, 3 to run and who waits for it sleeps: each
# looks for 100000 ticks of the counter of the processor (some 30 us) before it sleeps, and is woken only if it does.
# If there is no thread to be had (no room for its memory, or clone makes none), this one runs a itself, on its own stack with a
# copy of the frame, as the worker would have it, with the state 5: the end of its memory for arrays no further than 128 GiB, as a worker has
# (the record of a guard, guard.s, lies there: none; in a guard the end stays where it is):
# a ends by coming back (to BK0, the registers as they
# were), and 0 for the base of the worker says that there is nobody to wait for. Then b.
# J1 and JW are the jumps kic fills in (J1: over the worker's code to b; JW: back to WL, the worker's wait);
# on RISC-V the addi after AD gets the distance from AD to E; what stands before P in a program with a guard jumps to N9. Each part is a file of its own: split at the lines ##.
## a64_p.s
# x2: the bytes of the frame
.text
P:  mov x15, x2
    movz x1, #0x80, lsl #16
    add  x1, x1, #16
    mov  x6, #64
    mov  w4, #1
1:  ldaxr w2, [x1]
    cbnz w2, 2f
    stxr w3, w4, [x1]
    cbnz w3, 1b
    b 3f
2:  add x1, x1, #16
    subs x6, x6, #1
    b.ne 1b
    mov x1, #0
3:  mov x9, x1
    cbz x9, 4f
    ldr x7, [x9, #8]
    cbnz x7, 6f
4:  mov x0, #0
    movz x1, #0x80, lsl #32
    mov x2, #3
    movz x3, #0x4022
    movn x4, #0
    mov x5, #0
    mov x8, #222
    svc #0
    cmp x0, #0
    b.lt 8f
    movz x10, #0x10, lsl #32
    add x7, x0, x10
    mov x2, #16
    mov x8, #233
    svc #0
    movz x10, #0x1, lsl #32
    sub x0, x7, x10
    mov x1, #0x100000
    mov x2, #0
    mov x8, #226
    svc #0
    mov x2, #3
    mov x8, #222
    mov x0, #0
    movz x1, #0x80, lsl #32
    svc #0
    movz x10, #0x40ff, lsl #16
    add x2, x7, x10
    cmp x0, #0
    b.lt 1f
    movz x10, #0x7f, lsl #32
    movk x10, #0xffff, lsl #16
    add x2, x0, x10
1:  movz x10, #0xff, lsl #16
    movk x10, #0xffe0
    add x1, x7, x10
    str x9, [x1, #8]
    str x2, [x1, #24]
    add x4, x1, #20
    mov w2, #1
    str w2, [x4]
    movz x0, #0x2d, lsl #16
    movk x0, #0x0f00
    mov x2, #0
    add x3, x1, #16
    mov x8, #220
    svc #0
    cmp x0, #0
    b.lt NO
    cbz x0, NW
    cbz x9, 6f
    str x7, [x9, #8]
6:  movz x10, #0xff, lsl #16
    movk x10, #0xffa0
    add x6, x7, x10
    stp x19, x20, [x6]
    stp x21, x22, [x6, #16]
    stp x23, x24, [x6, #32]
    add x3, x6, #0x40
    sub x6, x6, x15
    str x6, [x3, #-8]
    mov x2, x29
7:  ldr x0, [x2], #8
    str x0, [x6], #8
    subs x15, x15, #8
    b.ne 7b
    adr x5, E
    str x5, [x3], #16
    mov w2, #1
    stlr w2, [x3]
    mov x0, x3
    mov x1, #1
    mov x2, #1
    mov x8, #98
    svc #0
    b BK
# a new worker: a stack for the signal that says that its own is used up
NW: movz x10, #0x5000, lsl #16
    add x0, x7, x10
    str x0, [x0]
    mov x1, #0x40000
    str x1, [x0, #16]
    mov x1, #0
    mov x8, #132
    svc #0
WL: movz x10, #0xff, lsl #16
    movk x10, #0xfff0
    add x3, x7, x10
1:  ldar w2, [x3]
    cmp w2, #1
    b.eq 2f
    mov x0, x3
    mov x1, #0
    mov x4, x3
    mov x3, #0
    mov x8, #98
    svc #0
    mov x3, x4
    b 1b
2:  sub x6, x3, #0x50
    ldp x19, x20, [x6]
    ldp x21, x22, [x6, #16]
    ldp x23, x24, [x6, #32]
    ldr x29, [x3, #-24]
    sub sp, x29, #16
    str x7, [sp]
    movz x10, #0x1, lsl #32
    sub x25, x7, x10
    movz x10, #0x10, lsl #32
    sub x26, x7, x10
    movz x10, #0x100, lsl #16
    add x28, x7, x10
    ldr x2, [x3, #8]
    movz x10, #0x40ff, lsl #16
    add x10, x7, x10
    cmp x2, x10
    b.eq 1f
    movz x10, #0x7f, lsl #32
    movk x10, #0xffff, lsl #16
    sub x28, x2, x10
1:  ldr x5, [x3, #-16]
    br x5
NO: movz x10, #0xff, lsl #16
    movk x10, #0xfff8
    ldr x0, [x7, x10]
    movz x10, #0x40ff, lsl #16
    add x10, x7, x10
    cmp x0, x10
    b.eq 1f
    movz x10, #0x7f, lsl #32
    movk x10, #0xffff, lsl #16
    sub x0, x0, x10
    movz x1, #0x80, lsl #32
    mov x8, #215
    svc #0
1:  movz x10, #0x10, lsl #32
    sub x0, x7, x10
    movz x1, #0x80, lsl #32
    mov x8, #215
    svc #0
8:  cbz x9, 9f
    stlr wzr, [x9]
N9:
9:  mrs x2, tpidr_el0
    ldr x0, [x2, #8]
    ldr x4, [x0, #8]
    cbnz x4, 1f
    movz x4, #0x80, lsl #32
    add x4, x28, x4
    cmp x4, x0
    b.hs 1f
    str xzr, [x4, #8]
    str x4, [x2, #8]
1:
# no thread: a here, on the same frame; par-end comes back to BK0
    stp x28, x26, [sp, #-32]!
    stp x25, x0, [sp, #16]
    mov x1, #0
    stp x1, x1, [sp, #-16]!
    b E
BK0: mov x7, #0
BK: str x7, [sp, #-16]!
J1: .skip 4
E:
## a64_end.s
# the base of the worker lies on the stack, or 0 and what a64_p put there if a ran without one
.text
    ldr x7, [sp]
    cbz x7, 5f
    movz x10, #0xff, lsl #16
    movk x10, #0xffe0
    add x5, x7, x10
    ldr x6, [x5, #8]
    add x3, x5, #16
    stlr wzr, [x3]
    mov x0, x3
    mov x1, #1
    mov x2, #1
    mov x8, #98
    svc #0
    cbz x6, 1f
    # to WL, which lies this far before E
    ldr x0, [x5]
    sub x0, x0, #300
    br x0
1:  mov x0, #0
    mov x8, #93
    svc #0
5:  ldr x0, [sp, #40]
    mrs x2, tpidr_el0
    str x0, [x2, #8]
# then back to BK0
    ldp x28, x26, [sp, #16]
    ldr x25, [sp, #32]
    add sp, sp, #48
JB: .skip 4
## a64_wait.s
# then add sp, sp, #16
.text
    ldr x7, [sp]
    cbz x7, 4f
    movz x10, #0xff, lsl #16
    movk x10, #0xffe0
    add x6, x7, x10
    ldr x9, [x6, #8]
    add x3, x6, #16
    cbnz x9, 1f
    add x3, x6, #20
1:  ldar w2, [x3]
    cbz w2, 2f
    mov x0, x3
    mov x1, #0
    mov x4, x3
    mov x3, #0
    mov x8, #98
    svc #0
    mov x3, x4
    b 1b
2:  cbz x9, 3f
    stlr wzr, [x9]
    b 4f
3:  ldr x0, [x6, #24]
    movz x10, #0x40ff, lsl #16
    add x10, x7, x10
    cmp x0, x10
    b.eq 1f
    movz x10, #0x7f, lsl #32
    movk x10, #0xffff, lsl #16
    sub x0, x0, x10
    movz x1, #0x80, lsl #32
    mov x8, #215
    svc #0
1:  movz x10, #0x10, lsl #32
    sub x0, x7, x10
    movz x1, #0x80, lsl #32
    mov x8, #215
    svc #0
4:
## rv_p.s
# a2: the bytes of the frame
.option norelax
.text
P:  mv t0, a2
    lui a1, 0x800
    addi a1, a1, 16
    li a6, 64
    li a4, 1
1:  amoswap.w.aq a2, a4, (a1)
    beqz a2, 3f
    addi a1, a1, 16
    addi a6, a6, -1
    bnez a6, 1b
    li a1, 0
3:  mv t3, a1
    beqz t3, 4f
    ld t2, 8(t3)
    bnez t2, 6f
4:  li a0, 0
    li a1, 1
    slli a1, a1, 37
    li a2, 3
    lui a3, 4
    addi a3, a3, 0x22
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    bltz a0, 8f
    li t4, 1
    slli t4, t4, 36
    add t2, a0, t4
    li a2, 16
    li a7, 233
    ecall
    li t4, 1
    slli t4, t4, 32
    sub a0, t2, t4
    lui a1, 0x100
    li a2, 0
    li a7, 226
    ecall
    li a2, 3
    li a7, 222
    li a0, 0
    li a1, 1
    slli a1, a1, 37
    ecall
    lui t4, 0x40ff0
    add a2, t2, t4
    bltz a0, 1f
    lui t4, 0x10
    sub a2, a1, t4
    add a2, a2, a0
1:  lui t4, 0x1000
    addi t4, t4, -32
    add a1, t2, t4
    sd t3, 8(a1)
    sd a2, 24(a1)
    addi a4, a1, 20
    li a2, 1
    sw a2, 0(a4)
    lui a0, 0x2d1
    addi a0, a0, -256
    li a2, 0
    addi a3, a1, 16
    li a7, 220
    ecall
    bltz a0, NO
    beqz a0, NW
    beqz t3, 6f
    sd t2, 8(t3)
6:  lui t4, 0x1000
    addi t4, t4, -16
    add a3, t2, t4
    sd s2, -80(a3)
    sd s3, -72(a3)
    sd s4, -64(a3)
    sd s5, -56(a3)
    sd s6, -48(a3)
    sd s7, -40(a3)
    addi a6, a3, -80
    sub a6, a6, t0
    sd a6, -24(a3)
    mv a2, s0
7:  ld a0, 0(a2)
    sd a0, 0(a6)
    addi a2, a2, 8
    addi a6, a6, 8
    addi t0, t0, -8
    bnez t0, 7b
AD: auipc a5, 0
    addi a5, a5, 432
    sd a5, -16(a3)
    li a2, 1
    fence rw, w
    sw a2, 0(a3)
    mv a0, a3
    li a1, 1
    li a2, 1
    li a7, 98
    ecall
    j BK
# a new worker: a stack for the signal that says that its own is used up
NW: lui t4, 0x50000
    add a0, t2, t4
    sd a0, 0(a0)
    lui a1, 0x40
    sd a1, 16(a0)
    li a1, 0
    li a7, 132
    ecall
WL: lui t4, 0x1000
    addi t4, t4, -16
    add a3, t2, t4
1:  lw a2, 0(a3)
    fence r, rw
    li t5, 1
    beq a2, t5, 2f
    mv a0, a3
    li a1, 0
    mv a4, a3
    li a3, 0
    li a7, 98
    ecall
    mv a3, a4
    j 1b
2:
    ld s2, -80(a3)
    ld s3, -72(a3)
    ld s4, -64(a3)
    ld s5, -56(a3)
    ld s6, -48(a3)
    ld s7, -40(a3)
    ld s0, -24(a3)
    addi sp, s0, -16
    sd t2, 0(sp)
    li t4, 1
    slli t4, t4, 32
    sub s8, t2, t4
    li t4, 1
    slli t4, t4, 36
    sub s9, t2, t4
    lui t4, 0x1000
    add s11, t2, t4
    ld a2, 8(a3)
    lui t4, 0x40ff0
    add t4, t2, t4
    beq a2, t4, 1f
    li a5, 1
    slli a5, a5, 37
    sub a2, a2, a5
    lui t4, 0x10
    add s11, a2, t4
1:  ld a5, -16(a3)
    jr a5
NO: lui t4, 0x1000
    addi t4, t4, -8
    add t4, t2, t4
    ld a0, 0(t4)
    lui t4, 0x40ff0
    add t4, t2, t4
    beq a0, t4, 1f
    li a1, 1
    slli a1, a1, 37
    sub a0, a0, a1
    lui t4, 0x10
    add a0, a0, t4
    li a7, 215
    ecall
1:  li a0, 1
    slli a0, a0, 36
    sub a0, t2, a0
    li a1, 1
    slli a1, a1, 37
    li a7, 215
    ecall
8:  beqz t3, 9f
    fence rw, w
    sw zero, 0(t3)
N9:
9:  ld a0, 8(tp)
    ld a4, 8(a0)
    bnez a4, 1f
    li a4, 1
    slli a4, a4, 37
    add a4, s11, a4
    bgeu a4, a0, 1f
    sd zero, 8(a4)
    sd a4, 8(tp)
1:
# no thread: a here, on the same frame; par-end comes back to BK0
    addi sp, sp, -48
    sd s11, 16(sp)
    sd s9, 24(sp)
    sd s8, 32(sp)
    sd a0, 40(sp)
    sd zero, 0(sp)
    sd zero, 8(sp)
    j E
BK0: li t2, 0
BK: addi sp, sp, -16
    sd t2, 0(sp)
J1: .skip 4
E:
## rv_end.s
# the base of the worker lies on the stack, or 0 and what rv_p put there if a ran without one
.option norelax
.text
    ld t2, 0(sp)
    beqz t2, 5f
    lui t4, 0x1000
    addi t4, t4, -32
    add a5, t2, t4
    ld a6, 8(a5)
    addi a3, a5, 16
    fence rw, w
    sw zero, 0(a3)
    mv a0, a3
    li a1, 1
    li a2, 1
    li a7, 98
    ecall
    beqz a6, 1f
    # to WL, which lies this far before E
    ld a0, 0(a5)
    addi a0, a0, -352
    jr a0
1:  li a0, 0
    li a7, 93
    ecall
5:  ld a0, 40(sp)
    sd a0, 8(tp)
# then back to BK0
    ld s11, 16(sp)
    ld s9, 24(sp)
    ld s8, 32(sp)
    addi sp, sp, 48
JB: .skip 8
## rv_wait.s
# then addi sp, sp, 16
.option norelax
.text
    ld t2, 0(sp)
    beqz t2, 4f
    lui t4, 0x1000
    addi t4, t4, -32
    add a6, t2, t4
    ld t3, 8(a6)
    addi a3, a6, 16
    bnez t3, 1f
    addi a3, a6, 20
1:  lw a2, 0(a3)
    fence r, rw
    beqz a2, 2f
    mv a0, a3
    li a1, 0
    mv a4, a3
    li a3, 0
    li a7, 98
    ecall
    mv a3, a4
    j 1b
2:  beqz t3, 3f
    fence rw, w
    sw zero, 0(t3)
    j 4f
3:  ld a0, 24(a6)
    lui t4, 0x40ff0
    add t4, t2, t4
    beq a0, t4, 1f
    li a1, 1
    slli a1, a1, 37
    sub a0, a0, a1
    lui t4, 0x10
    add a0, a0, t4
    li a7, 215
    ecall
1:  li a0, 1
    slli a0, a0, 36
    sub a0, t2, a0
    li a1, 1
    slli a1, a1, 37
    li a7, 215
    ecall
4:
## x_p.s
# mov edx, the bytes of the frame, comes first
.intel_syntax noprefix
.text
P:  # edx: the bytes of the frame
    mov [rsp-8], rdx
    mov ebx, 0x800010
    mov r9d, 64
1:  mov ecx, 1
    xchg [rbx], ecx
    test ecx, ecx
    jz 3f
    add rbx, 16
    dec r9d
    jnz 1b
    xor ebx, ebx
3:  test rbx, rbx
    jz 4f
    mov r12, [rbx+8]
    test r12, r12
    jnz 6f
4:  xor edi, edi
    mov esi, 1
    shl rsi, 39
    mov edx, 3
    mov r10d, 0x4022
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    test rax, rax
    js 8f
    mov r12, 0x1000000000
    add r12, rax
    mov rdi, rax
    mov edx, 16
    mov eax, 28
    syscall
    mov rdi, 0x100000000
    neg rdi
    add rdi, r12
    mov esi, 0x100000
    xor edx, edx
    mov eax, 10
    syscall
    mov edx, 3
    xor edi, edi
    mov esi, 1
    shl rsi, 39
    mov eax, 9
    syscall
    lea rcx, [r12+0x40ff0000]
    test rax, rax
    js 1f
    mov rcx, 0x7fffff0000
    add rcx, rax
1:  lea rsi, [r12+0xfffbe0]
    mov [rsi+1032], rbx
    mov [rsi+1048], rcx
    lea r10, [rsi+1044]
    mov dword ptr [r10], 1
    mov edi, 0x2d0f00
    xor edx, edx
    lea r8, [rsi+1040]
    mov eax, 56
    syscall
    test rax, rax
    js NO
    jz NW
    test rbx, rbx
    jz 6f
    mov [rbx+8], r12
6:  mov rcx, [rsp-8]
    lea rdi, [r12+0xffffd0]
    sub rdi, rcx
    mov [r12+0xffffd8], rdi
    mov rsi, rbp
    shr ecx, 3
    rep movsq
    lea rax, [rip+E]
    mov [r12+0xffffe0], rax
    lea rdi, [r12+0xfffff0]
    mov eax, 1
    xchg [rdi], eax
    cmp eax, 2
    jne BK
    mov esi, 1
    mov edx, 1
    mov eax, 202
    syscall
    jmp BK
# a new worker: a stack for the signal that says that its own is used up
NW: lea rdi, [r12+0x50000000]
    mov [rdi], rdi
    mov qword ptr [rdi+16], 0x40000
    xor esi, esi
    mov eax, 131
    syscall
WL: lea rdi, [r12+0xfffff0]
    rdtsc
    mov r9d, eax
1:  mov edx, [rdi]
    test edx, 1
    jnz 2f
    pause
    rdtsc
    sub eax, r9d
    cmp eax, 100000
    jb 1b
    xor eax, eax
    mov edx, 2
    lock cmpxchg [rdi], edx
    test eax, 1
    jnz 2f
    xor esi, esi
    xor r10d, r10d
    mov eax, 202
    syscall
    jmp 1b
2:  mov rbp, [r12+0xffffd8]
    lea rsp, [rbp-16]
    mov [rsp], r12
    mov rax, 0x100000000
    mov r13, r12
    sub r13, rax
    mov rax, 0x1000000000
    mov r14, r12
    sub r14, rax
    lea r15, [r12+0x1000000]
    mov rax, [r12+0xfffff8]
    lea rcx, [r12+0x40ff0000]
    cmp rax, rcx
    je 1f
    mov rcx, 0x7fffff0000
    sub rax, rcx
    mov r15, rax
1:  jmp qword ptr [r12+0xffffe0]
NO: mov rdi, [r12+0xfffff8]
    lea rcx, [r12+0x40ff0000]
    cmp rdi, rcx
    je 1f
    mov rcx, 0x7fffff0000
    sub rdi, rcx
    mov esi, 1
    shl rsi, 39
    mov eax, 11
    syscall
1:  mov rax, 0x1000000000
    mov rdi, r12
    sub rdi, rax
    mov esi, 1
    shl rsi, 39
    mov eax, 11
    syscall
8:  test rbx, rbx
    jz 9f
    mov dword ptr [rbx], 0
N9:
9:  mov rax, fs:[8]
    cmp qword ptr [rax+8], 0
    jnz 1f
    mov rdi, 0x8000000000
    add rdi, r15
    cmp rdi, rax
    jae 1f
    mov qword ptr [rdi+8], 0
    mov fs:[8], rdi
1:
# no thread: a here, on the same frame; par-end comes back to BK0
    push rax
    push r13
    push r14
    push r15
    xor eax, eax
    push rax
    push rax
    jmp E
BK0: xor r12d, r12d
BK: sub rsp, 16
    mov [rsp], r12
J1:
    .skip 9
E:
## x_end.s
.intel_syntax noprefix
.text
# the base of the worker lies on the stack, or 0 and what x_p put there if a ran without one
    mov r12, [rsp]
    test r12, r12
    jz 5f
    mov rbx, [r12+0xffffe8]
    lea rdi, [r12+0xfffff0]
    xor eax, eax
    xchg [rdi], eax
    cmp eax, 3
    jne 2f
    mov esi, 1
    mov edx, 1
    mov eax, 202
    syscall
2:  test rbx, rbx
    jz 1f
    # to WL, which lies this far before E
    mov rax, [r12+0xffffe0]
    sub rax, 347
    jmp rax
1:  xor edi, edi
    mov eax, 60
    syscall
5:  mov rax, [rsp+40]
    mov fs:[8], rax
    add rsp, 16
    pop r15
    pop r14
    pop r13
    pop rax
JB: .skip 5
## x_wait.s
.intel_syntax noprefix
.text
    mov r12, [rsp]
    test r12, r12
    jz 4f
    mov rbx, [r12+0xffffe8]
    lea rdi, [r12+0xfffff0]
    test rbx, rbx
    jnz 5f
    lea rdi, [r12+0xfffff4]
1:  mov edx, [rdi]
    test edx, edx
    jz 3f
    xor esi, esi
    xor r10d, r10d
    mov eax, 202
    syscall
    jmp 1b
5:  rdtsc
    mov r9d, eax
1:  mov edx, [rdi]
    test edx, 1
    jz 2f
    pause
    rdtsc
    sub eax, r9d
    cmp eax, 100000
    jb 1b
    mov eax, 1
    mov edx, 3
    lock cmpxchg [rdi], edx
    test eax, 1
    jz 2f
    mov edx, 3
    xor esi, esi
    xor r10d, r10d
    mov eax, 202
    syscall
    jmp 1b
2:  mov dword ptr [rbx], 0
    jmp 4f
3:  mov rdi, [r12+0xfffff8]
    lea rcx, [r12+0x40ff0000]
    cmp rdi, rcx
    je 1f
    mov rcx, 0x7fffff0000
    sub rdi, rcx
    mov esi, 1
    shl rsi, 39
    mov eax, 11
    syscall
1:  mov rax, 0x1000000000
    mov rdi, r12
    sub rdi, rax
    mov esi, 1
    shl rsi, 39
    mov eax, 11
    syscall
4:
    add rsp, 16
