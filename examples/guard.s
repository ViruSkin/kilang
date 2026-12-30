# (guard steps mem e) (gen-guard in kic.ki): what was before is kept in a record at the limit of the memory for arrays of the
# thread, the word 8 bytes after the thread register. While e runs that limit is lower, so that e has mem bytes for its arrays,
# and the record there tells the rest:
#   0 the steps left   8 where to go on if e is stopped (0: no guard)   16 the frame   24 sp   32 40 48 the free addresses of
#   box, of values and of arrays   56 the lowest sp of e (as many bytes as its arrays may take, at least 4 MiB; where the stack itself ends before, the handler of room.s makes this the highest number and goes on at the word 8)   64 to 104 the registers of variables (not x86-64)
# At sp (16 bytes): the limit before. The memory above the limit of a thread, 64 KiB, is not used for arrays: the record of no
# guard lies there, all 0. A step (guard-step) is a call or a round of a loop; the functions of a program with a guard in it count
# them. A stop is a trap as ever: its handler (stop.s), or the kernel, goes on at the word 8 of the record if it is not 0.
# Parts: enter (sp: the steps; the value: mem), leave, land (after oom: from its start; after a stop: from S on), step.
# The distance from L in enter to S is filled in by kic. A stop is written as emit4 and xstop-raw know it.
## x_enter
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    movabs rdx, 0x200000000000
    cmp rax, rdx
    cmova rax, rdx
    add rax, r15
    add rax, 4095
    and rax, -4096
    lea rdx, [rcx-4096]
    cmp rax, rdx
    cmova rax, rdx
    cmp rax, r15
    jae 1f
    mov edi, 3
    mov eax, 60
    syscall
1:  movabs rsi, 0x3fffffffffffffff
    xor r8d, r8d
    cmp qword ptr [rcx+8], 0
    je 2f
    mov rsi, [rcx]
    mov r8, [rcx+56]
2:  mov rdx, [rsp]
    cmp rdx, rsi
    cmova rdx, rsi
    sub rsi, rdx
    mov [rcx], rsi
    mov [rax], rdx
    mov [rax+16], rbp
    mov [rax+24], rsp
    mov [rax+32], r13
    mov [rax+40], r14
    mov [rax+48], r15
    mov rdx, r15
    sub rdx, rax
    mov rsi, -0x400000
    cmp rdx, rsi
    cmovg rdx, rsi
    add rdx, rsp
    cmp rdx, r8
    cmovb rdx, r8
    mov [rax+56], rdx
    mov [rsp], rcx
    lea rdx, [rip+0x11223344]
L:  mov [rax+8], rdx
    mov fs:[8], rax
    nop                 # e begins after it: ki-check looks for the place there
## x_leave
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    mov rdx, [rcx]
    mov rcx, [rsp]
    add [rcx], rdx
    mov fs:[8], rcx
    add rsp, 16
## x_land
.intel_syntax noprefix
.text
    mov edi, 0x10000
S:  mov rcx, fs:[8]
    mov rdx, [rcx]
    mov eax, 3
    test rdx, rdx
    js 5f
    mov eax, 4
    cmp rsp, [rcx+56]
    jb 5f
    shr edi, 16
    and edi, 1
    lea eax, [rdi+1]
5:  mov rsp, [rcx+24]
    mov rbp, [rcx+16]
    mov r13, [rcx+32]
    mov r14, [rcx+40]
    mov r15, [rcx+48]
    xor esi, esi
    mov [rcx+8], rsi
    test rdx, rdx
    cmovs rdx, rsi
    mov rcx, [rsp]
    add [rcx], rdx
    mov fs:[8], rcx
    add rsp, 16
## x_step
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    dec qword ptr [rcx]
    jns 1f
    cmp qword ptr [rcx+8], 0
    jne 2f
1:  cmp rsp, [rcx+56]
    jae 3f
2:  mov edi, 3
    mov eax, 231
    syscall
3:
## a_enter
.text
    mrs x9, tpidr_el0
    ldr x10, [x9, #8]
    movz x11, #0x2000, lsl #32
    cmp x0, x11
    csel x0, x0, x11, ls
    add x0, x0, x28
    add x0, x0, #4095
    and x0, x0, #0xfffffffffffff000
    sub x11, x10, #1, lsl #12
    cmp x0, x11
    csel x0, x0, x11, ls
    cmp x0, x28
    b.hs 1f
    mov x0, #3
    mov x8, #93
    svc #0
1:  mov x12, #0x3fffffffffffffff
    mov x13, #0
    ldr x14, [x10, #8]
    cbz x14, 2f
    ldr x12, [x10]
    ldr x13, [x10, #56]
2:  ldr x11, [sp]
    cmp x11, x12
    csel x11, x11, x12, ls
    sub x12, x12, x11
    str x12, [x10]
    str x11, [x0]
    mov x11, sp
    stp x29, x11, [x0, #16]
    stp x25, x26, [x0, #32]
    str x28, [x0, #48]
    sub x12, x0, x28
    mov x14, #0x400000
    cmp x12, x14
    csel x12, x12, x14, hs
    sub x11, x11, x12
    cmp x11, x13
    csel x11, x11, x13, hs
    str x11, [x0, #56]
    stp x19, x20, [x0, #64]
    stp x21, x22, [x0, #80]
    stp x23, x24, [x0, #96]
    str x10, [sp]
L:  adr x11, L
    str x11, [x0, #8]
    str x0, [x9, #8]
## a_leave
# only x16 and x17 are lost
.text
    mrs x16, tpidr_el0
    ldr x16, [x16, #8]
    ldr x17, [x16]
    ldr x16, [sp]
    ldr x16, [x16]
    add x17, x17, x16
    ldr x16, [sp]
    str x17, [x16]
    mrs x17, tpidr_el0
    str x16, [x17, #8]
    add sp, sp, #16
## a_land
.text
    mov x17, #1
S:  mrs x9, tpidr_el0
    ldr x10, [x9, #8]
    ldr x11, [x10]
    mov x0, #3
    tbnz x11, #63, 5f
    mov x0, #4
    ldr x12, [x10, #56]
    cmp sp, x12
    b.lo 5f
    and x17, x17, #1
    add x0, x17, #1
5:  ldp x29, x12, [x10, #16]
    mov sp, x12
    ldp x25, x26, [x10, #32]
    ldr x28, [x10, #48]
    ldp x19, x20, [x10, #64]
    ldp x21, x22, [x10, #80]
    ldp x23, x24, [x10, #96]
    str xzr, [x10, #8]
    cmp x11, #0
    csel x11, x11, xzr, ge
    ldr x10, [sp], #16
    ldr x12, [x10]
    add x12, x12, x11
    str x12, [x10]
    str x10, [x9, #8]
## a_step
.text
    mrs x16, tpidr_el0
    ldr x16, [x16, #8]
    ldr x17, [x16]
    subs x17, x17, #1
    str x17, [x16]
    b.pl 1f
    ldr x17, [x16, #8]
    cbnz x17, 2f
1:  ldr x17, [x16, #56]
    cmp sp, x17
    b.hs 3f
2:  mov x0, #3
    mov x8, #94
    svc #0
3:
## r_enter
.option norelax
.text
    ld t0, 8(tp)
    li t1, 1
    slli t1, t1, 38
    bgeu t1, a0, 1f
    mv a0, t1
1:  add a0, a0, s11
    lui t1, 1
    addi t2, t1, -1
    add a0, a0, t2
    lui t2, 0xfffff
    and a0, a0, t2
    sub t1, t0, t1
    bgeu t1, a0, 1f
    mv a0, t1
1:  bgeu a0, s11, 1f
    li a0, 3
    li a7, 93
    ecall
1:  li t2, -1
    srli t2, t2, 2
    li t3, 0
    ld t4, 8(t0)
    beqz t4, 2f
    ld t2, 0(t0)
    ld t3, 56(t0)
2:  ld t1, 0(sp)
    bgeu t2, t1, 1f
    mv t1, t2
1:  sub t2, t2, t1
    sd t2, 0(t0)
    sd t1, 0(a0)
    sd s0, 16(a0)
    sd sp, 24(a0)
    sd s8, 32(a0)
    sd s9, 40(a0)
    sd s11, 48(a0)
    sub t1, a0, s11
    lui t2, 0x400
    bgeu t1, t2, 1f
    mv t1, t2
1:  sub t1, sp, t1
    bgeu t1, t3, 1f
    mv t1, t3
1:  sd t1, 56(a0)
    sd s2, 64(a0)
    sd s3, 72(a0)
    sd s4, 80(a0)
    sd s5, 88(a0)
    sd s6, 96(a0)
    sd s7, 104(a0)
    sd t0, 0(sp)
L:  auipc t1, 0
    addi t1, t1, 0
    sd t1, 8(a0)
    sd a0, 8(tp)
## r_leave
# only t0 and t1 are lost
.option norelax
.text
    ld t0, 8(tp)
    ld t1, 0(t0)
    ld t0, 0(sp)
    ld t0, 0(t0)
    add t1, t1, t0
    ld t0, 0(sp)
    sd t1, 0(t0)
    sd t0, 8(tp)
    addi sp, sp, 16
## r_land
.option norelax
.text
    lui a0, 0x10000
S:  ld t0, 8(tp)
    ld t1, 0(t0)
    srli t2, a0, 28
    andi t2, t2, 1
    li a0, 3
    bltz t1, 5f
    li a0, 4
    ld t3, 56(t0)
    bltu sp, t3, 5f
    addi a0, t2, 1
5:  ld s0, 16(t0)
    ld sp, 24(t0)
    ld s8, 32(t0)
    ld s9, 40(t0)
    ld s11, 48(t0)
    ld s2, 64(t0)
    ld s3, 72(t0)
    ld s4, 80(t0)
    ld s5, 88(t0)
    ld s6, 96(t0)
    ld s7, 104(t0)
    sd zero, 8(t0)
    bgez t1, 1f
    li t1, 0
1:  ld t0, 0(sp)
    addi sp, sp, 16
    ld t2, 0(t0)
    add t2, t2, t1
    sd t2, 0(t0)
    sd t0, 8(tp)
## r_step
.option norelax
.text
    ld t0, 8(tp)
    ld t1, 0(t0)
    addi t1, t1, -1
    sd t1, 0(t0)
    bgez t1, 1f
    ld t1, 8(t0)
    bnez t1, 2f
1:  ld t1, 56(t0)
    bgeu sp, t1, 3f
2:  li a0, 3
    li a7, 94
    ecall
3:
## x_trap
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    mov rcx, [rcx+8]
    test rcx, rcx
    jz 1f
    mov [rdx+168], rcx
    add rsp, 8
    mov eax, 15
    syscall
1:
## a_trap
.text
    mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    ldr x9, [x9, #8]
    cbz x9, 1f
    ldr x10, [x2, #440]
    ldr w10, [x10]
    ubfx x10, x10, #5, #16
    str x10, [x2, #320]
    str x9, [x2, #440]
    mov x8, #139
    svc #0
1:
## r_trap
.option norelax
.text
    ld t0, 8(tp)
    ld t0, 8(t0)
    beqz t0, 1f
    sd t0, 176(a2)
    li a7, 139
    ecall
1:
# (what stands before par in such a program, so that in a guard its two branches run here one after the other, is x_seq, a_seq, r_seq of live.s)
