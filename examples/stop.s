# stop-init of kic.ki: after the start-up of a program (with an operating system), rt_sigaction makes the handler
# below the one of SIGTRAP, then a jump to main (the slot, filled in by patch-main). A stop of the program is a trap
# that tells its line (emit4, xa, xstop-raw): the handler writes "ki: stopped (exit 3) at line N" and exits with 3.
# Of a module: which one, it finds in the table that mod-table of kic.ki writes after the code.
# The handler of every program begins with x_trap, a_trap or r_trap of guard.s, before the line is taken: in a guard it goes on there instead.
# Three parts, assembled and turned into words as dot.s is:
#   a.s  llvm-mc -triple=aarch64
#   r.s  llvm-mc -triple=riscv64 -mattr=+a,+m,-c,-relax (the offsets of auipc/addi are written out: no relocations)
#   x.s  GNU as (intel syntax)
# ---- a.s
.text
init:
    sub sp, sp, #32
    adr x9, handler
    str x9, [sp]
    mov x9, #4
    str x9, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #5
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    add sp, sp, #32
slot:
    .word 0
handler:
    ldr x9, [x2, #440]
    ldr w10, [x9]
    ubfx x19, x10, #5, #16
    ldr x20, [x2, #184]
    and x20, x20, #0xffff
    adr x1, m_stop
    mov x2, #20
    tbz x19, #0, 1f
    adr x1, m_oom
    mov x2, #26
1:  mov x0, #2
    mov x8, #64
    svc #0
    cbz x20, 4f
    adr x1, m_at
    mov x2, #9
    mov x0, #2
    mov x8, #64
    svc #0
    sub sp, sp, #32
    add x1, sp, #32
    mov x3, #10
2:  udiv x4, x20, x3
    msub x5, x4, x3, x20
    add x5, x5, #48
    strb w5, [x1, #-1]!
    mov x20, x4
    cbnz x20, 2b
    add x2, sp, #32
    sub x2, x2, x1
    mov x0, #2
    mov x8, #64
    svc #0
    tbz x19, #1, 4f
    adr x1, m_mod
    mov x2, #12
    adr x10, handler - 828
    ldr x11, [x10, #8]
    lsr x11, x11, #8
    cbz x11, 6f
    add x11, x11, x10
    sub x9, x9, x10
5:  ldr w12, [x11], #4
    cmp x12, x9
    b.hi 6f
    ldr w1, [x11], #4
    add x1, x1, x10
    ldr w2, [x1], #4
    b 5b
6:
    mov x0, #2
    mov x8, #64
    svc #0
4:  adr x1, m_nl
    mov x2, #1
    mov x0, #2
    mov x8, #64
    svc #0
    mov x8, #94
    mov x0, #3
    svc #0
m_stop: .ascii "ki: stopped (exit 3)"
m_oom: .ascii "ki: out of memory (exit 3)"
m_at: .ascii " at line "
m_mod: .ascii " of a module"
m_nl: .ascii "\n"
    .balign 4
# ---- r.s
.option norelax
.text
init:
    addi sp, sp, -32
L1:
    auipc t0, 0
    addi t0, t0, 64
    sd t0, 0(sp)
    li t0, 4
    sd t0, 8(sp)
    sd zero, 16(sp)
    sd zero, 24(sp)
    li a0, 5
    mv a1, sp
    li a2, 0
    li a3, 8
    li a7, 134
    ecall
    addi sp, sp, 32
slot:
    .word 0
    .word 0
handler:
    ld s5, 176(a2)
    ld t2, 256(a2)
    srli t2, t2, 12
    srli s2, t2, 16
    lui t3, 16
    addi t3, t3, -1
    and s3, t2, t3
L2:
    auipc a1, 0
    addi a1, a1, 256
    li a2, 20
    andi t4, s2, 1
    beqz t4, 3f
L4:
    auipc a1, 0
    addi a1, a1, 256
    li a2, 26
3:  li a0, 2
    li a7, 64
    ecall
    beqz s3, 5f
L6:
    auipc a1, 0
    addi a1, a1, 254
    li a2, 9
    li a0, 2
    li a7, 64
    ecall
    addi sp, sp, -32
    addi a1, sp, 32
    li t5, 10
7:  remu t6, s3, t5
    divu s3, s3, t5
    addi t6, t6, 48
    addi a1, a1, -1
    sb t6, 0(a1)
    bnez s3, 7b
    addi a2, sp, 32
    sub a2, a2, a1
    li a0, 2
    li a7, 64
    ecall
    andi t4, s2, 2
    beqz t4, 5f
L8:
    auipc a1, 0
    addi a1, a1, 175
    li a2, 12
LB:
    auipc t0, 0
    addi t0, t0, -1044
    ld t1, 8(t0)
    srli t1, t1, 8
    beqz t1, 11f
    add t1, t1, t0
    sub s5, s5, t0
10: lwu t2, 0(t1)
    bltu s5, t2, 11f
    lwu a1, 4(t1)
    add a1, a1, t0
    lwu a2, 0(a1)
    addi a1, a1, 4
    addi t1, t1, 8
    j 10b
11:
    li a0, 2
    li a7, 64
    ecall
5:
L9:
    auipc a1, 0
    addi a1, a1, 103
    li a2, 1
    li a0, 2
    li a7, 64
    ecall
    li a7, 94
    li a0, 3
    ecall
m_stop: .ascii "ki: stopped (exit 3)"
m_oom: .ascii "ki: out of memory (exit 3)"
m_at: .ascii " at line "
m_mod: .ascii " of a module"
m_nl: .ascii "\n"
    .balign 4
# ---- x.s
.intel_syntax noprefix
.text
init:
    sub rsp, 32
    lea rax, [rip + handler]
    mov [rsp], rax
    mov qword ptr [rsp+8], 0x04000004
    mov [rsp+16], rax
    mov qword ptr [rsp+24], 0
    mov edi, 5
    mov rsi, rsp
    xor edx, edx
    mov r10d, 8
    mov eax, 13
    syscall
    add rsp, 32
slot:
    .byte 0,0,0,0,0,0,0,0,0
handler:
    mov r12, [rdx+104]
    mov r14, [rdx+168]
    mov r13, r12
    shr r13, 16
    and r12d, 0xffff
    lea rsi, [rip + m_stop]
    mov edx, 20
    test r13d, 1
    jz 1f
    lea rsi, [rip + m_oom]
    mov edx, 26
1:  mov edi, 2
    mov eax, 1
    syscall
    test r12, r12
    jz 4f
    lea rsi, [rip + m_at]
    mov edx, 9
    mov edi, 2
    mov eax, 1
    syscall
    sub rsp, 32
    lea rsi, [rsp+32]
    mov rax, r12
    mov ecx, 10
2:  xor edx, edx
    div rcx
    add dl, 48
    dec rsi
    mov [rsi], dl
    test rax, rax
    jnz 2b
    lea rdx, [rsp+32]
    sub rdx, rsi
    mov edi, 2
    mov eax, 1
    syscall
    test r13d, 2
    jz 4f
    lea rsi, [rip + m_mod]
    mov edx, 12
    # which one: base + the number at 8 of the file, shifted by 8, is a table of pairs of 4 bytes: from which address on (less base), and where the text for it is: how long, then its bytes
    lea rdi, [rip + handler - 948]
    mov r9, [rdi+8]
    shr r9, 8
    jz 6f
    add r9, rdi
    sub r14, rdi
5:  mov eax, [r9]
    cmp rax, r14
    ja 6f
    mov esi, [r9+4]
    add rsi, rdi
    mov edx, [rsi]
    add rsi, 4
    add r9, 8
    jmp 5b
6:
    mov edi, 2
    mov eax, 1
    syscall
4:  lea rsi, [rip + m_nl]
    mov edx, 1
    mov edi, 2
    mov eax, 1
    syscall
    mov eax, 231
    mov edi, 3
    syscall
m_stop: .ascii "ki: stopped (exit 3)"
m_oom: .ascii "ki: out of memory (exit 3)"
m_at: .ascii " at line "
m_mod: .ascii " of a module"
m_nl: .ascii "\n"

# ==== stop-doubt of kic.ki: the same three parts for a program that keeps the checks shown needless (kic ... doubt):
# bit 2 of the flags says "ki: the prover was wrong (exit 4)", and the exit code is 4
# ---- a2.s
.text
init:
    sub sp, sp, #32
    adr x9, handler
    str x9, [sp]
    mov x9, #4
    str x9, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #5
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    add sp, sp, #32
slot:
    .word 0
handler:
    ldr x9, [x2, #440]
    ldr w10, [x9]
    ubfx x19, x10, #5, #16
    ldr x20, [x2, #184]
    and x20, x20, #0xffff
    adr x1, m_stop
    mov x2, #20
    tbz x19, #0, 1f
    adr x1, m_oom
    mov x2, #26
1:  tbz x19, #2, 9f
    adr x1, m_bad
    mov x2, #33
9:  mov x0, #2
    mov x8, #64
    svc #0
    cbz x20, 4f
    adr x1, m_at
    mov x2, #9
    mov x0, #2
    mov x8, #64
    svc #0
    sub sp, sp, #32
    add x1, sp, #32
    mov x3, #10
2:  udiv x4, x20, x3
    msub x5, x4, x3, x20
    add x5, x5, #48
    strb w5, [x1, #-1]!
    mov x20, x4
    cbnz x20, 2b
    add x2, sp, #32
    sub x2, x2, x1
    mov x0, #2
    mov x8, #64
    svc #0
    tbz x19, #1, 4f
    adr x1, m_mod
    mov x2, #12
    adr x10, handler - 828
    ldr x11, [x10, #8]
    lsr x11, x11, #8
    cbz x11, 6f
    add x11, x11, x10
    sub x9, x9, x10
5:  ldr w12, [x11], #4
    cmp x12, x9
    b.hi 6f
    ldr w1, [x11], #4
    add x1, x1, x10
    ldr w2, [x1], #4
    b 5b
6:
    mov x0, #2
    mov x8, #64
    svc #0
4:  adr x1, m_nl
    mov x2, #1
    mov x0, #2
    mov x8, #64
    svc #0
    mov x8, #94
    ubfx x0, x19, #2, #1
    add x0, x0, #3
    svc #0
m_stop: .ascii "ki: stopped (exit 3)"
m_oom: .ascii "ki: out of memory (exit 3)"
m_at: .ascii " at line "
m_mod: .ascii " of a module"
m_bad: .ascii "ki: the prover was wrong (exit 4)"
m_nl: .ascii "\n"
    .balign 4

# ---- r2.s
.option norelax
.text
init:
    addi sp, sp, -32
L1:
    auipc t0, 0
    addi t0, t0, 64
    sd t0, 0(sp)
    li t0, 4
    sd t0, 8(sp)
    sd zero, 16(sp)
    sd zero, 24(sp)
    li a0, 5
    mv a1, sp
    li a2, 0
    li a3, 8
    li a7, 134
    ecall
    addi sp, sp, 32
slot:
    .word 0
    .word 0
handler:
    ld s5, 176(a2)
    ld t2, 256(a2)
    srli t2, t2, 12
    srli s2, t2, 16
    lui t3, 16
    addi t3, t3, -1
    and s3, t2, t3
L2:
    auipc a1, 0
    addi a1, a1, 284
    li a2, 20
    andi t4, s2, 1
    beqz t4, 3f
L4:
    auipc a1, 0
    addi a1, a1, 284
    li a2, 26
3:  andi t4, s2, 4
    beqz t4, 9f
L10:
    auipc a1, 0
    addi a1, a1, 311
    li a2, 33
9:  li a0, 2
    li a7, 64
    ecall
    beqz s3, 5f
L6:
    auipc a1, 0
    addi a1, a1, 262
    li a2, 9
    li a0, 2
    li a7, 64
    ecall
    addi sp, sp, -32
    addi a1, sp, 32
    li t5, 10
7:  remu t6, s3, t5
    divu s3, s3, t5
    addi t6, t6, 48
    addi a1, a1, -1
    sb t6, 0(a1)
    bnez s3, 7b
    addi a2, sp, 32
    sub a2, a2, a1
    li a0, 2
    li a7, 64
    ecall
    andi t4, s2, 2
    beqz t4, 5f
L8:
    auipc a1, 0
    addi a1, a1, 183
    li a2, 12
LB:
    auipc t0, 0
    addi t0, t0, -1064
    ld t1, 8(t0)
    srli t1, t1, 8
    beqz t1, 11f
    add t1, t1, t0
    sub s5, s5, t0
10: lwu t2, 0(t1)
    bltu s5, t2, 11f
    lwu a1, 4(t1)
    add a1, a1, t0
    lwu a2, 0(a1)
    addi a1, a1, 4
    addi t1, t1, 8
    j 10b
11:
    li a0, 2
    li a7, 64
    ecall
5:
L9:
    auipc a1, 0
    addi a1, a1, 144
    li a2, 1
    li a0, 2
    li a7, 64
    ecall
    li a7, 94
    srli a0, s2, 2
    andi a0, a0, 1
    addi a0, a0, 3
    ecall
m_stop: .ascii "ki: stopped (exit 3)"
m_oom: .ascii "ki: out of memory (exit 3)"
m_at: .ascii " at line "
m_mod: .ascii " of a module"
m_bad: .ascii "ki: the prover was wrong (exit 4)"
m_nl: .ascii "\n"
    .balign 4

# ---- x2.s
.intel_syntax noprefix
.text
init:
    sub rsp, 32
    lea rax, [rip + handler]
    mov [rsp], rax
    mov qword ptr [rsp+8], 0x04000004
    mov [rsp+16], rax
    mov qword ptr [rsp+24], 0
    mov edi, 5
    mov rsi, rsp
    xor edx, edx
    mov r10d, 8
    mov eax, 13
    syscall
    add rsp, 32
slot:
    .byte 0,0,0,0,0,0,0,0,0
handler:
    mov r12, [rdx+104]
    mov r14, [rdx+168]
    mov r13, r12
    shr r13, 16
    and r12d, 0xffff
    lea rsi, [rip + m_stop]
    mov edx, 20
    test r13d, 1
    jz 1f
    lea rsi, [rip + m_oom]
    mov edx, 26
1:  test r13d, 4
    jz 9f
    lea rsi, [rip + m_bad]
    mov edx, 33
9:  mov edi, 2
    mov eax, 1
    syscall
    test r12, r12
    jz 4f
    lea rsi, [rip + m_at]
    mov edx, 9
    mov edi, 2
    mov eax, 1
    syscall
    sub rsp, 32
    lea rsi, [rsp+32]
    mov rax, r12
    mov ecx, 10
2:  xor edx, edx
    div rcx
    add dl, 48
    dec rsi
    mov [rsi], dl
    test rax, rax
    jnz 2b
    lea rdx, [rsp+32]
    sub rdx, rsi
    mov edi, 2
    mov eax, 1
    syscall
    test r13d, 2
    jz 4f
    lea rsi, [rip + m_mod]
    mov edx, 12
    # which one: base + the number at 8 of the file, shifted by 8, is a table of pairs of 4 bytes: from which address on (less base), and where the text for it is: how long, then its bytes
    lea rdi, [rip + handler - 948]
    mov r9, [rdi+8]
    shr r9, 8
    jz 6f
    add r9, rdi
    sub r14, rdi
5:  mov eax, [r9]
    cmp rax, r14
    ja 6f
    mov esi, [r9+4]
    add rsi, rdi
    mov edx, [rsi]
    add rsi, 4
    add r9, 8
    jmp 5b
6:
    mov edi, 2
    mov eax, 1
    syscall
4:  lea rsi, [rip + m_nl]
    mov edx, 1
    mov edi, 2
    mov eax, 1
    syscall
    mov eax, 231
    mov edi, r13d
    shr edi, 2
    and edi, 1
    add edi, 3
    syscall
m_stop: .ascii "ki: stopped (exit 3)"
m_oom: .ascii "ki: out of memory (exit 3)"
m_at: .ascii " at line "
m_mod: .ascii " of a module"
m_bad: .ascii "ki: the prover was wrong (exit 4)"
m_nl: .ascii "\n"
