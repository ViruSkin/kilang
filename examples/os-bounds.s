# The checks before the external functions that take an array (kic.ki: os-read, os-write, os-dents,
# os-open, os-rm, os-spawn) and in os-arg. Assembled with llvm-mc -triple=aarch64 / -triple=riscv64 -mattr=+a,+m,-c,-relax,
# and GNU as for x86-64 (os-spawn only: the rest is translated from AArch64); NN is the number of instructions
# of the system call that follows (6 for read and write, 7 for open, 5 for rm; spawn: its code, 61 / 65 / 221 bytes).
## a_span.s
    ldr x4, [x2]
    cmp x1, x4
    b.hi 1f
    sub x4, x4, x1
    cmp x0, x4
    b.ls 2f
1:  mov x0, #-1
    b 3f
2:  .fill NN, 4, 0
3:
## r_span.s
    ld t0, 0(a2)
    bltu t0, a1, 1f
    sub t0, t0, a1
    bgeu t0, a0, 2f
1:  li a0, -1
    j 3f
2:  .fill NN, 4, 0
3:
## a_open.s
    ldr x4, [x2]
    add x5, x2, #8
    add x4, x5, x4
4:  cmp x5, x4
    b.hs 1f
    ldrb w7, [x5]
    add x5, x5, #1
    cbz w7, 2f
    b 4b
1:  mov x0, #-1
    b 3f
2:  .fill NN, 4, 0
3:
## r_open.s
    ld t0, 0(a2)
    addi t1, a2, 8
    add t0, t1, t0
4:  bgeu t1, t0, 1f
    lbu t2, 0(t1)
    addi t1, t1, 1
    beqz t2, 2f
    j 4b
1:  li a0, -1
    j 3f
2:  .fill NN, 4, 0
3:
## a_rm.s
    ldr x4, [x0]
    add x5, x0, #8
    add x4, x5, x4
4:  cmp x5, x4
    b.hs 1f
    ldrb w7, [x5]
    add x5, x5, #1
    cbz w7, 2f
    b 4b
1:  mov x0, #-1
    b 3f
2:  .fill NN, 4, 0
3:
## r_rm.s
    ld t0, 0(a0)
    addi t1, a0, 8
    add t0, t1, t0
4:  bgeu t1, t0, 1f
    lbu t2, 0(t1)
    addi t1, t1, 1
    beqz t2, 2f
    j 4b
1:  li a0, -1
    j 3f
2:  .fill NN, 4, 0
3:
## a_spawn.s
    ldr x4, [x1]
    add x5, x1, #8
    add x4, x5, x4
    mov x6, #0
4:  cmp x5, x4
    b.hs 1f
    ldrb w7, [x5]
    add x5, x5, #1
    orr x2, x7, x6
    cbz x2, 2f
    mov x6, x7
    b 4b
1:  mov x0, #-1
    b 3f
2:  .fill NN, 4, 0
3:
## r_spawn.s
    ld t0, 0(a1)
    addi t1, a1, 8
    add t0, t1, t0
    li t3, 0
4:  bgeu t1, t0, 1f
    lbu t2, 0(t1)
    addi t1, t1, 1
    or t4, t2, t3
    beqz t4, 2f
    mv t3, t2
    j 4b
1:  li a0, -1
    j 3f
2:  .fill NN, 4, 0
3:
## x_spawn.s
    .intel_syntax noprefix
    mov rcx, [rbx]
    lea rdx, [rbx + 8]
    add rcx, rdx
    xor r9d, r9d
4:  cmp rdx, rcx
    jae 1f
    movzx r10d, byte ptr [rdx]
    inc rdx
    mov r8, r10
    or r8, r9
    jz 2f
    mov r9, r10
    jmp 4b
1:  mov rax, -1
    jmp 3f
2:  .fill 221, 1, 0
3:
## a_arg.s: os-arg i j (x1, x0): 0 if i >= argc or the argument ends before j; no address is made from i or j unchecked
    ldr x4, [x27]
    cmp x1, x4
    b.hs 1f
    add x1, x1, #1
    ldr x5, [x27, x1, lsl #3]
4:  ldrb w7, [x5]
    add x5, x5, #1
    cbz w7, 1f
    cbz x0, 2f
    sub x0, x0, #1
    b 4b
1:  mov x7, #0
2:  mov x0, x7
## r_arg.s
    ld t0, 0(s10)
    bgeu a1, t0, 1f
    addi a1, a1, 1
    slli a1, a1, 3
    add a1, s10, a1
    ld t1, 0(a1)
4:  lbu t2, 0(t1)
    addi t1, t1, 1
    beqz t2, 1f
    beqz a0, 2f
    addi a0, a0, -1
    j 4b
1:  li t2, 0
2:  mv a0, t2
