# The code of grow! of an array in a region (emit-grow in kic.ki) and of map-file (map-file-x86, -arm, -rv), laid into kic.ki as words. First x86-64, assembled with GNU as.
# rax, rbx, rsi, rdi, r8, r9, r10, r12 are x0 to x7 of the code for arm64, r15 the free address for arrays, fs:[8] where the room for them ends.
.intel_syntax noprefix
## grow: the new array B in rax, its length n in rbx, the place of the field in rsi; SZ (0x12345678) the size of an element
.ifdef GROW
    mov rdi, [rsi]            # A, the array in the field, and its length
    mov r8, [rdi]
    cmp rbx, r8
    ja 1f
    mov r15, rax              # long enough: B is given back
    jmp 9f
1:  mov r10, rsi
    mov r9, rdi
    mov ecx, 0x12345678       # the elements of A to the start of B
    mov rdx, r8
    imul rcx, rdx
    lea rsi, [r9+8]
    lea rdi, [rax+8]
    lea r12, [rsi+rcx+15]     # where A ends
    and r12, -16
    rep movsb
    cmp r12, rax
    je 2f
    mov [r10], rax            # something lies between them: B goes into the field
    jmp 9f
2:  mov ecx, 0x12345678       # A was the last thing allocated: B moves down onto it
    mov rdx, rbx
    imul rcx, rdx
    lea rsi, [rax+8]
    lea rdi, [r9+8]
    lea r12, [rdi+rcx+15]
    and r12, -16
    rep movsb
    mov [r9], rbx
    mov r15, r12
9:
.endif
## map-file: fd in rdi and r8, where in the file in r9, how many bytes in r12; the array is in rax
.ifdef MAPF
    mov rsi, r15              # fstat into the free memory
    mov eax, 5
    syscall
    test rax, rax
    jne 8f
    mov rax, [r15+48]         # the file has the n bytes
    cmp r9, rax
    ja 8f
    sub rax, r9
    cmp r12, rax
    ja 8f
    test r12, r12
    je 8f
    lea rdi, [r15+4103]       # the first page that begins at least 8 bytes after the free address
    and rdi, -4096
    mov rdx, r9
    and rdx, 4095
    lea rbx, [rdi+rdx]        # the bytes lie at the same place in a page as in the file
    lea rcx, [rbx+r12]
    .byte 0x64,0x48,0x8b,0x04,0x25,8,0,0,0   # mov rax, fs:[8]
    cmp rcx, rax
    ja 8f
    lea rsi, [r12+rdx]        # mmap(page, n + d, READ | WRITE, PRIVATE | FIXED | NORESERVE (so that a file may be longer than the memory), fd, off - d)
    sub r9, rdx
    mov edx, 3
    mov r10d, 0x4012
    mov eax, 9
    syscall
    cmp rax, rdi
    jne 8f
    lea rax, [rbx-8]
    mov [rax], r12
    lea r15, [rbx+r12+15]
    and r15, -16
    jmp 9f
8:  mov rax, r15              # an empty array
    xor ecx, ecx
    mov [rax], rcx
    add r15, 16
9:
.endif
# The same for arm64 (llvm-mc -triple=aarch64): B in x0, n in x1, the place of the field in x2, the size of an element in x4.
## a_grow
.text
    ldr x3, [x2]
    ldr x5, [x3]
    cmp x1, x5
    b.hi 1f
    mov x28, x0
    b 9f
1:  mov x9, x2
    mov x10, x3
    mul x16, x5, x4
    add x2, x3, #8
    add x3, x0, #8
    add x11, x2, x16
    add x11, x11, #15
    and x11, x11, #0xfffffffffffffff0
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
    cmp x11, x0
    b.eq 2f
    str x0, [x9]
    b 9f
2:  mul x16, x1, x4
    add x2, x0, #8
    add x3, x10, #8
    add x11, x3, x16
    add x11, x11, #15
    and x11, x11, #0xfffffffffffffff0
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
    str x1, [x10]
    mov x28, x11
9:
# And for riscv64 (llvm-mc -triple=riscv64 -mattr=+a,+m,-c,-relax): a0, a1, a2, a4.
## r_grow
.option norelax
.text
    ld a3, 0(a2)
    ld a5, 0(a3)
    bltu a5, a1, 1f
    mv s11, a0
    j 9f
1:  mv t2, a2
    mv t3, a3
    mul t0, a5, a4
    addi a2, a3, 8
    addi a3, a0, 8
    add t4, a2, t0
    addi t4, t4, 15
    andi t4, t4, -16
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
    beq t4, a0, 2f
    sd a0, 0(t2)
    j 9f
2:  mul t0, a1, a4
    addi a2, a0, 8
    addi a3, t3, 8
    add t4, a3, t0
    addi t4, t4, 15
    andi t4, t4, -16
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
    sd a1, 0(t3)
    mv s11, t4
9:
# map-file: fd in x9, where in the file in x10, how many bytes in x11; the array is in x0
## a_map
.text
    mov x0, x9
    mov x1, x28
    mov x8, #80
    svc #0
    cbnz x0, 8f
    ldr x12, [x28, #48]
    cmp x10, x12
    b.hi 8f
    sub x12, x12, x10
    cmp x11, x12
    b.hi 8f
    cbz x11, 8f
    add x13, x28, #4095
    add x13, x13, #8
    and x13, x13, #0xfffffffffffff000
    and x14, x10, #4095
    add x15, x13, x14
    add x12, x15, x11
    mrs x17, tpidr_el0
    ldr x17, [x17, #8]
    cmp x12, x17
    b.hi 8f
    mov x0, x13
    add x1, x11, x14
    mov x2, #3
    mov x3, #0x4012
    mov x4, x9
    sub x5, x10, x14
    mov x8, #222
    svc #0
    cmp x0, x13
    b.ne 8f
    sub x0, x15, #8
    str x11, [x0]
    add x12, x12, #15
    and x28, x12, #0xfffffffffffffff0
    b 9f
8:  str xzr, [x28]
    mov x0, x28
    add x28, x28, #16
9:
# fd in t2, where in the file in t3, how many bytes in t4; the array is in a0
## r_map
.option norelax
.text
    mv a0, t2
    mv a1, s11
    li a7, 80
    ecall
    bnez a0, 8f
    ld t5, 48(s11)
    bltu t5, t3, 8f
    sub t5, t5, t3
    bltu t5, t4, 8f
    beqz t4, 8f
    lui a2, 1
    addi a3, a2, 7
    add t1, s11, a3
    lui a3, 0xfffff
    and t1, t1, a3
    addi a2, a2, -1
    and t0, t3, a2
    add t5, t1, t0
    add a6, t5, t4
    ld a2, 8(tp)
    bltu a2, a6, 8f
    mv a0, t1
    add a1, t4, t0
    li a2, 3
    lui a3, 4
    addi a3, a3, 18
    mv a4, t2
    sub a5, t3, t0
    li a7, 222
    ecall
    bne a0, t1, 8f
    addi a0, t5, -8
    sd t4, 0(a0)
    addi a6, a6, 15
    andi s11, a6, -16
    j 9f
8:  sd zero, 0(s11)
    mv a0, s11
    addi s11, s11, 16
9:
