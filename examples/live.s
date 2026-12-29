# (live-at T top x e c) (gen-live in kic.ki): the memory of (box e) of the thread is, while e runs, that below the address top, whose state lies after it as
# that of a thread lies after its limit (box.s): the words from 128 to 936 of the two change places. Before the first time that state is all 0: it is made then.
# The word 936 is not 0 in a live memory: par then runs its branches one after the other (x_seq), for the cells of a worker come from memory of its own.
#   swap   top in x0 (rax, a0)
#   map    os-map: fd, the address, how many bytes, where in the file; fd 2^64-1: memory of no file, at an address where nothing is (17 = EEXIST, negated, else)
#   unmap  os-unmap: the address, how many bytes
#   save   os-save: fd, the address, how many bytes, where in the file (pwrite64)
## x_swap
.intel_syntax noprefix
.text
    cmp qword ptr [rax+128], 0
    jne 1f
    mov [rax+128], rax
    mov rcx, rax
    movabs rdx, 0x1000000000
    sub rcx, rdx
    mov [rax+136], rcx
    mov qword ptr [rax+936], 1
1:  mov rcx, fs:[8]
    mov edx, 808
2:  mov rsi, [rcx+rdx+128]
    mov rdi, [rax+rdx+128]
    mov [rcx+rdx+128], rdi
    mov [rax+rdx+128], rsi
    sub edx, 8
    jns 2b
## x_seq
.intel_syntax noprefix
.text
    mov rcx, fs:[8]
    mov rdx, [rcx+8]
    or rdx, [rcx+936]
    .byte 0x0f, 0x85, 0xa9, 0x01, 0, 0
## a_swap
.text
    ldr x9, [x0, #128]
    cbnz x9, 1f
    str x0, [x0, #128]
    mov x9, #0x1000000000
    sub x9, x0, x9
    str x9, [x0, #136]
    mov x9, #1
    str x9, [x0, #936]
1:  mrs x9, tpidr_el0
    ldr x9, [x9, #8]
    add x9, x9, #128
    add x10, x0, #128
    mov x11, #102
2:  ldr x12, [x9]
    ldr x13, [x10]
    str x13, [x9], #8
    str x12, [x10], #8
    sub x11, x11, #1
    cbnz x11, 2b
## a_seq
# after the bytes of the frame were put into x2; the jump goes to N9 of a64_p.s
.text
    mrs x16, tpidr_el0
    ldr x16, [x16, #8]
    ldr x17, [x16, #936]
    ldr x16, [x16, #8]
    orr x16, x16, x17
    cbnz x16, .+552
## r_swap
.option norelax
.text
    ld t0, 128(a0)
    bnez t0, 1f
    sd a0, 128(a0)
    li t0, 0x1000000000
    sub t0, a0, t0
    sd t0, 136(a0)
    li t0, 1
    sd t0, 936(a0)
1:  ld t0, 8(tp)
    mv t1, a0
    li t2, 102
2:  ld t3, 128(t0)
    ld t4, 128(t1)
    sd t4, 128(t0)
    sd t3, 128(t1)
    addi t0, t0, 8
    addi t1, t1, 8
    addi t2, t2, -1
    bnez t2, 2b
## r_seq
# after the bytes of the frame were put into a2; the jump goes to N9 of rv_p.s
.option norelax
.text
    ld t0, 8(tp)
    ld t1, 936(t0)
    ld t0, 8(t0)
    or t0, t0, t1
    beqz t0, .+8
    j .+588
## x_map
# (the arguments in rax, rbx, rsi, rdi)
.intel_syntax noprefix
.text
    mov r8, rax
    mov r9, rdi
    mov rdi, rbx
    mov edx, 3
    mov r10d, 0x4012
    cmp r8, -1
    jne 1f
    mov r10d, 0x104022
1:  mov eax, 9
    syscall
## x_unmap
.intel_syntax noprefix
.text
    mov rdi, rax
    mov rsi, rbx
    mov eax, 11
    syscall
## x_save
.intel_syntax noprefix
.text
    mov r10, rdi
    mov rdx, rsi
    mov rdi, rax
    mov rsi, rbx
    mov eax, 18
    syscall
## a_map
.text
    mov x9, x0
    mov x0, x1
    mov x1, x2
    mov x5, x3
    mov x4, x9
    mov x2, #3
    mov x3, #0x4012
    cmn x4, #1
    b.ne 1f
    mov x3, #0x4022
    movk x3, #0x10, lsl #16
1:  mov x8, #222
    svc #0
## r_map
.option norelax
.text
    mv t0, a0
    mv a0, a1
    mv a1, a2
    mv a5, a3
    mv a4, t0
    li a2, 3
    li a3, 0x4012
    li t1, -1
    bne a4, t1, 1f
    li a3, 0x104022
1:  li a7, 222
    ecall
## a_unmap
.text
    mov x8, #215
    svc #0
## a_save
.text
    mov x8, #68
    svc #0
## r_unmap
.text
    li a7, 215
    ecall
## r_save
.text
    li a7, 68
    ecall
