# The code that kic emits for (split a k l r body) (split-start, split-end in kic.ki).
# Assembled as dot.s is. SZ is the size of an element (put in by kic; 0x12345678 on x86-64); LM loads the end of
# the room for arrays (with no operating system kic puts a constant there).
## a_s1.s
.text
    ldr x2, [x1]
    cmp x0, x2
    b.ls 1f
    mov x0, #3
    mov x8, #94
    svc #0
1:  sub x3, x2, x0
SZ: movz x5, #0
    add x4, x1, #8
    madd x4, x0, x5, x4
    str x0, [x1]
    mov x6, x28
    str x3, [x6]
    mul x3, x3, x5
    add x5, x6, #8
    add x7, x5, x3
    add x7, x7, #15
    and x28, x7, #0xfffffffffffffff0
LM: mrs x7, tpidr_el0
    ldr x7, [x7, #8]
    cmp x28, x7
    b.ls 2f
    mov x0, #3
    mov x8, #94
    svc #0
2:  lsr x7, x3, #3
3:  cbz x7, 4f
    ldr x2, [x4], #8
    str x2, [x5], #8
    sub x7, x7, #1
    b 3b
4:  and x7, x3, #7
5:  cbz x7, 6f
    ldrb w2, [x4], #1
    strb w2, [x5], #1
    sub x7, x7, #1
    b 5b
6:  mov x0, x6
## a_s2.s
.text
    ldr x3, [x6]
    add x2, x0, x3
    str x2, [x1]
SZ: movz x5, #0
    add x4, x1, #8
    madd x4, x0, x5, x4
    mul x3, x3, x5
    add x5, x6, #8
    lsr x7, x3, #3
3:  cbz x7, 4f
    ldr x2, [x5], #8
    str x2, [x4], #8
    sub x7, x7, #1
    b 3b
4:  and x7, x3, #7
5:  cbz x7, 6f
    ldrb w2, [x5], #1
    strb w2, [x4], #1
    sub x7, x7, #1
    b 5b
6:  mov x28, x6
    ldr x0, [sp], #16
## r_s1.s
.option norelax
.text
    ld a2, 0(a1)
    bgeu a2, a0, 1f
    li a0, 3
    li a7, 94
    ecall
1:  sub a3, a2, a0
SZ: addi a5, zero, 0
    addi a4, a1, 8
    mul a7, a0, a5
    add a4, a4, a7
    sd a0, 0(a1)
    mv a6, s11
    sd a3, 0(a6)
    mul a3, a3, a5
    addi a5, a6, 8
    add a7, a5, a3
    addi a7, a7, 15
    andi s11, a7, -16
LM: ld a7, 8(tp)
    nop
    bgeu a7, s11, 2f
    li a0, 3
    li a7, 94
    ecall
2:  srli a7, a3, 3
3:  beqz a7, 4f
    ld a2, 0(a4)
    sd a2, 0(a5)
    addi a4, a4, 8
    addi a5, a5, 8
    addi a7, a7, -1
    j 3b
4:  andi a7, a3, 7
5:  beqz a7, 6f
    lb a2, 0(a4)
    sb a2, 0(a5)
    addi a4, a4, 1
    addi a5, a5, 1
    addi a7, a7, -1
    j 5b
6:  mv a0, a6
## r_s2.s
.option norelax
.text
    ld a3, 0(a6)
    add a2, a0, a3
    sd a2, 0(a1)
SZ: addi a5, zero, 0
    addi a4, a1, 8
    mul a7, a0, a5
    add a4, a4, a7
    mul a3, a3, a5
    addi a5, a6, 8
    srli a7, a3, 3
3:  beqz a7, 4f
    ld a2, 0(a5)
    sd a2, 0(a4)
    addi a4, a4, 8
    addi a5, a5, 8
    addi a7, a7, -1
    j 3b
4:  andi a7, a3, 7
5:  beqz a7, 6f
    lb a2, 0(a5)
    sb a2, 0(a4)
    addi a4, a4, 1
    addi a5, a5, 1
    addi a7, a7, -1
    j 5b
6:  mv s11, a6
    ld a0, 0(sp)
    addi sp, sp, 16
## x_s1.s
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
    mov r8, r15
    mov [r8], rdi
    mov r9d, 0x12345678
    imul rax, r9
    lea rsi, [rbx+rax+8]
    imul rdi, r9
    mov rdx, rdi
    lea rcx, [r8+8]
    lea r15, [rcx+rdi+15]
    and r15, -16
    cmp r15, fs:[8]
    jbe 2f
    mov edi, 3
    mov eax, 231
    syscall
2:  mov rdi, rcx
    mov rcx, rdx
    rep movsb
    mov rax, r8
## x_s2.s
.intel_syntax noprefix
.text
    mov rdx, [r10]
    lea rsi, [rax+rdx]
    mov [rbx], rsi
    mov r9d, 0x12345678
    imul rax, r9
    lea rdi, [rbx+rax+8]
    imul rdx, r9
    lea rsi, [r10+8]
    mov rcx, rdx
    rep movsb
    mov r15, r10
    mov rax, [rsp]
    add rsp, 16
