# The code kic emits for :slot, set-slot! and load-code (slot-entry, gen-set-slot, gen-load in kic.ki), for the three targets: x_ x86-64
# (GNU as), a_ AArch64, r_ RISC-V (llvm-mc). Each part is a file of its own: split at the lines ##.
#
# A function with :slot true has a cell of 8 bytes in the memory of the program: 0, or the address of the function that has taken its place.
# The 4 bytes before its entry are the address of the cell. The entry looks into the cell and goes there if it is not 0, the arguments untouched.
## x_entry
.intel_syntax noprefix
.text
    mov rcx, [0x42000000]
    test rcx, rcx
    jz 1f
    jmp rcx
1:
## x_set
# the new function on the stack, the entry of the slot in rax; its own body comes back if the two are one
.intel_syntax noprefix
.text
    mov ecx, [rax-4]
    mov rbx, [rsp]
    add rsp, 16
    cmp rbx, rax
    jne 1f
    xor ebx, ebx
1:  mov [rcx], rbx
    xor eax, eax
## x_load
# rax: the bytes, an array. Behind this piece the place of the program and of the type: [rsp+16] what the program was made with, [rsp] the type.
# The array may be longer than the file in it. After it rax is the function, or 1: these bytes were not made for this program and this type, 2: no room where they want to lie.
.intel_syntax noprefix
.text
    push r13
    push r14
    push r15
    push rbp
    mov rbp, rsp
    lea rbx, [rax+8]
    mov r12, [rax]
    mov r8d, 1
    cmp r12, 64
    jb 9f
    movabs rcx, 0x3165646f6363696b
    cmp [rbx], rcx
    jne 9f
    cmp [rbx+8], r12
    ja 9f
    mov r12, [rbx+8]
    mov rcx, [rbp+48]
    cmp [rbx+16], rcx
    jne 9f
    mov rcx, [rbp+32]
    cmp [rbx+24], rcx
    jne 9f
    push rbx
    mov rdi, [rbx+32]
    mov rsi, r12
    mov edx, 3
    mov r10d, 0x100022
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    pop rbx
    mov r8d, 2
    cmp rax, [rbx+32]
    jne 9f
    mov rdi, rax
    mov rsi, rbx
    mov rcx, r12
    rep movsb
    mov rdi, rax
    mov rsi, r12
    mov edx, 5
    mov eax, 10
    syscall
    mov r8d, 2
    test rax, rax
    jnz 9f
    mov rax, [rbx+40]
    call rax
    mov r8, rax
9:  mov rax, r8
    mov rsp, rbp
    pop rbp
    pop r15
    pop r14
    pop r13
    add rsp, 32
## a_entry
.text
    movz x16, #0
    movk x16, #0x4200, lsl #16
    ldr x16, [x16]
    cbz x16, 1f
    br x16
1:
## a_set
.text
    ldur w2, [x0, #-4]
    ldr x1, [sp], #16
    cmp x1, x0
    csel x1, xzr, x1, eq
    stlr x1, [x2]
    mov x0, #0
## a_load
.text
    stp x29, x30, [sp, #-16]!
    stp x19, x20, [sp, #-16]!
    stp x26, x28, [sp, #-16]!
    str x25, [sp, #-16]!
    add x19, x0, #8
    ldr x20, [x0]
    mov x0, #1
    cmp x20, #64
    b.lo 9f
    movz x1, #0x696b
    movk x1, #0x6363, lsl #16
    movk x1, #0x646f, lsl #32
    movk x1, #0x3165, lsl #48
    ldp x2, x3, [x19]
    cmp x1, x2
    b.ne 9f
    cmp x3, x20
    b.hi 9f
    mov x20, x3
    ldp x2, x3, [x19, #16]
    ldr x4, [sp, #64]
    ldr x5, [sp, #80]
    cmp x2, x5
    b.ne 9f
    cmp x3, x4
    b.ne 9f
    ldr x0, [x19, #32]
    mov x1, x20
    mov x2, #3
    movz x3, #0x22
    movk x3, #0x10, lsl #16
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    ldr x1, [x19, #32]
    cmp x0, x1
    mov x0, #2
    b.ne 9f
    mov x2, #0
1:  ldrb w3, [x19, x2]
    strb w3, [x1, x2]
    add x2, x2, #1
    cmp x2, x20
    b.lo 1b
    mov x2, #0
2:  add x3, x1, x2
    dc cvau, x3
    add x2, x2, #16
    cmp x2, x20
    b.lo 2b
    dsb ish
    mov x2, #0
3:  add x3, x1, x2
    ic ivau, x3
    add x2, x2, #16
    cmp x2, x20
    b.lo 3b
    dsb ish
    isb
    mov x0, x1
    mov x1, x20
    mov x2, #5
    mov x8, #226
    svc #0
    mov x1, x0
    mov x0, #2
    cbnz x1, 9f
    ldr x1, [x19, #40]
    blr x1
9:  ldr x25, [sp], #16
    ldp x26, x28, [sp], #16
    ldp x19, x20, [sp], #16
    ldp x29, x30, [sp], #16
    add sp, sp, #32
## r_entry
.option norelax
.text
    lui t0, 0x42000
    ld t0, 0(t0)
    beqz t0, 1f
    jr t0
1:
## r_set
.option norelax
.text
    lwu a2, -4(a0)
    ld a1, 0(sp)
    addi sp, sp, 16
    bne a1, a0, 1f
    li a1, 0
1:  fence rw, rw
    sd a1, 0(a2)
    li a0, 0
## r_load
.option norelax
.text
    addi sp, sp, -64
    sd ra, 0(sp)
    sd s0, 8(sp)
    sd s1, 16(sp)
    sd s2, 24(sp)
    sd s8, 32(sp)
    sd s9, 40(sp)
    sd s11, 48(sp)
    addi s1, a0, 8
    ld s2, 0(a0)
    li a0, 1
    li a1, 64
    bltu s2, a1, 9f
    li a1, 0x3165646f6363696b
    ld a2, 0(s1)
    bne a1, a2, 9f
    ld a2, 8(s1)
    bltu s2, a2, 9f
    mv s2, a2
    ld a2, 16(s1)
    ld a1, 80(sp)
    bne a1, a2, 9f
    ld a2, 24(s1)
    ld a1, 64(sp)
    bne a1, a2, 9f
    ld a0, 32(s1)
    mv a1, s2
    li a2, 3
    lui a3, 0x100
    addi a3, a3, 0x22
    li a4, -1
    li a5, 0
    li a7, 222
    ecall
    ld a1, 32(s1)
    mv a3, a0
    li a0, 2
    bne a1, a3, 9f
    mv a2, a1
    mv a3, s1
    mv a4, s2
2:  lbu a5, 0(a3)
    sb a5, 0(a2)
    addi a2, a2, 1
    addi a3, a3, 1
    addi a4, a4, -1
    bnez a4, 2b
    mv a0, a1
    mv a1, s2
    li a2, 5
    li a7, 226
    ecall
    mv a1, a0
    li a0, 2
    bnez a1, 9f
    ld a0, 32(s1)
    add a1, a0, s2
    li a2, 0
    li a7, 259
    ecall
    fence.i
    ld a1, 40(s1)
    jalr a1
9:  ld ra, 0(sp)
    ld s0, 8(sp)
    ld s1, 16(sp)
    ld s2, 24(sp)
    ld s8, 32(sp)
    ld s9, 40(sp)
    ld s11, 48(sp)
    addi sp, sp, 96
