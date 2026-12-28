# (dot a b) and (dot a i b j n) over f64 (dot-f64 in kic.ki), after the bounds were asked: x2 (rsi, a2) the first element of a, x3 (rdi, a3) that of b,
# x4 (r8, a4) how many, n. Eight sums, sum k of the products i < m, i mod 8 = k, m = n less its rest by 8; then
# ((s0 + s4) + (s2 + s6)) + ((s1 + s5) + (s3 + s7)); then the products from m on one by one. The bits of the sum in x0 (rax, a0).
## x86-64
.intel_syntax noprefix
.text
    mov r9, r8
    and r9, -8
    xorps xmm0, xmm0
    xorps xmm1, xmm1
    xorps xmm2, xmm2
    xorps xmm3, xmm3
    xor eax, eax
1:  cmp rax, r9
    jae 2f
    movupd xmm4, [rsi + rax*8]
    movupd xmm5, [rdi + rax*8]
    mulpd xmm4, xmm5
    addpd xmm0, xmm4
    movupd xmm4, [rsi + rax*8 + 16]
    movupd xmm5, [rdi + rax*8 + 16]
    mulpd xmm4, xmm5
    addpd xmm1, xmm4
    movupd xmm4, [rsi + rax*8 + 32]
    movupd xmm5, [rdi + rax*8 + 32]
    mulpd xmm4, xmm5
    addpd xmm2, xmm4
    movupd xmm4, [rsi + rax*8 + 48]
    movupd xmm5, [rdi + rax*8 + 48]
    mulpd xmm4, xmm5
    addpd xmm3, xmm4
    add rax, 8
    jmp 1b
2:  addpd xmm0, xmm2
    addpd xmm1, xmm3
    addpd xmm0, xmm1
    movapd xmm1, xmm0
    unpckhpd xmm1, xmm1
    addsd xmm0, xmm1
3:  cmp rax, r8
    jae 4f
    movsd xmm4, [rsi + rax*8]
    mulsd xmm4, [rdi + rax*8]
    addsd xmm0, xmm4
    inc rax
    jmp 3b
4:  movq rax, xmm0
## arm64
    and x6, x4, #0xfffffffffffffff8
    movi v0.2d, #0
    movi v1.2d, #0
    movi v2.2d, #0
    movi v3.2d, #0
    mov x5, #0
1:  cmp x5, x6
    b.hs 2f
    ldp q4, q5, [x2], #32
    ldp q16, q17, [x3], #32
    ldp q6, q7, [x2], #32
    ldp q18, q19, [x3], #32
    fmul v4.2d, v4.2d, v16.2d
    fmul v5.2d, v5.2d, v17.2d
    fmul v6.2d, v6.2d, v18.2d
    fmul v7.2d, v7.2d, v19.2d
    fadd v0.2d, v0.2d, v4.2d
    fadd v1.2d, v1.2d, v5.2d
    fadd v2.2d, v2.2d, v6.2d
    fadd v3.2d, v3.2d, v7.2d
    add x5, x5, #8
    b 1b
2:  fadd v0.2d, v0.2d, v2.2d
    fadd v1.2d, v1.2d, v3.2d
    fadd v0.2d, v0.2d, v1.2d
    faddp d0, v0.2d
3:  cmp x5, x4
    b.hs 4f
    ldr d4, [x2], #8
    ldr d5, [x3], #8
    fmul d4, d4, d5
    fadd d0, d0, d4
    add x5, x5, #1
    b 3b
4:  fmov x0, d0
## riscv64
    andi a6, a4, -8
    fmv.d.x ft0, zero
    fmv.d.x ft1, zero
    fmv.d.x ft2, zero
    fmv.d.x ft3, zero
    fmv.d.x ft4, zero
    fmv.d.x ft5, zero
    fmv.d.x ft6, zero
    fmv.d.x ft7, zero
    li a5, 0
1:  bgeu a5, a6, 2f
    fld ft8, 0(a2)
    fld ft9, 0(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft0, ft0, ft8
    fld ft8, 8(a2)
    fld ft9, 8(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft1, ft1, ft8
    fld ft8, 16(a2)
    fld ft9, 16(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft2, ft2, ft8
    fld ft8, 24(a2)
    fld ft9, 24(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft3, ft3, ft8
    fld ft8, 32(a2)
    fld ft9, 32(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft4, ft4, ft8
    fld ft8, 40(a2)
    fld ft9, 40(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft5, ft5, ft8
    fld ft8, 48(a2)
    fld ft9, 48(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft6, ft6, ft8
    fld ft8, 56(a2)
    fld ft9, 56(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft7, ft7, ft8
    addi a2, a2, 64
    addi a3, a3, 64
    addi a5, a5, 8
    j 1b
2:  fadd.d ft0, ft0, ft4
    fadd.d ft1, ft1, ft5
    fadd.d ft2, ft2, ft6
    fadd.d ft3, ft3, ft7
    fadd.d ft0, ft0, ft2
    fadd.d ft1, ft1, ft3
    fadd.d ft0, ft0, ft1
3:  bgeu a5, a4, 4f
    fld ft8, 0(a2)
    fld ft9, 0(a3)
    fmul.d ft8, ft8, ft9
    fadd.d ft0, ft0, ft8
    addi a2, a2, 8
    addi a3, a3, 8
    addi a5, a5, 1
    j 3b
4:  fmv.x.d a0, ft0
