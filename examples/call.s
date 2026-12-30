# (os-call n a b c d e f): kic.ki emits these words. Assembled with llvm-mc -triple=aarch64 / -triple=riscv64.
## a_call.s
mov x8, x0
mov x0, x1
mov x1, x2
mov x2, x3
mov x3, x4
mov x4, x5
mov x5, x6
svc #0
## r_call.s
mv a7, a0
mv a0, a1
mv a1, a2
mv a2, a3
mv a3, a4
mv a4, a5
mv a5, a6
ecall
## x_call.s: the number is in rax, a to f in rbx, rsi, rdi, r8, r9, r10
mov rdx, rdi
mov rdi, rbx
xchg r10, r8
xchg r8, r9
syscall
