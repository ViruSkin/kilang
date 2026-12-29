# The end of the start-up of a riscv64 program with no operating system (bare-start in compiler/kic.ki puts it at 0x5c0 of the code, after the loop of the other harts): the traps of
# the hart that runs the program, with its interrupts (hw-irq). SIFIVE=1: also what the HiFive Unleashed (sifive_u of qemu) has otherwise than the machine virt; bare-start sends the
# old places there (start at 0x4, put at 0xe8, exit at 0x11c, pmp at 0x390).
#   llvm-mc -triple=riscv64 -mattr=+m,+a,+f,+d -filetype=obj -defsym SIFIVE=0 start-riscv64.s -o a.o && llvm-objcopy -O binary a.o a.bin
        .text
        .option norvc
        .option norelax
        .set base, . - 0x5c0
# a jump to the function interrupt of the program goes here
slot:   j fault
        nop
# a trap. mscratch is not 0 while code runs in user mode (hw-user)
trap:   csrrw sp, mscratch, sp
        bnez sp, user
        lui sp, 0x7fc00                 # 0xff800000: a stack of its own
        slli sp, sp, 1
        addi sp, sp, -528
        sd t0, 40(sp)
        csrr t0, mcause
        bltz t0, irq
        ld t0, 40(sp)
        li sp, 0
        csrrw sp, mscratch, sp
        j call
user:   j base + 0x14c
call:   j base + 0xa0
fault:  j base + 0x118
irq:    sd ra, 8(sp)
        csrrw ra, mscratch, x0
        sd ra, 16(sp)
        sd gp, 24(sp)
        sd tp, 32(sp)
        .irp r, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
        sd x\r, 8*\r(sp)
        .endr
        .irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
        fsd f\r, 256+8*\r(sp)
        .endr
        frcsr t1
        sd t1, 512(sp)
        lui s9, 0x7fc80                 # its memory for values, 0xff900000 to 0xffa00000 (hw-get has 0xff880000)
        slli s9, s9, 1
        lui s8, 0x7fd00
        slli s8, s8, 1
        mv a0, t0
        jal slot
        ld t1, 512(sp)
        fscsr t1
        .irp r, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
        fld f\r, 256+8*\r(sp)
        .endr
        .irp r, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
        ld x\r, 8*\r(sp)
        .endr
        ld sp, 16(sp)
        mret
        .if SIFIVE
        .org slot + 0x280
# hart 0 has no floating point and sleeps; hart 1 runs the program; the others wait for hw-start
start:  beqz t0, 1f
        addi t1, t0, -1
        bnez t1, 2f
        lui t0, 0x10010                 # the UART sends
        li t1, 1
        sw t1, 8(t0)
        lui t0, 0x7fc40                 # the page of hw-get, 0
        slli t0, t0, 1
        lui t1, 1
        add t1, t0, t1
3:      sd x0, 0(t0)
        addi t0, t0, 8
        bltu t0, t1, 3b
        j base + 0x20
1:      csrw mie, x0
        wfi
        j 1b
2:      j base + 0x4d8
        .org slot + 0x2e0
put:    lui t0, 0x10010                 # a byte (t2) once the UART can take it
7:      lw a0, 0(t0)
        bltz a0, 7b
        sw t2, 0(t0)
        j base + 0xec
        .org slot + 0x300
# a line "exit N" on the UART, and the end
exit:   lui t0, 0x10010
        lui sp, 0x7fc00
        slli sp, sp, 1
        li t1, 10
        addi a1, sp, -1
        sb t1, 0(a1)
4:      remu t2, a0, t1
        divu a0, a0, t1
        addi t2, t2, 48
        addi a1, a1, -1
        sb t2, 0(a1)
        bnez a0, 4b
        li t2, 32
        sb t2, -1(a1)
        li t2, 116
        sb t2, -2(a1)
        li t2, 105
        sb t2, -3(a1)
        li t2, 120
        sb t2, -4(a1)
        li t2, 101
        sb t2, -5(a1)
        li t2, 10
        sb t2, -6(a1)
        addi a1, a1, -6
5:      lw t2, 0(t0)
        bltz t2, 5b
        lbu t2, 0(a1)
        sw t2, 0(t0)
        addi a1, a1, 1
        bltu a1, sp, 5b
6:      csrci mstatus, 8
        wfi
        j 6b
        .org slot + 0x3a0
# user-enter (its 0x390): only 8 entries of the PMP here, the last is that of hw-user
pmp:    csrw pmpaddr7, t0
        li t0, 0x1f
        slli t0, t0, 56
        csrs pmpcfg0, t0
        j base + 0x39c
        .endif
