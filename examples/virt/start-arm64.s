// The part of the start-up of an arm64 program with no operating system that takes its exceptions (bare-start in compiler/kic.ki puts it at 0x800 of the file):
// the table of vectors, the system calls of the program (exit, write), an interrupt (hw-irq). RPI4=1: for the Raspberry Pi 4; else for the machine virt of qemu.
//   llvm-mc -triple=aarch64 -filetype=obj -defsym RPI4=0 start-arm64.s -o a.o && llvm-objcopy -O binary a.o a.bin
        .arch armv8-a
        .text
vec:    .rept 4                         // from this level with the stack of level 0
        b fault
        .space 124
        .endr
        b sync                          // from this level: a call, a fault
        .space 124
        b irq                           // an interrupt
        .space 124
        .rept 10
        b fault
        .space 124
        .endr
// 0x1000 of the file: a jump to the function interrupt of the program goes here
slot:   b fault
sync:   stp x9, x10, [sp, #-32]!
        str x11, [sp, #16]
        mrs x9, esr_el1
        lsr x9, x9, #26
        cmp x9, #0x15
        b.ne fault
        cmp x8, #94
        b.eq exit
        cmp x8, #64
        b.eq write
        mov x0, #-38
        b back
write:
        .if RPI4
        movz x9, #0xfe20, lsl #16
        movk x9, #0x1000
        .else
        movz x9, #0x900, lsl #16
        .endif
        mov x10, #0
1:      cmp x10, x2
        b.hs 3f
        .if RPI4
2:      ldr w11, [x9, #24]              // full
        tbnz w11, #5, 2b
        .endif
        ldrb w11, [x1, x10]
        strb w11, [x9]
        add x10, x10, #1
        b 1b
3:      mov x0, x2
back:   ldr x11, [sp, #16]
        ldp x9, x10, [sp], #32
        eret
fault:  mov x0, #99
exit:
        .if RPI4
        // a line "exit N" on the UART, and the end
        movz x9, #0xfe20, lsl #16
        movk x9, #0x1000
        adr x1, word
        mov x2, #6
        bl puts
        sub sp, sp, #32
        add x1, sp, #32
        mov w3, #10
        strb w3, [x1, #-1]!
        mov x4, #10
        mov x2, #1
4:      udiv x5, x0, x4
        msub x3, x5, x4, x0
        add w3, w3, #48
        strb w3, [x1, #-1]!
        add x2, x2, #1
        mov x0, x5
        cbnz x0, 4b
        bl puts
5:      msr daifset, #15
        wfe
        b 5b
puts:   ldr w11, [x9, #24]
        tbnz w11, #5, puts
        ldrb w11, [x1], #1
        strb w11, [x9]
        subs x2, x2, #1
        b.ne puts
        ret
word:   .ascii "\nexit "
        .balign 4
        .else
        sub sp, sp, #16
        movz x9, #0x26
        movk x9, #2, lsl #16
        str x9, [sp]
        str x0, [sp, #8]
        mov x1, sp
        mov x0, #0x18
        hlt #0xf000
        b .
        .endif
// an interrupt: all registers are kept, the function runs on a stack (below 0x40170000) and with memory for values (up to 0x401ff000) of its own
irq:    msr tpidr_el1, x0
        mov x0, sp
        msr tpidrro_el0, x0
        movz x0, #0x4017, lsl #16
        mov sp, x0
        sub sp, sp, #784
        stp x1, x2, [sp]
        stp x3, x4, [sp, #16]
        stp x5, x6, [sp, #32]
        stp x7, x8, [sp, #48]
        stp x9, x10, [sp, #64]
        stp x11, x12, [sp, #80]
        stp x13, x14, [sp, #96]
        stp x15, x16, [sp, #112]
        stp x17, x18, [sp, #128]
        stp x19, x20, [sp, #144]
        stp x21, x22, [sp, #160]
        stp x23, x24, [sp, #176]
        stp x25, x26, [sp, #192]
        stp x27, x28, [sp, #208]
        stp x29, x30, [sp, #224]
        mrs x1, fpsr
        mrs x2, fpcr
        stp x1, x2, [sp, #240]
        stp q0, q1, [sp, #256]
        stp q2, q3, [sp, #288]
        stp q4, q5, [sp, #320]
        stp q6, q7, [sp, #352]
        stp q8, q9, [sp, #384]
        stp q10, q11, [sp, #416]
        stp q12, q13, [sp, #448]
        stp q14, q15, [sp, #480]
        stp q16, q17, [sp, #512]
        stp q18, q19, [sp, #544]
        stp q20, q21, [sp, #576]
        stp q22, q23, [sp, #608]
        stp q24, q25, [sp, #640]
        stp q26, q27, [sp, #672]
        stp q28, q29, [sp, #704]
        stp q30, q31, [sp, #736]
        movz x26, #0x4017, lsl #16
        movz x25, #0x401f, lsl #16
        movk x25, #0xf000
        // the cause, as on RISC-V: 2^63 + 7 the timer, 2^63 + 11 another
        mrs x1, cntp_ctl_el0
        and x1, x1, #7
        mov x0, #11
        mov x2, #7
        cmp x1, #5
        csel x0, x2, x0, eq
        orr x0, x0, #0x8000000000000000
        bl slot
        ldp x1, x2, [sp, #240]
        msr fpsr, x1
        msr fpcr, x2
        ldp q0, q1, [sp, #256]
        ldp q2, q3, [sp, #288]
        ldp q4, q5, [sp, #320]
        ldp q6, q7, [sp, #352]
        ldp q8, q9, [sp, #384]
        ldp q10, q11, [sp, #416]
        ldp q12, q13, [sp, #448]
        ldp q14, q15, [sp, #480]
        ldp q16, q17, [sp, #512]
        ldp q18, q19, [sp, #544]
        ldp q20, q21, [sp, #576]
        ldp q22, q23, [sp, #608]
        ldp q24, q25, [sp, #640]
        ldp q26, q27, [sp, #672]
        ldp q28, q29, [sp, #704]
        ldp q30, q31, [sp, #736]
        ldp x3, x4, [sp, #16]
        ldp x5, x6, [sp, #32]
        ldp x7, x8, [sp, #48]
        ldp x9, x10, [sp, #64]
        ldp x11, x12, [sp, #80]
        ldp x13, x14, [sp, #96]
        ldp x15, x16, [sp, #112]
        ldp x17, x18, [sp, #128]
        ldp x19, x20, [sp, #144]
        ldp x21, x22, [sp, #160]
        ldp x23, x24, [sp, #176]
        ldp x25, x26, [sp, #192]
        ldp x27, x28, [sp, #208]
        ldp x29, x30, [sp, #224]
        ldp x1, x2, [sp]
        mrs x0, tpidrro_el0
        mov sp, x0
        mrs x0, tpidr_el1
        eret
