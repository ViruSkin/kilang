// The first 2048 bytes of kernel8.img, a program of kic for the Raspberry Pi 4 (kic arm64-rpi4). The firmware loads the file at 0x80000 and starts it there on core 0 at level 2, with no
// translation. The program behind it is moved to 0x200000 and is seen from 0x40200000 on, as on the machine virt of qemu: addresses from 0x40000000 on are the memory from 0 on, those
// from 0xc0000000 on are themselves: the devices. The video processor has the memory from 0x3b400000 to 0x3fffffff: from 0x7b400000 to 0x7fdfffff there is none (a program that takes
// so many arrays stops with 99), and 0x7fe00000 is the memory at that address, above the stack. 2 GiB of memory are needed.
//   llvm-mc -triple=aarch64 -filetype=obj rpi4.s -o a.o && llvm-objcopy -O binary a.o a.bin
        .arch armv8-a
        .text
stub:   b start
        nop
size:   .quad 0                         // how long the program is (kic)
start:  mrs x1, mpidr_el1
        ands x1, x1, #3
        b.eq 2f
1:      wfe
        b 1b
2:      adr x9, stub
        add x10, x9, #2048
        ldr x11, size
        add x11, x11, #7
        and x11, x11, #-8
        mov x12, #0x200000
3:      sub x11, x11, #8                // from the end on: it may reach into itself
        ldr x13, [x10, x11]
        str x13, [x12, x11]
        cbnz x11, 3b
        dsb sy
        ic iallu
        dsb sy
        isb
        mrs x0, CurrentEL
        cmp x0, #8
        b.ne level1
        mov x0, #0x80000000
        msr hcr_el2, x0
        mrs x0, cnthctl_el2
        orr x0, x0, #3
        msr cnthctl_el2, x0
        msr cntvoff_el2, xzr
        mov x0, #0x33ff
        msr cptr_el2, x0
        msr hstr_el2, xzr
        movz x0, #0x30d0, lsl #16
        movk x0, #0x0800
        msr sctlr_el1, x0
        mov x0, #0x3c5
        msr spsr_el2, x0
        adr x0, level1
        msr elr_el2, x0
        eret
level1: mov x0, #0x300000
        msr cpacr_el1, x0
        isb
        // the tables, from 0x100000 on, and the page of hw-get
        mov x0, #0x100000
        mov x1, #0x3000
        add x2, x0, x1
4:      str xzr, [x0], #8
        cmp x0, x2
        b.lo 4b
        mov x0, #0x110000
        add x2, x0, #0x1000
5:      str xzr, [x0], #8
        cmp x0, x2
        b.lo 5b
        mov x0, #0x100000
        mov x1, #0x2003                 // the first GiB: only this code
        movk x1, #0x10, lsl #16
        str x1, [x0]
        mov x1, #0x1003
        movk x1, #0x10, lsl #16
        str x1, [x0, #8]
        mov x1, #0x705
        movk x1, #0x4000, lsl #16
        str x1, [x0, #16]
        mov x1, #0x401
        movk x1, #0xc000, lsl #16
        str x1, [x0, #24]
        mov x3, #0x100000
        add x3, x3, #0x2000
        mov x1, #0x705
        str x1, [x3]
        mov x3, #0x100000
        add x3, x3, #0x1000
        mov x4, #0
6:      lsl x1, x4, #21
        cmp x4, #474
        b.lo 7f
        mov x1, #0x7fe00000
        cmp x4, #511
        b.eq 7f
        mov x1, #0
        b 8f
7:      add x1, x1, #0x705
8:      str x1, [x3, x4, lsl #3]
        add x4, x4, #1
        cmp x4, #512
        b.lo 6b
        dsb sy
        msr ttbr0_el1, x0
        mov x1, #0xff00
        msr mair_el1, x1
        mov x1, #0x3519
        movk x1, #0x80, lsl #16
        movk x1, #2, lsl #32
        msr tcr_el1, x1
        tlbi vmalle1
        dsb ish
        isb
        mrs x1, sctlr_el1
        mov x2, #0x1005
        orr x1, x1, x2
        bic x1, x1, #2
        msr sctlr_el1, x1
        isb
        movz x0, #0x4020, lsl #16
        movk x0, #0x0800
        msr vbar_el1, x0
        isb
        // the timer: enabled, no alarm; the controller of interrupts (GIC-400): the timer, all priorities
        mov x0, #-1
        msr cntp_cval_el0, x0
        mov x0, #1
        msr cntp_ctl_el0, x0
        movz x0, #0xff84, lsl #16
        movk x0, #0x1000
        mov w1, #1
        str w1, [x0]
        mov w1, #0x40000000
        str w1, [x0, #0x100]
        add x0, x0, #0x1000
        mov w1, #0xff
        str w1, [x0, #4]
        mov w1, #1
        str w1, [x0]
        // the UART (PL011) at the pins 14 and 15: 115200 baud of 48 MHz
        movz x0, #0xfe20, lsl #16
        ldr w1, [x0, #4]
        bic w1, w1, #0x3f000
        mov w2, #0x4000
        movk w2, #2, lsl #16
        orr w1, w1, w2
        str w1, [x0, #4]
        add x0, x0, #0x1000
        str wzr, [x0, #0x30]
        mov w1, #0x7ff
        str w1, [x0, #0x44]
        mov w1, #26
        str w1, [x0, #0x24]
        mov w1, #3
        str w1, [x0, #0x28]
        mov w1, #0x70
        str w1, [x0, #0x2c]
        mov w1, #0x301
        str w1, [x0, #0x30]
        dsb sy
        movz x0, #0x4020, lsl #16       // where the stack is set up (bare-start)
        movk x0, #0x0158
        br x0
        .org 2048
