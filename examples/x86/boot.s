# boot.s: a program of kic for x86-64 with no operating system: this file is a UEFI application (PE32+, BOOTX64.EFI) that
# carries the program (payload), takes the machine from the firmware and runs it in ring 0. What the program asks of Linux with
# syscall is answered here (sys): write to the serial ports, exit, the clock; the rest is -ENOSYS.
# Memory of the program, by its own addresses: 0x400000 to 0x44000000, one block of 2 MiB pages; all the physical memory (and the
# registers of devices) is at 0x8000000000 + its address.
        .intel_syntax noprefix
        .code64
        .set VLO, 0x400000
        .set VHI, 0x44000000
        .set FAR, 0x7f8000000000 # entry 255 of the root: what lies above 512 GiB, as asked for (hw-call 9)
        .set PHYS, 0x8000000000
        .set INFO, 0x42001000   # what the program is told of the machine: see info below; the map of memory of UEFI at INFO + 0x1000
# Every processor h (as many as the tables of ACPI name, at most 4093, which is what a GDT has room for) has 4 pages, see pcof: its table for user mode (the first entry the program's, the second
# all the physical memory for this code), a stack, its numbers (PC, below) and task state, a stack for NMI and double faults.
        .set CTX, 0             # the registers it runs (an array of hw-user: see utrap)
        .set KRSP, 8            # the stack of the kernel while hart 0 runs a program
        .set STATE, 16          # 0 idle, 1 to run, 2 stopped
        .set CAUSE, 24
        .set DEADLINE, 32       # when its slice is over (hw-time)
        .set ARMED, 40          # what its timer was set to for that
        .set STOP, 48           # 1: it is to stop now
        .set INUSER, 56
        .set APIC, 64
        .set SCRATCH, 72
        .set FPOWN, 80          # 1 + the slot whose floating point registers it holds
        .set HERE, 88           # 1 once it is up
        .set SLEEPS, 96
        .set NO, 104
        .set WOKEN, 112         # an interrupt came while hart 0 waited
        .set TSS, 256
# r: a processor, becomes the address of its numbers. Those of processor 0 are in this image, those of the others in memory of the firmware
# (npcs of them; if there was none, or a system that did not know of it started this one, there are 8 in the image)
        .macro pcof r
        test \r, \r
        jz 71f
        shl \r, 14
        add \r, pcsp[rip]
        jmp 72f
71:     lea \r, pcs[rip+0x2000]
72:
        .endm
        .globl base
base:                           # (from this file by first: objcopy leaves a reference to a global name as it is)
first:  .ascii "MZ"
        .org 0x3c
        .long 0x80
        .long again - base      # 0x40: where a running system starts this one (hw-call 7)
        .org 0x80
        .ascii "PE\0\0"
        .word 0x8664, 1
        .long 0, 0, 0
        .word 240, 0x22e
        .word 0x20b, 0
        .long image_size - 0x1000, 0, 0
        .long efi_main - base, 0x1000
        .quad 0x100000
        .long 0x1000, 0x1000
        .word 0,0, 0,0, 0,0
        .long 0, image_size, 0x1000, 0
        .word 10, 0             # EFI application; not one for NX (0x100): its section is written and run, and GRUB refuses the two together
        .quad 0x10000, 0x10000, 0, 0
        .long 0, 16
        .fill 16, 8, 0
        .ascii ".all\0\0\0\0"
        .long image_size - 0x1000, 0x1000, image_size - 0x1000, 0x1000, 0, 0, 0, 0xe0000060
        .org 0x1000

efi_main:                       # rcx: the handle of the image, rdx: the system table
        push rbx
        push rbp
        sub rsp, 0x68
        mov rbx, rdx
        mov rbp, rcx
        mov r12, [rbx+96]       # boot services
        lea rdi, msg_hi[rip]
        call puts
        # the block of the program, 2 MiB more than it needs so that it can be aligned
        xor ecx, ecx
        mov edx, 2
        mov r8d, (VHI + 0x200000) >> 12
        lea r9, block[rip]
        call [r12+40]           # AllocatePages
        lea rdi, msg_nomem[rip]
        test rax, rax
        jnz fail
        mov rax, block[rip]
        add rax, 0x1fffff
        and rax, -0x200000
        mov block[rip], rax
        xor ecx, ecx
        inc ecx                 # AllocateMaxAddress: 3 pages below 640 KiB
        mov edx, 2
        mov r8d, 3
        lea r9, low[rip]
        mov qword ptr [r9], 0x9ffff
        call [r12+40]
        test rax, rax
        jz 1f
        mov qword ptr low[rip], 0
1:      # the time of day
        mov rax, [rbx+88]
        lea rcx, i_time[rip]
        xor edx, edx
        call [rax+24]           # GetTime
        rdtsc
        shl rdx, 32
        or rax, rdx
        mov i_timet[rip], rax
        # ACPI: the table of the firmware with the GUID of ACPI 2
        mov rcx, [rbx+104]
        mov rdx, [rbx+112]
        movabs rax, 0x11d3e4f18868e871
        movabs r8, 0x81883cc7800022bc
1:      jrcxz 3f
        cmp [rdx], rax
        jne 2f
        cmp [rdx+8], r8
        jne 2f
        mov r9, [rdx+16]
        mov i_rsdp[rip], r9
2:      add rdx, 24
        dec rcx
        jmp 1b
3:      # the processors that the MADT of ACPI names, and 4 pages for each
        xor r14d, r14d
        mov rsi, i_rsdp[rip]
        test rsi, rsi
        jz 9f
        mov rsi, [rsi+24]       # XSDT
        test rsi, rsi
        jz 9f
        mov edi, [rsi+4]
        add rdi, rsi
        add rsi, 36
4:      cmp rsi, rdi
        jae 9f
        mov rdx, [rsi]
        add rsi, 8
        cmp dword ptr [rdx], 0x43495041 # APIC
        jne 4b
        mov ecx, [rdx+4]
        add rcx, rdx
        add rdx, 44
5:      cmp rdx, rcx
        jae 8f
        mov r8d, [rdx+4]        # of the kind 0 the flags are here, of the kind 9 (x2APIC) behind
        movzx eax, byte ptr [rdx]
        test eax, eax
        jz 6f
        mov r8d, [rdx+8]
        cmp eax, 9
        jne 7f
6:      test r8d, 3             # there, or can be
        jz 7f
        inc r14d
7:      movzx eax, byte ptr [rdx+1]
        test eax, eax
        jz 8f
        add rdx, rax
        jmp 5b
8:      cmp r14d, 8
        jbe 9f
        mov eax, 4093
        cmp r14d, eax
        cmova r14d, eax
        mov ecx, 1              # AllocateMaxAddress: below 512 GiB
        mov edx, 2
        lea r8d, [r14*4]
        lea r9, i_low[rip+8]
        movabs rax, 0x7fffffffff
        mov [r9], rax
        call [r12+40]
        test rax, rax
        jz 1f
        xor r14d, r14d
        mov i_low[rip+8], r14
1:      or i_low[rip+8], r14
9:      # how fast the counter of the processor counts: over 50 ms of the firmware's clock
        rdtsc
        shl rdx, 32
        lea r13, [rax+rdx]
        mov ecx, 50000
        call [r12+248]          # Stall
        rdtsc
        shl rdx, 32
        add rax, rdx
        sub rax, r13
        imul rax, rax, 20
        mov i_hz[rip], rax
        # the screen, if the firmware has one (GOP): its first pixel, width, height, pixels a line
        lea rcx, gopid[rip]
        xor edx, edx
        lea r8, gop[rip]
        call [r12+320]          # LocateProtocol
        test rax, rax
        jnz 4f
        mov rax, gop[rip]
        mov rax, [rax+24]       # its mode
        mov rcx, [rax+24]
        mov i_fb[rip], rcx
        mov rcx, [rax+8]
        mov edx, [rcx+4]
        mov i_fbw[rip], rdx
        mov edx, [rcx+8]
        mov i_fbh[rip], rdx
        mov edx, [rcx+32]
        mov i_fbl[rip], rdx
4:
        # the map of memory, then ExitBootServices with its key; both again if the map changed meanwhile
        mov r13d, 8
1:      mov qword ptr mapsize[rip], 0x8000
        lea rcx, mapsize[rip]
        lea rdx, memmap[rip]
        lea r8, mapkey[rip]
        lea r9, dsize[rip]
        lea rax, dver[rip]
        mov [rsp+32], rax
        call [r12+56]           # GetMemoryMap
        lea rdi, msg_map[rip]
        test rax, rax
        jnz fail
        mov rcx, rbp
        mov rdx, mapkey[rip]
        call [r12+232]          # ExitBootServices
        test rax, rax
        jz 2f
        dec r13d
        jnz 1b
        lea rdi, msg_exit[rip]
        jmp fail
2:      xor r15d, r15d
        jmp go
# From a system that runs already, not from the firmware: this image lies at its address rsi (rdx bytes) in all the physical memory;
# what the firmware told is taken from where that system had it (INFO)
again:  cli
        mov i_img[rip], rsi
        mov i_imgn[rip], rdx
        mov esi, INFO
        lea rdi, info[rip]
        push qword ptr i_packn[rip]
        push qword ptr i_img[rip]
        push qword ptr i_imgn[rip]
        mov ecx, 20
        rep movsq
        pop qword ptr i_imgn[rip]
        pop qword ptr i_img[rip]
        pop qword ptr i_packn[rip]
        mov rax, i_block[rip]
        mov block[rip], rax
        mov rax, i_map[rip]
        mov mapsize[rip], rax
        mov rax, i_dsize[rip]
        mov dsize[rip], rax
        mov rax, i_low[rip]
        mov low[rip], rax
        mov esi, INFO + 0x1000
        lea rdi, memmap[rip]
        mov ecx, 0x1000
        rep movsq
        movabs r15, PHYS
go:     cli                     # r15: what the addresses of this code are more than those of the memory it is in
        cld
        # the tables: 0..2 GiB by pages of 2 MiB from the block (nothing below 4 MiB), 512 GiB of physical memory by pages of 1 GiB
        lea rdi, pd[rip]
        mov rax, block[rip]
        or rax, 0x83
        mov ecx, VLO >> 21
3:      lea rdx, [rcx-0]
        mov r8, rcx
        shl r8, 21
        add r8, rax
        mov [rdi+rdx*8], r8
        inc ecx
        cmp ecx, VHI >> 21
        jb 3b
        lea rsi, pdpt0[rip]
        lea rax, [rdi+3]
        sub rax, r15
        mov [rsi], rax
        add rax, 0x1000
        mov [rsi+8], rax
        lea rdx, pdpt1[rip]
        mov eax, 0x83
        xor ecx, ecx
4:      mov [rdx+rcx*8], rax
        add rax, 0x40000000
        inc ecx
        cmp ecx, 512
        jb 4b
        lea rdx, pdptx[rip]
        mov eax, 0x83
        xor ecx, ecx
4:      mov [rdx+rcx*8], rax
        add rax, 0x40000000
        inc ecx
        cmp ecx, 512
        jb 4b
        lea r8, pmlx[rip]
        lea rax, [rsi+3]
        sub rax, r15
        mov [r8], rax
        lea rax, [rdx+3]
        sub rax, r15
        mov [r8+8], rax
        lea rdx, pdpt1[rip]
        # the first 4 GiB by pages of 2 MiB, what lies above the memory there (the registers of devices) not cached
        lea r9, memmap[rip]
        mov r10, mapsize[rip]
        add r10, r9
        xor r11d, r11d
1:      cmp r9, r10
        jae 3f
        mov eax, [r9]
        dec eax
        cmp eax, 10
        jae 2f
        cmp eax, 7              # 8: unusable
        je 2f
        mov rax, [r9+24]
        shl rax, 12
        add rax, [r9+8]
        mov rcx, rax
        shr rcx, 32
        jnz 2f
        cmp rax, r11
        cmova r11, rax
2:      add r9, dsize[rip]
        jmp 1b
3:      lea r8, pdlow[rip]
        xor ecx, ecx
        mov eax, 0x83
4:      mov r9, rax
        cmp r9, r11
        jb 5f
        or r9, 0x18
5:      mov [r8+rcx*8], r9
        add rax, 0x200000
        inc ecx
        cmp ecx, 2048
        jb 4b
        lea rax, [r8+3]
        sub rax, r15
        mov [rdx], rax
        add rax, 0x1000
        mov [rdx+8], rax
        add rax, 0x1000
        mov [rdx+16], rax
        add rax, 0x1000
        mov [rdx+24], rax
        lea r8, pml4[rip]
        lea rax, [rsi+3]
        sub rax, r15
        mov [r8], rax
        lea rax, [rdx+3]
        sub rax, r15
        mov [r8+8], rax
        # through a copy of the firmware's table with ours for the physical memory, to the high address of this code, then ours alone
        mov r9, cr3
        and r9, -0x1000
        add r9, r15
        lea r10, pmlt[rip]
        xor ecx, ecx
5:      mov rax, [r9+rcx*8]
        mov [r10+rcx*8], rax
        inc ecx
        cmp ecx, 512
        jb 5b
        lea rax, [rdx+3]
        sub rax, r15
        mov [r10+8], rax
        mov rax, cr4
        and rax, ~0x20080       # no PCID, no global pages for now
        mov cr4, rax
        sub r10, r15
        sub r8, r15
        mov cr3, r10
        movabs r11, PHYS
        lea rax, high[rip]
        add rax, r11
        sub rax, r15
        jmp rax
high:   lea rsp, stk_end[rip]
        mov cr3, r8
        mov rdi, i_fb[rip]      # the screen: black
        test rdi, rdi
        jz 1f
        movabs rax, PHYS
        add rdi, rax
        mov scr[rip], rdi
        mov rcx, i_fbh[rip]
        imul rcx, i_fbl[rip]
        xor eax, eax
        rep stosd
1:      # the serial ports: 115200, 8 bits, a queue
        mov ecx, 0x3f8
2:      lea edx, [rcx+3]
        mov al, 0x80
        out dx, al
        mov edx, ecx
        mov al, 1
        out dx, al
        lea edx, [rcx+1]
        xor eax, eax
        out dx, al
        lea edx, [rcx+3]
        mov al, 3
        out dx, al
        lea edx, [rcx+2]
        mov al, 7
        out dx, al
        lea edx, [rcx+4]
        mov al, 3
        out dx, al
        lea edx, [rcx+1]
        xor eax, eax
        out dx, al
        sub ecx, 0x100
        cmp ecx, 0x2f8
        je 2b
        # the table of interrupts
        lea rdi, idt[rip]
        lea rax, vec0[rip]
        xor ecx, ecx
6:      mov [rdi], ax
        mov word ptr [rdi+2], 8
        mov word ptr [rdi+4], 0x8e00
        mov rdx, rax
        shr rdx, 16
        mov [rdi+6], dx
        shr rdx, 16
        mov [rdi+8], edx
        add rax, 16
        add rdi, 16
        inc ecx
        cmp ecx, 256
        jb 6b
        mov byte ptr idt[rip+16*3+5], 0xee      # int3 from ring 3 too
        mov byte ptr idt[rip+16*2+4], 1         # these on a stack of their own
        mov byte ptr idt[rip+16*8+4], 1
        mov byte ptr idt[rip+16*18+4], 1
        lea rax, idt[rip]
        mov idtr[rip+2], rax
        lea rax, gdt[rip]
        mov gdtr[rip+2], rax
        # hw-time counts 10 MHz: the counter of the processor * tmul / 2^64
        mov edx, 10000000
        xor eax, eax
        div qword ptr i_hz[rip]
        mov tmul[rip], rax
        mov dword ptr fpinit[rip+24], 0x1f80
        lea rax, pcs[rip+0x2000]
        mov pcsp[rip], rax
        mov rax, i_low[rip+8]
        mov ecx, eax
        and ecx, 4095
        jz 1f
        mov npcs[rip], rcx
        and rax, -4096
        movabs rdx, PHYS + 0x2000
        add rax, rdx
        mov pcsp[rip], rax
1:      xor ebx, ebx
        call cpuinit
        call others
        # the memory of the program: zero, then its bytes
        mov edi, VLO
        mov ecx, (VHI - VLO) >> 3
        xor eax, eax
        rep stosq
        mov edi, VLO
        lea rsi, payload[rip]
        mov ecx, offset payload_size
        rep movsb
        mov rax, block[rip]
        mov i_block[rip], rax
        mov rax, mapsize[rip]
        mov i_map[rip], rax
        mov rax, dsize[rip]
        mov i_dsize[rip], rax
        mov rax, low[rip]
        mov i_low[rip], rax
        lea rax, pack[rip]
        shl rax, 25
        shr rax, 25
        mov i_pack[rip], rax
        lea rax, pml4[rip]
        shl rax, 25
        shr rax, 25
        mov i_pml4[rip], rax
        mov edi, INFO
        lea rsi, info[rip]
        mov ecx, 20
        rep movsq
        mov edi, INFO + 0x1000
        lea rsi, memmap[rip]
        mov ecx, 0x1000
        rep movsq
        # its stack as Linux leaves it: argc 1, argv, no environment
        mov esp, VHI - 64
        mov qword ptr [rsp], 1
        lea rax, name[rip]
        mov [rsp+8], rax
        mov eax, VLO
        mov rax, [rax+24]
        jmp rax

fail:   call puts
        add rsp, 0x68
        pop rbp
        pop rbx
        mov eax, 1
        ret

# ---- the calls of the program: rax the number, rdi, rsi, rdx, r10, r8, r9; in ring 0, on the stack of the program
sys:    cmp eax, 1
        je sys_write
        cmp eax, 231
        je sys_exit
        cmp eax, 60
        je sys_exit
        cmp eax, 158
        je sys_prctl
        cmp eax, 13
        je sys_sigact
        cmp eax, 228
        je sys_clock
        cmp eax, 0x1006
        jbe 1f
        cmp eax, 0x1100
        je hw_call
2:      mov rax, -38
        jmp back
1:      sub eax, 0x1000
        jb 2b
        push rdx
        lea rdx, hwtab[rip]
        movsxd rax, dword ptr [rdx+rax*4]
        add rax, rdx
        pop rdx
        jmp rax
back:   push r11                # sysret would go to ring 3
        popfq
        jmp rcx
sys_write:
        push rcx
        push rdx
        push rsi
        push rdi
        mov rcx, rdx
        jrcxz 2f
1:      mov al, [rsi]
        call putc
        inc rsi
        dec rcx
        jnz 1b
2:      pop rdi
        pop rsi
        pop rdx
        pop rcx
        mov rax, rdx
        jmp back
sys_prctl:                      # ARCH_SET_FS
        push rcx
        push rdx
        mov ecx, 0xc0000100
        mov rax, rsi
        mov rdx, rsi
        shr rdx, 32
        wrmsr
        pop rdx
        pop rcx
        xor eax, eax
        jmp back
sys_sigact:                     # SIGTRAP: a stop of the program (int3) goes to its handler
        mov rax, [rsi]
        mov trap[rip], rax
        xor eax, eax
        jmp back
sys_clock:                      # the counter of the processor as seconds and nanoseconds
        push rcx
        push rdx
        rdtsc
        shl rdx, 32
        or rax, rdx
        xor edx, edx
        mov rcx, i_hz[rip]
        div rcx
        mov [rsi], rax
        mov rax, rdx
        mov edx, 1000000000
        mul rdx
        div rcx
        mov [rsi+8], rax
        pop rdx
        pop rcx
        xor eax, eax
        jmp back
sys_exit:
        mov rbx, rdi
        lea rdi, msg_code[rip]
        call puts
        mov rax, rbx
        call hex
        lea rdi, msg_nl[rip]
        call puts
reset:  mov ecx, 0x4000         # let the serial ports send what they have
1:      pause
        in al, 0x80
        loop 1b
        mov dx, 0xcf9
        mov al, 2
        out dx, al
        mov al, 6
        out dx, al
2:      hlt
        jmp 2b

# ---- faults: the vector, the error code, rip and cr2, and the machine starts again
        .balign 16
vec0:   .set i, 0
        .rept 256
        .balign 16
        .if (i == 8) || (i == 10) || (i == 11) || (i == 12) || (i == 13) || (i == 14) || (i == 17) || (i == 21)
        .else
        push 0
        .endif
        push i
        jmp vec
        .set i, i + 1
        .endr
vec:    test byte ptr [rsp+24], 3
        jnz utrap
        cmp dword ptr [rsp], 0x40
        jb 2f
        # an interrupt that ends hlt
        push rax
        push rcx
        push rdx
        cmp dword ptr [rsp+24], 0x40
        jne 3f
        mov qword ptr pcs[rip+0x2000+ARMED], 0  # (another processor's timer: only one time more is set)
3:      mov qword ptr pcs[rip+0x2000+WOKEN], 1
        call eoi
        pop rdx
        pop rcx
        pop rax
        add rsp, 16
        iretq
2:      cmp dword ptr [rsp], 3
        jne 1f
        cmp qword ptr trap[rip], 0
        je 1f
        # a stop of kic: its handler finds rdi at 0x68 of a context
        mov rsp, [rsp+40]
        and rsp, -16
        sub rsp, 0x100
        mov [rsp+0x68], rdi
        mov rdx, rsp
        sub rsp, 8
        jmp trap[rip]
1:      lea rdi, msg_fault[rip]
        call puts
        pop rax
        call hex
        pop rax
        call hex
        mov rax, [rsp]
        call hex
        mov rax, cr2
        call hex
        lea rdi, msg_nl[rip]
        call puts
        jmp reset

# ---- the serial ports: COM1 (qemu) and COM2 (the BMC of the server), 115200; keep all registers but rax
putc:   call putscr
        cmp al, 10
        jne putc1
        mov al, 13
        call putc1
        mov al, 10
putc1:  push rdx
        push rcx
        push rbx
        mov bl, al
        mov edx, 0x3fd
1:      in al, dx               # no port there: all ones
        cmp al, 0xff
        je 4f
        mov ecx, 100000
2:      in al, dx
        test al, 0x20
        jnz 3f
        dec ecx
        jnz 2b
        jmp 4f
3:      sub edx, 5
        mov al, bl
        out dx, al
        add edx, 5
4:      cmp edx, 0x2fd
        je 5f
        mov edx, 0x2fd
        jmp 1b
5:      pop rbx
        pop rcx
        pop rdx
        ret
# the screen, if there is one: cells of 8 x 16; at the bottom it goes on at the top (to read a screen back is slow), the next line empty
putscr: cmp qword ptr scr[rip], 0
        je 9f
        push rax
        push rcx
        push rdx
        push rsi
        push rdi
        push r8
        push r9
        movzx r8d, al
        cmp r8d, 10
        je 5f
        cmp r8d, 8
        je 7f
        sub r8d, 32
        jb 8f
        cmp r8d, 95
        jae 8f
        imul r8d, r8d, 11
        lea rsi, font[rip]
        add rsi, r8
        call cell
        mov ecx, 11
1:      mov dl, [rsi]
        mov r9d, 8
        push rdi
2:      shr dl, 1
        sbb eax, eax
        and eax, 0xc8c8c8
        mov [rdi], eax
        add rdi, 4
        dec r9d
        jnz 2b
        pop rdi
        add rdi, r8
        inc rsi
        dec ecx
        jnz 1b
        mov eax, scrx[rip]
        inc eax
        mov scrx[rip], eax
        shl eax, 3
        add eax, 8
        cmp rax, i_fbw[rip]
        jbe 8f
5:      mov dword ptr scrx[rip], 0      # the next line, made empty, and the one after it (where the last output ends)
        mov eax, scry[rip]
        inc eax
        mov ecx, eax
        inc ecx
        shl ecx, 4
        cmp rcx, i_fbh[rip]
        jbe 6f
        xor eax, eax
6:      mov scry[rip], eax
        call cell
        mov rcx, r8
        shl rcx, 2              # 16 lines of r8 bytes, by 4
        xor eax, eax
        rep stosd
        jmp 8f
7:      cmp dword ptr scrx[rip], 0
        je 8f
        dec dword ptr scrx[rip]
8:      pop r9
        pop r8
        pop rdi
        pop rsi
        pop rdx
        pop rcx
        pop rax
9:      ret
cell:   mov r8, i_fbl[rip]      # rdi: the first pixel of the cell at hand, r8: bytes a line
        shl r8, 2
        mov edi, scry[rip]
        shl rdi, 4
        imul rdi, r8
        mov eax, scrx[rip]
        shl eax, 5
        add rdi, rax
        add rdi, scr[rip]
        ret
puts:   mov al, [rdi]           # the string at rdi, ended by 0
        test al, al
        jz 1f
        call putc
        inc rdi
        jmp puts
1:      ret
hex:    push rcx
        push rdx
        mov rdx, rax
        mov ecx, 16
1:      rol rdx, 4
        mov al, dl
        and al, 15
        add al, 48
        cmp al, 58
        jb 2f
        add al, 39
2:      call putc
        dec ecx
        jnz 1b
        mov al, 32
        call putc
        pop rdx
        pop rcx
        ret

# ---- what Ki asks as hw-* (kic x86_64-efi), and hw-call; user mode; the other processors
hwtab:  .long hw_wait - hwtab, hw_time - hwtab, hw_freq - hwtab, hw_alarm - hwtab, hw_user - hwtab, hw_start - hwtab, hw_hart - hwtab

now:    push rdx                # rax: the time, 10 MHz
        rdtsc
        shl rdx, 32
        or rax, rdx
        mul qword ptr tmul[rip]
        mov rax, rdx
        pop rdx
        ret
arm:    push rcx                # the timer of this processor at rax (hw-time; 2^64 - 1: never)
        push rdx
        inc rax
        jz 1f
        dec rax
        mul qword ptr i_hz[rip]
        mov ecx, 10000000
        cmp rdx, rcx
        jae 2f
        div rcx
        or rax, 1
        jmp 1f
2:      xor eax, eax
1:      mov rdx, rax
        shr rdx, 32
        mov ecx, 0x6e0
        wrmsr
        pop rdx
        pop rcx
        ret
eoi:    mov ecx, 0x80b
        xor eax, eax
        xor edx, edx
        wrmsr
        ret
ipi:    push rax                # wake the processor whose numbers are at rdx (vector 0x41)
        push rcx
        push rdx
        mov rdx, [rdx+APIC]
        mov eax, 0x41
        mov ecx, 0x830
        mfence
        wrmsr
        pop rdx
        pop rcx
        pop rax
        ret

hw_time: call now
        jmp back
hw_freq: mov eax, 10000000
        jmp back
hw_alarm:                       # the timer itself is set when hart 0 sleeps or runs a program (a wrmsr is dear)
        mov pcs[rip+0x2000+DEADLINE], rdi
        xor eax, eax
        jmp back
alarm:  push rax                # hart 0's timer, if it is not set so already
        mov rax, pcs[rip+0x2000+DEADLINE]
        cmp rax, pcs[rip+0x2000+ARMED]
        je 1f
        mov pcs[rip+0x2000+ARMED], rax
        call arm
1:      pop rax
        ret
hw_wait:                        # sleep until an interrupt; not if another hart has stopped meanwhile. First it looks for a while (50 us):
        push rcx                # what is awaited is mostly near, and to sleep and to be woken takes longer
        push rdx
        push r8
        call now
        lea r8, [rax+500]
        mov qword ptr pcs[rip+0x2000+WOKEN], 0
        sti
1:      call stopped
        je 3f
        cmp qword ptr pcs[rip+0x2000+WOKEN], 0
        jne 3f
        pause
        call now
        cmp rax, pcs[rip+0x2000+DEADLINE]
        jae 3f
        cmp rax, r8
        jb 1b
        cli
        call alarm
        mov qword ptr pcs[rip+0x2000+SLEEPS], 1
        mfence
        call stopped
        je 3f
        cmp qword ptr pcs[rip+0x2000+WOKEN], 0
        jne 3f
        sti
        hlt
3:      cli
        mov qword ptr pcs[rip+0x2000+SLEEPS], 0
        pop r8
        pop rdx
        pop rcx
        xor eax, eax
        jmp back
stopped:                        # has another hart stopped (the flag z)?
        mov rdx, pcsp[rip]
        mov ecx, npcs[rip]
        dec ecx
1:      add rdx, 0x4000
        cmp qword ptr [rdx+STATE], 2
        je 2f
        dec ecx
        jnz 1b
        dec ecx                 # not z
2:      ret
hw_user:                        # rdi: the array (its length, then the elements)
        mov rax, -1
        cmp qword ptr [rdi], 68
        jb back
        push rbx
        push rbp
        push rdx
        push rsi
        push rdi
        push r8
        push r9
        push r10
        push r12
        push r13
        push r14
        push r15
        push rcx
        push r11
        lea rbx, pcs[rip+0x2000]
        mov [rbx+KRSP], rsp
        mov qword ptr [rbx+INUSER], 1
        mfence
        call stopped            # another hart has stopped: the kernel is to see to that first
        je 9f
        add rdi, i_block[rip]   # where the array is in all the physical memory
        movabs rax, PHYS + 8
        lea rcx, [rdi+rax]
        jmp enter
9:      movabs rbp, 0x8000000000000007
        jmp u_ret
hw_start:                       # rdi: the hart, rsi: the array, rdx: from which element
        mov rax, -1
        test rdi, rdi
        jz back
        cmp rdi, npcs[rip]
        jae back
        push rcx
        push rdx
        mov rcx, [rsi]
        sub rcx, 68
        jb 1f
        cmp rdx, rcx
        ja 1f
        push rsi
        lea rcx, [rsi+rdx*8]
        add rcx, i_block[rip]
        movabs rax, PHYS + 8
        add rcx, rax
        cmp qword ptr [rcx+35*8], 4096
        jae 3f                  # the program has said where the floating point registers go
        mov rax, rdx
        xor edx, edx
        mov esi, 68
        div rsi
        mov [rcx+35*8], rax
        cmp qword ptr [rcx+35*8], 512
        jb 3f
        pop rsi                 # no such slot: -1
        mov rax, -1
        jmp 1f
3:
        mov rdx, rdi
        pcof rdx
        pop rsi
        mov rax, -1
        cmp qword ptr [rdx+HERE], 1
        jne 1f
        mov [rdx+CTX], rcx
        mov qword ptr [rdx+STOP], 0
        mov qword ptr [rdx+STATE], 1
        mfence
        cmp qword ptr [rdx+SLEEPS], 0
        je 2f
        call ipi
2:      xor eax, eax
1:      pop rdx
        pop rcx
        jmp back
hw_hart:                        # rdi: the hart: why it stopped (then it is idle), 2^64 - 1 it runs, - 2 idle, - 3 there is none
        mov rax, -3
        cmp rdi, npcs[rip]
        jae back
        push rdx
        push rcx
        mov rdx, rdi
        pcof rdx
        cmp qword ptr [rdx+HERE], 1
        jne 1f
        mov rcx, [rdx+STATE]
        mov rax, -1
        cmp rcx, 1
        je 1f
        mov rax, -2
        jb 1f
        mov rax, [rdx+CAUSE]
        mov qword ptr [rdx+STATE], 0
1:      pop rcx
        pop rdx
        jmp back
hw_call:                        # rdi: what; rsi, rdx: with what. 0 the byte of port rsi, 1 rdx to it, 2 the slice of hart rsi ends at rdx (0: now),
        push rcx                # 3 a random number (0: none), 4 start the machine again, 5 the APIC of hart rsi, 6 the time now in counts of the processor, 7 start the system in the rdx bytes at rsi,
                        # 8 the rdx bytes of memory at rsi (whole pages) are read only until the machine is reset (see lock),
                        # 9 where the program finds the physical address rsi as memory of the kind rdx (see far)
        push rdx
        mov ecx, edi
        test ecx, ecx
        jz 10f
        dec ecx
        jz 11f
        dec ecx
        jz 12f
        dec ecx
        jz 13f
        dec ecx
        jz reset
        dec ecx
        jz 15f
        dec ecx
        jz 16f
        dec ecx
        jz 17f
        dec ecx
        jz 18f
        dec ecx
        jz 19f
        mov rax, -38
        jmp 9f
19:     call far
        jmp 9f
18:     call lock
        jmp 9f
17:     lea rax, pmlx[rip]      # 7: start the image of rdx bytes at the address rsi in its place; it lies in memory that does not run here
        shl rax, 25
        shr rax, 25
        mov cr3, rax
        movabs rax, PHYS
        mov ecx, [rax+rsi+0x40]
        add rcx, rsi
        add rax, rcx
        jmp rax
10:     mov edx, esi
        xor eax, eax
        in al, dx
        jmp 9f
11:     mov eax, edx
        mov edx, esi
        out dx, al
        jmp 9f
12:     cmp rsi, npcs[rip]
        jae 9f
        mov rcx, rsi
        pcof rcx
        test rdx, rdx
        jnz 3f
        mov qword ptr [rcx+STOP], 1
        mov rdx, rcx
        call ipi
        jmp 9f
3:      mov [rcx+DEADLINE], rdx
        jmp 9f
13:     mov ecx, 100
4:      rdrand rax
        jc 9f
        loop 4b
        xor eax, eax
        jmp 9f
15:     xor eax, eax
        cmp rsi, npcs[rip]
        jae 9f
        mov rdx, rsi
        pcof rdx
        mov rax, [rdx+APIC]
        jmp 9f
16:     rdtsc
        shl rdx, 32
        or rax, rdx
9:      pop rdx
        pop rcx
        jmp back

# rax: where the program finds the physical address rsi, as memory of the kind rdx. 0: below 512 GiB that is PHYS + rsi, cached unless the
# processor is told otherwise (MTRR); what lies above (registers of devices) is not cached. 1: never cached. 2: not cached, but writes
# are put together (write-combining: the memory of a video card; the order of writes is lost until sfence). But for PHYS the GiB that
# rsi is in is shown from now on, not run: up to 512 of them, the next free place of FAR for each new one (a kind of a GiB is one),
# so that those asked for one after another lie side by side. rax 0: no place is left, the processor has no such address, there is no
# such kind, or a GiB below 512 GiB has memory in it: to show that a second time would be a way around lock, and memory both cached
# and not. After lock too, so written through pmlx. Uses rcx, rdx
far:    push rbx
        push rdi
        push r8
        push r9
        mov r9, rdx
        cmp r9, 2
        ja 8f
        mov rcx, rsi
        shr rcx, 39
        jnz 1f
        movabs rax, PHYS
        add rax, rsi
        test r9, r9
        jz 9f
        # the first 4 GiB: what lies above the memory there is shown not cached already
        mov rcx, rsi
        shr rcx, 32
        jnz 5f
        cmp r9, 1
        jne 5f
        mov rcx, rsi
        shr rcx, 21
        lea rdi, pdlow[rip]
        mov rcx, [rdi+rcx*8]
        and ecx, 0x18
        cmp ecx, 0x18
        je 9f
5:      mov r8, rsi             # is there memory in this GiB?
        shr r8, 30
        lea rdi, memmap[rip]
        mov rbx, mapsize[rip]
        add rbx, rdi
6:      cmp rdi, rbx
        jae 1f
        mov eax, [rdi]
        dec eax
        cmp eax, 10
        jae 7f
        cmp eax, 7              # 8: unusable
        je 7f
        mov rax, [rdi+8]
        mov rcx, [rdi+24]
        test rcx, rcx
        jz 7f
        shl rcx, 12
        lea rcx, [rax+rcx-1]
        shr rax, 30
        shr rcx, 30
        cmp rax, r8
        ja 7f
        cmp rcx, r8
        jae 8f
7:      add rdi, dsize[rip]
        jmp 6b
1:      mov eax, 0x80000008     # how many bits an address has
        cpuid
        mov ecx, eax
        mov rax, rsi
        shr rax, cl
        jnz 8f
        mov r8, rsi
        shr r8, 30
        shl r8, 30
        or r8, 0x8b             # 0x08: entry 1 of the PAT (cpuinit), 0x18: entry 3
        cmp r9, 2
        je 1f
        or r8, 0x10
1:      bts r8, 63
        lea rdi, pdfar[rip]
        xor ecx, ecx
2:      mov rax, [rdi+rcx*8]
        and rax, ~0x60          # the processor notes there that it was used
        cmp rax, r8
        je 4f
        test rax, rax
        jz 3f
        inc ecx
        cmp ecx, 512
        jb 2b
8:      xor eax, eax
        jmp 9f
3:      mov rdx, cr3
        lea rax, pmlx[rip]
        shl rax, 25
        shr rax, 25
        mov cr3, rax
        mov [rdi+rcx*8], r8
        lea rax, pdfar[rip+3]
        shl rax, 25
        shr rax, 25
        mov pml4[rip+255*8], rax
        mov cr3, rdx
4:      mov eax, ecx
        shl rax, 30
        mov edx, esi
        and edx, 0x3fffffff
        or rax, rdx
        movabs rdx, FAR
        add rax, rdx
9:      pop r9
        pop r8
        pop rdi
        pop rbx
        ret

# The rdx bytes at the address rsi of memory (whole pages) are read only from now on, and do not run; no call takes that back. The first
# time also this code and its tables, and the code of the program (0x400000 to 0x800000): read and run only; all other memory
# does not run in ring 0. The third entry of the root, which a program may have made (pages of 1 GiB of the same memory, at 2^40), is
# kept the same. The tables are changed through others (pmlx) that are used for nothing else but the start of another system. It keeps a
# stray write of the program from its code and its files; the tables of its user programs are its own to make. rax: 0, -22 or -12
lock:   mov rax, rsi
        or rax, rdx
        test eax, 0xfff
        mov rax, -22
        jnz 9f
        push rdi
        push rsi
        push rdx
        push rbx
        push r8
        push r9
        push r10
        push r11
        push r12
        push r13
        mov r12, cr3
        lea rax, pmlx[rip]
        shl rax, 25
        shr rax, 25
        mov cr3, rax
        mov r13, rsi            # what was asked for
        lea rbx, [rsi+rdx]
        movabs r9, 0x7ffffffffffffffd   # neither written nor run ...
        cmp byte ptr locked[rip], 0
        jne 5f
        mov byte ptr locked[rip], 1
        # nothing runs ...
        lea rdi, pdpt1[rip+32]
        mov ecx, 508
        call noexec
        lea rdi, pdlow[rip]
        mov ecx, 2048
        call noexec
        lea rdi, pd[rip+(VLO+0x400000)/0x40000]
        mov ecx, 1024 - (VLO + 0x400000) / 0x200000
        call noexec
        # ... but the program and this code, which are not written
        and qword ptr pd[rip+VLO/0x40000], -3
        and qword ptr pd[rip+VLO/0x40000+8], -3
        lea rdi, first[rip]
        shl rdi, 25
        shr rdi, 25
        lea rsi, tables[rip]
        shl rsi, 25
        shr rsi, 25
        xor r8d, r8d
        call prot
        jc 8f
        mov rdi, rsi
        lea rsi, lock_end[rip]
        shl rsi, 25
        shr rsi, 25
        mov r8d, 1
        shl r8, 63              # ... but these do not run
        call prot
        jc 8f
        mov rdi, block[rip]
        add rdi, VLO
        lea rsi, [rdi+0x400000]
        call prot
        jc 8f
5:      mov r8d, 1
        shl r8, 63
        mov rdi, r13
        mov rsi, rbx
        call prot
        jc 8f
        xor r13d, r13d
        jmp 6f
8:      mov r13, -12
6:      mov rdi, pml4[rip+16]   # what the program made of the same memory at 2^40
        test dil, 1
        jz 7f
        call tab
        lea rsi, pdpt1[rip]
        xor ecx, ecx
1:      mov rax, [rdi+rcx*8]
        test al, 1
        jz 2f
        test al, 0x80
        jz 2f
        shl rax, 12
        shr rax, 42
        cmp rax, 512
        jae 2f
        mov rax, [rsi+rax*8]
        mov [rdi+rcx*8], rax
2:      inc ecx
        cmp ecx, 512
        jb 1b
7:      mov cr3, r12
        mov rax, r13
        pop r13
        pop r12
        pop r11
        pop r10
        pop r9
        pop r8
        pop rbx
        pop rdx
        pop rsi
        pop rdi
9:      ret
noexec: bts qword ptr [rdi], 63 # ecx entries at rdi
        add rdi, 8
        dec ecx
        jnz noexec
        ret
tab:    shr rdi, 12             # the table that the entry rdi names
        shl rdi, 24
        shr rdi, 12
        movabs rax, PHYS
        add rdi, rax
        ret
# The pages from rdi to rsi: & r9, | r8. Carry: no more pages for tables. Keeps rsi, r8, r9, rbx
prot:   cmp rdi, rsi
        jae 9f
        mov rax, rdi
        shr rax, 30
        cmp rax, 512
        jae 9f
        lea rdx, pdpt1[rip]
        lea rdx, [rdx+rax*8]
        mov ecx, 21
        call split
        jc 8f
        mov rax, rdi
        shr rax, 21
        and eax, 511
        lea rdx, [rdx+rax*8]
        test edi, 0x1fffff
        jnz 2f
        lea rax, [rdi+0x200000]
        cmp rax, rsi
        ja 2f
        test byte ptr [rdx], 0x80
        jz 2f
        mov ecx, 0x200000
        jmp 3f
2:      mov ecx, 12
        call split
        jc 8f
        mov rax, rdi
        shr rax, 12
        and eax, 511
        lea rdx, [rdx+rax*8]
        mov ecx, 0x1000
3:      mov rax, [rdx]
        and rax, r9
        or rax, r8
        mov [rdx], rax
        add rdi, rcx
        jmp prot
9:      clc
8:      ret
# rdx: an entry; if it is a large page, a table of pages of 2^cl takes its place; rdx: that table
split:  mov rax, [rdx]
        test al, 0x80
        jz 3f
        mov r10d, spares[rip]
        cmp r10d, 16
        stc
        je 4f
        inc dword ptr spares[rip]
        shl r10d, 12
        lea r11, spare[rip]
        add r10, r11
        cmp cl, 12
        jne 1f
        and eax, ~0x80
        # (the upper half of rax: taken again, a 32 bit operation clears it)
        mov r11, [rdx]
        shr r11, 32
        shl r11, 32
        or rax, r11
1:      push rdi
        mov edi, 1
        shl rdi, cl
        xor r11d, r11d
2:      mov [r10+r11*8], rax
        add rax, rdi
        inc r11d
        cmp r11d, 512
        jb 2b
        pop rdi
        shl r10, 25
        shr r10, 25
        lea rax, [r10+3]
        mov [rdx], rax
3:      push rdi
        mov rdi, rax
        call tab
        mov rdx, rdi
        pop rdi
        clc
4:      ret

# Run the program whose registers are at rcx on this processor (rbx: its numbers). The elements, laid out as on RISC-V, so that a
# kernel for both sees the call of a program alike: 2 rsp, 4 the base of fs, 8 rbx, 9 rbp, 10 to 15 rdi rsi rdx r10 r8 r9 (the
# arguments of a call; 10 is its result too), 17 rax (the number of a call, as RISC-V has it), 18 to 21 r12 to r15, 28 rcx, 29 r11,
# 30 the flags, 32 rip (at a call 4 bytes before the instruction after it), 33 the address of a fault, 34 the root of its tables
# (its page in bits 0 to 43; bit 44: a table of four levels, else of three, for the first 512 GiB), 35 where its floating point registers are kept: a slot (0 to 511) here, or an
# address, a multiple of 64 as the program sees all the physical memory (PHYS + ...): 1024 bytes of its own, as many as it has memory for, 36 0: those are fresh; 37 to 40 of a call:
# 1, rip, rax and rdi as they were (rip still there: the call is made again; 4 past it: it is done)
enter:  mov [rbx+CTX], rcx
        lea rsp, [rbx]
        # its slice
        mov rax, [rbx+DEADLINE]
        cmp rax, [rbx+ARMED]
        je 7f
        mov [rbx+ARMED], rax
        call arm
7:        cmp qword ptr [rbx+STOP], 0     # (never hart 0) it was told to stop before it began
        je 1f
        movabs rbp, 0x8000000000000007
        jmp u_other
1:      # floating point
        mov rsi, [rcx+35*8]     # 512 and more: the address of the place for them
        cmp rsi, 512
        mov rdi, rsi
        jae 5f
        mov rdi, [rcx+35*8]
        and edi, 511
        mov rsi, rdi
        shl rsi, 10
        lea rax, fpa[rip]
        add rsi, rax
        inc edi
5:
        mov r8, [rbx+NO]
        inc r8d
        cmp qword ptr [rcx+36*8], 0
        jne 2f
        mov qword ptr [rcx+36*8], 1
        lea rsi, fpinit[rip]
        jmp 3f
2:      cmp [rbx+FPOWN], rdi
        jne 3f
        cmp [rsi+1000], r8
        je 4f
3:      mov eax, 7
        xor edx, edx
        xrstor64 [rsi]
        mov [rbx+FPOWN], rdi
4:      # its tables
        mov rax, [rcx+34*8]
        shl rax, 20
        shr rax, 8
        lea rdi, [rbx-0x2000]
        bt qword ptr [rcx+34*8], 44
        mov rdx, rcx
        mov ecx, 32
        cld
        jc 1f
        or rax, 7               # three levels: entry 0, and nothing left in 2 to 33 of what ran here before
        stosq
        add rdi, 8
        xor eax, eax
        rep stosq
        jmp 2f
1:      movabs rsi, PHYS        # four: entry 0 and 2 to 33 (1 TiB to 17 TiB) of its root; 1 is for this code
        add rsi, rax
        movsq
        add rsi, 8
        add rdi, 8
        rep movsq
2:      mov rcx, rdx
        lea rax, [rbx-0x2000]
        shl rax, 25
        shr rax, 25
        mov cr3, rax
        # a call: done, or to be made again
        mov rsi, [rcx+32*8]
        cmp qword ptr [rcx+37*8], 0
        je 6f
        mov qword ptr [rcx+37*8], 0
        cmp qword ptr [rcx+39*8], 56
        jne 8f
        mov rax, [rcx+13*8]     # clone: its last two arguments back in their places (u_keep)
        mov rdx, [rcx+14*8]
        mov [rcx+13*8], rdx
        mov [rcx+14*8], rax
8:      mov rax, [rcx+38*8]
        cmp rsi, rax
        jne 5f
        add rsi, 2
        mov rax, [rcx+39*8]
        mov [rcx+17*8], rax
        jmp 6f
5:      add rax, 4
        cmp rsi, rax
        jne 6f
        mov rax, [rcx+10*8]
        mov [rcx+17*8], rax
        mov rax, [rcx+40*8]
        mov [rcx+10*8], rax
6:      movabs rdi, 0x7fffffffffff
        and rsi, rdi
        mov rax, [rcx+4*8]
        and rax, rdi
        wrfsbase rax
        mov rax, [rcx+2*8]
        and rax, rdi
        push 0x1b
        push rax
        mov rax, [rcx+30*8]
        and eax, 0xcd5
        or eax, 0x202
        push rax
        push 0x23
        push rsi
        mov rbx, [rcx+8*8]
        mov rbp, [rcx+9*8]
        mov rdi, [rcx+10*8]
        mov rsi, [rcx+11*8]
        mov rdx, [rcx+12*8]
        mov r10, [rcx+13*8]
        mov r8, [rcx+14*8]
        mov r9, [rcx+15*8]
        mov rax, [rcx+17*8]
        mov r12, [rcx+18*8]
        mov r13, [rcx+19*8]
        mov r14, [rcx+20*8]
        mov r15, [rcx+21*8]
        mov r11, [rcx+29*8]
        mov rcx, [rcx+28*8]
        iretq

# A call: the numbers of the processor are at its other base of gs (swapgs), the end of its stack among them (in its task state)
        .balign 16
callin: swapgs
        cmp qword ptr gs:[NO], 0
        jne 1f
        cmp qword ptr gs:[INUSER], 0
        jne 1f
        swapgs
        jmp sys                 # the kernel itself
1:      mov gs:[SCRATCH], rsp
        mov rsp, gs:[TSS+4]
        push 0x1b
        push qword ptr gs:[SCRATCH]
        swapgs
        push r11
        push 0x23
        push rcx
        push 0
        push 256
        jmp utrap

# A program was stopped: on the stack of the processor the number of the vector (256: a call), the error code, rip, cs, flags, rsp, ss
utrap:  push r15
        push r14
        push r13
        push r12
        push r11
        push r10
        push r9
        push r8
        push rdi
        push rsi
        push rbp
        push rbx
        push rdx
        push rcx
        push rax
        cld
        lea rbx, [rsp+176]
        mov rdi, [rsp+120]
        cmp edi, 256
        je u_call
        cmp edi, 0x40
        jae u_int
        cmp edi, 14
        je u_page
        lea rbp, [rdi+64]
        cmp edi, 3
        jne u_keep
        mov ebp, 3
        jmp u_keep
u_page: mov rax, [rsp+128]
        mov ebp, 12
        test al, 16
        jnz u_keep
        mov ebp, 15
        test al, 2
        jnz u_keep
        mov ebp, 13
        jmp u_keep
u_int:  call eoi
        cmp edi, 0x40
        jne 1f
        mov qword ptr [rbx+ARMED], 0
        call now
        add rax, 16             # (the two counts are rounded)
        cmp rax, [rbx+DEADLINE]
        jae 3f
        mov rax, [rbx+DEADLINE] # not over yet: set again
        mov [rbx+ARMED], rax
        call arm
        jmp u_on
1:      cmp edi, 0x42            # a device: hart 0
        je 3f
        cmp edi, 0x41           # another one (left by the firmware): nothing
        jne u_on
        cmp qword ptr [rbx+INUSER], 0   # hart 0: another one has stopped
        jne 3f
        cmp qword ptr [rbx+STOP], 0
        je u_on
3:      movabs rbp, 0x8000000000000007
        jmp u_keep
u_call: mov ebp, 8
        cmp eax, 158
        jne u_keep
        # arch_prctl: only ARCH_SET_FS
        mov rcx, -22
        cmp qword ptr [rsp+48], 0x1002
        jne 1f
        mov rdx, [rsp+40]
        mov rcx, -1
        mov rsi, rdx
        shr rsi, 47
        jnz 1f
        wrfsbase rdx
        xor ecx, ecx
1:      mov [rsp], rcx
u_on:   pop rax
        pop rcx
        pop rdx
        pop rbx
        pop rbp
        pop rsi
        pop rdi
        pop r8
        pop r9
        pop r10
        pop r11
        pop r12
        pop r13
        pop r14
        pop r15
        add rsp, 16
        iretq
u_keep: mov rcx, [rbx+CTX]
        rdfsbase rax
        mov [rcx+4*8], rax
        mov rax, [rsp]
        mov [rcx+17*8], rax
        mov rax, [rsp+8]
        mov [rcx+28*8], rax
        mov rax, [rsp+16]
        mov [rcx+12*8], rax
        mov rax, [rsp+24]
        mov [rcx+8*8], rax
        mov rax, [rsp+32]
        mov [rcx+9*8], rax
        mov rax, [rsp+40]
        mov [rcx+11*8], rax
        mov rax, [rsp+48]
        mov [rcx+10*8], rax
        mov [rcx+14*8], r8
        mov [rcx+15*8], r9
        mov [rcx+13*8], r10
        mov [rcx+29*8], r11
        mov [rcx+18*8], r12
        mov [rcx+19*8], r13
        mov [rcx+20*8], r14
        mov [rcx+21*8], r15
        mov rax, [rsp+152]
        mov [rcx+30*8], rax
        mov rax, [rsp+160]
        mov [rcx+2*8], rax
        mov rdi, [rsp+136]
        mov rax, cr2
        mov [rcx+33*8], rax
        cmp ebp, 3              # int3: at it, not after it
        jne 1f
        dec rdi
1:      cmp ebp, 8
        jne 3f
        # a call: its number as RISC-V has it, clone with its last two arguments the other way round
        sub rdi, 4
        mov rax, [rsp]
        mov qword ptr [rcx+37*8], 1
        mov [rcx+38*8], rdi
        mov [rcx+39*8], rax
        mov rdx, [rsp+48]
        mov [rcx+40*8], rdx
        cmp rax, 56
        jne 2f
        mov [rcx+13*8], r8
        mov [rcx+14*8], r10
2:      mov edx, 9999
        cmp rax, 335
        jae 4f
        lea rdx, calls[rip]
        movzx edx, word ptr [rdx+rax*2]
        test edx, edx
        jnz 4f
        mov edx, 9999
4:      mov [rcx+17*8], rdx
3:      mov [rcx+32*8], rdi
        # floating point
        mov rsi, [rcx+35*8]
        cmp rsi, 512
        jae 5f
        mov rsi, [rcx+35*8]
        and esi, 511
        shl rsi, 10
        lea rax, fpa[rip]
        add rsi, rax
5:
        mov eax, 7
        xor edx, edx
        xsaveopt64 [rsi]
        mov rax, [rbx+NO]
        inc eax
        mov [rsi+1000], rax
        cmp eax, 1
        jne u_other
        # hart 0: back to the kernel, which called hw-user
        lea rax, pml4[rip]
        shl rax, 25
        shr rax, 25
        mov cr3, rax
        mov eax, 0x800000
        wrfsbase rax
u_ret:  mov qword ptr [rbx+INUSER], 0
        mov rax, rbp
        mov rsp, [rbx+KRSP]
        pop r11
        pop rcx
        pop r15
        pop r14
        pop r13
        pop r12
        pop r10
        pop r9
        pop r8
        pop rdi
        pop rsi
        pop rdx
        pop rbp
        pop rbx
        jmp back
u_other:
        mov [rbx+CAUSE], rbp
        mov qword ptr [rbx+STATE], 2
        mfence
        lea rdx, pcs[rip+0x2000]
        cmp qword ptr [rdx+INUSER], 0   # hart 0 runs a program itself
        jne 1f
        cmp qword ptr [rdx+SLEEPS], 0
        je idle
1:      call ipi
# another processor with nothing to do: it looks for a while, then sleeps
idle:   lea rsp, [rbx]
        call now
        lea rcx, [rax+1000]     # 100 us
1:      cmp qword ptr [rbx+STATE], 1
        je 3f
        pause
        call now
        cmp rax, rcx
        jb 1b
2:      cli
        mov qword ptr [rbx+SLEEPS], 1
        mfence
        cmp qword ptr [rbx+STATE], 1
        je 3f
        sti
        hlt
        jmp 2b
3:      cli
        mov qword ptr [rbx+SLEEPS], 0
        mov rcx, [rbx+CTX]
        jmp enter

# This processor (rbx: its number) as this code wants it; keeps rbx, rcx is lost
cpuinit:
        pop r9
        lgdt gdtr[rip]
        mov eax, 0x10
        mov ds, eax
        mov es, eax
        mov ss, eax
        xor eax, eax
        mov fs, eax
        mov gs, eax
        mov r8, rbx
        pcof r8                 # its numbers
        mov [r8+NO], rbx
        lea rcx, [r8+TSS]
        mov [rcx+4], r8
        lea rax, [r8+0x2000]
        mov [rcx+36], rax
        mov word ptr [rcx+102], 104
        lea rdi, gdt[rip+0x28]
        mov eax, ebx
        shl eax, 4
        add rdi, rax
        mov word ptr [rdi], 103
        mov [rdi+2], cx
        shr rcx, 16
        mov [rdi+4], cl
        mov byte ptr [rdi+5], 0x89
        mov byte ptr [rdi+6], 0
        mov [rdi+7], ch
        shr rcx, 16
        mov [rdi+8], ecx
        add eax, 0x28
        ltr ax
        lidt idtr[rip]
        lea rax, pml4[rip+8]
        mov rax, [rax]
        mov [r8-0x2000+8], rax
        lea rax, 1f[rip]
        push 8
        push rax
        retfq
1:      # floating point and AVX, the base of fs from ring 3
        mov rax, cr0
        and eax, ~0x6000000c    # caches on
        or eax, 0x10022
        mov cr0, rax
        mov rax, cr4
        or eax, 0x50600         # OSFXSR, OSXMMEXCPT, FSGSBASE, OSXSAVE
        mov cr4, rax
        xor ecx, ecx
        xgetbv
        mov eax, 7
        xsetbv
        # the kinds of memory by the bits 0x08 and 0x10 of a page (PAT): as they are after a reset, but 0x08 alone is write-combining (far)
        mov ecx, 0x277
        mov eax, 0x00070106
        mov edx, 0x00070406
        wbinvd
        wrmsr
        wbinvd
        mov rax, cr3
        mov cr3, rax
        # syscall
        mov ecx, 0xc0000080
        rdmsr
        or eax, 0x801           # and pages that do not run
        wrmsr
        mov eax, 7              # what is for ring 3 does not run in ring 0, nor is it read or written there (SMEP, SMAP), if there are these
        xor ecx, ecx
        push rbx
        cpuid
        mov ecx, ebx
        pop rbx
        mov rax, cr4
        test ecx, 0x80
        jz 2f
        or eax, 0x100000
2:      test ecx, 0x100000
        jz 2f
        or eax, 0x200000
2:      mov cr4, rax
        mov ecx, 0xc0000081
        xor eax, eax
        mov edx, 0x00100008
        wrmsr
        mov ecx, 0xc0000082
        lea rax, callin[rip]
        mov rdx, rax
        shr rdx, 32
        wrmsr
        mov ecx, 0xc0000102     # the other base of gs
        mov rax, r8
        mov rdx, r8
        shr rdx, 32
        wrmsr
        mov ecx, 0xc0000084
        mov eax, 0x47700
        xor edx, edx
        wrmsr
        # the local APIC (x2APIC), its timer by the counter of the processor (vector 0x40)
        mov ecx, 0x1b
        rdmsr
        or eax, 0x800
        wrmsr
        or eax, 0xc00
        wrmsr
        mov ecx, 0x802
        rdmsr
        mov [r8+APIC], rax
        xor edx, edx
        mov ecx, 0x808
        xor eax, eax
        wrmsr
        mov ecx, 0x80f
        mov eax, 0x1ff
        wrmsr
        mov ecx, 0x832
        mov eax, 0x40040
        wrmsr
        mov ecx, 0x835          # the old interrupts: off
        mov eax, 0x10000
        wrmsr
        mov ecx, 0x836
        wrmsr
        mfence
        mov eax, 1
        mov [r8+HERE], rax
        push r9
        ret

# Start the other processors: they come to low (below 1 MiB) in real mode
others: mov rdi, low[rip]
        test rdi, rdi
        jz 9f
        mov al, 0xff            # the old interrupt controllers: off
        out 0x21, al
        out 0xa1, al
        movabs r11, PHYS
        lea r10, [rdi+r11]
        # their first tables: page 1 the root, page 2 the first GiB at its own address
        lea rsi, tramp[rip]
        mov rdi, r10
        mov ecx, offset o_end
        rep movsb
        mov rax, low[rip]
        mov [r10+o_base], eax
        lea ecx, [rax+o_gdt]
        mov [r10+o_gdtr+2], ecx
        lea ecx, [rax+o_32]
        mov [r10+o_j32], ecx
        lea ecx, [rax+o_64]
        mov [r10+o_j64], ecx
        lea rcx, apstart[rip]
        mov [r10+o_to], rcx
        lea rdi, [r10+0x1000]
        mov ecx, 1024
        push rax
        xor eax, eax
        rep stosq
        pop rax
        lea ecx, [rax+0x2003]
        mov [r10+0x1000], rcx
        mov rcx, pml4[rip+8]
        mov [r10+0x1008], rcx
        mov qword ptr [r10+0x2000], 0x83
        # INIT, then twice the page to start at, to all but this one
        shr eax, 12
        lea r9d, [rax+0xc4600]
        xor edx, edx
        mov ecx, 0x830
        mov eax, 0xc4500
        mfence
        wrmsr
        mov edi, 10000
        call us
        cmp qword ptr npcs[rip], 8      # they are still now (those of a system before this one too): their pages are made empty
        je 2f
        mov rdi, pcsp[rip]
        sub rdi, 0x2000
        mov rcx, npcs[rip]
        shl rcx, 11
        xor eax, eax
        rep stosq
2:      mov r10d, 2
1:      mov ecx, 0x830
        xor edx, edx
        mov eax, r9d
        mfence
        wrmsr
        mov edi, 1000
        call us
        dec r10d
        jnz 1b
        mov edi, 20000
        call us
9:      ret
us:     call now                # wait edi microseconds
        lea rdi, [rdi+rdi*4]
        lea r11, [rax+rdi*2]
1:      pause
        call now
        cmp rax, r11
        jb 1b
        ret
apstart:
        mov eax, 1
        lock xadd ncpu[rip], eax
        cmp eax, npcs[rip]
        jae 2f
        mov ebx, eax
        pcof rax
        mov rsp, rax
        lea rcx, pml4[rip]
        shl rcx, 25
        shr rcx, 25
        mov cr3, rcx
        call cpuinit
        lea rbx, [rsp]
        jmp idle
2:      cli
        hlt
        jmp 2b

        .balign 16
tramp:  .code16
        cli
        xor ax, ax
        mov ax, cs
        mov ds, ax
        lgdt [o_gdtr]
        mov eax, cr0
        or al, 1
        mov cr0, eax
        .byte 0x66, 0xea        # jmp 8:t_32
t_j32:  .long 0
        .word 8
        .code32
t_32:   mov ax, 0x10
        mov ds, ax
        mov ss, ax
        mov eax, cr4
        or eax, 0x20
        mov cr4, eax
        .byte 0xb8              # mov eax, low
t_base: .long 0
        add eax, 0x1000
        mov cr3, eax
        mov ecx, 0xc0000080
        rdmsr
        or eax, 0x900
        wrmsr
        mov eax, cr0
        or eax, 0x80000000
        and eax, 0x9fffffff
        mov cr0, eax
        .byte 0xea              # jmp 0x18:t_64
t_j64:  .long 0
        .word 0x18
        .code64
t_64:   .byte 0x48, 0xb8        # mov rax, apstart
t_to:   .quad 0
        jmp rax
        .balign 8
t_gdt:  .quad 0, 0x00cf9b000000ffff, 0x00cf93000000ffff, 0x00af9b000000ffff
t_gdtr: .word 31
        .long 0
tramp_end:
        .set o_base, t_base - tramp
        .set o_gdt, t_gdt - tramp
        .set o_32, t_32 - tramp
        .set o_j32, t_j32 - tramp
        .set o_64, t_64 - tramp
        .set o_j64, t_j64 - tramp
        .set o_to, t_to - tramp
        .set o_gdtr, t_gdtr - tramp
        .set o_end, tramp_end - tramp

msg_hi:    .asciz "ki: started by UEFI\n"
msg_nomem: .asciz "ki: no memory\n"
msg_map:   .asciz "ki: no map of memory\n"
msg_exit:  .asciz "ki: the firmware does not let go\n"
msg_code:  .asciz "ki: the program ended with "
msg_fault: .asciz "\nki: fault (vector, error, rip, cr2) "
msg_nl:    .asciz "\n"
name:      .asciz "ki"
        .balign 16
gdt:    .quad 0, 0x00af9b000000ffff, 0x00cf93000000ffff, 0x00cff3000000ffff, 0x00affb000000ffff
        .fill 2 * 4093, 8, 0    # the task state of each processor
gdtr:   .word 65527
        .quad 0
idtr:   .word 4095
        .quad 0
        .balign 8
pcsp:   .quad 0                 # see pcof
npcs:   .quad 8
info:   .ascii "kimachin"       # 0
i_rsdp: .quad 0                 # 8: ACPI
i_block: .quad 0                # 16: where the memory of the program (from 0x400000 - 4 MiB) lies
i_map:  .quad 0                 # 24: bytes of the map of memory at INFO + 0x1000
i_dsize: .quad 0                # 32: bytes of one of its descriptors
i_hz:   .quad 0                 # 40: the counter of the processor, a second
i_fb:   .quad 0                 # 48: the screen (0: none), 32 bits a pixel
i_fbw:  .quad 0                 # 56
i_fbh:  .quad 0                 # 64
i_fbl:  .quad 0                 # 72: pixels from a line to the next
i_pack: .quad 0                 # 80: the files put behind the program (pack), and their bytes
i_packn: .quad pack_size        # 88
i_pml4: .quad 0                 # 96: the root of the tables of the kernel
i_timet: .quad 0                # 104: the counter of the processor when it was
i_time: .quad 0, 0              # 112: this time (EFI_TIME: year, month, day, hour, minute, second)
i_img:  .quad 0                 # 128: where this image lies, if a running system started it (the firmware's map does not know), and its bytes
i_imgn: .quad 0                 # 136
# after i_low: where the pages of the processors are (see pcof), and how many processors in the 12 bits below; 0: in the image
i_low:  .quad 0                 # 144: 3 pages below 1 MiB for the start of the other processors
        .quad 0
gopid:  .long 0x9042a9de
        .word 0x23dc, 0x4a38
        .byte 0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a
font:   .include "font.s"
        .balign 16
# the numbers of the calls of Linux on x86-64 as RISC-V has them
calls:  .set i, 0
        .rept 335
        .set n, 0
        .irp p, 0x3f0000, 0x400001, 0x390003, 0x500005, 0xde0009, 0xe2000a, 0xd7000b, 0x86000d, 0xdc0038, 0x5d003c, 0x6200ca, 0x3d00d9, 0x7100e4, 0x5e00e7, 0x380101, 0x230107, 0x116013e, 0x200049, 0x3e0008, 0x2e004d, 0x650023, 0xc60029, 0xcb002a, 0xca002b, 0xc80031, 0xc90032, 0xd00036, 0xf20120
        .if (\p & 0xffff) == i
        .set n, \p >> 16
        .endif
        .endr
        .word n
        .set i, i + 1
        .endr
        .balign 64
fpinit: .fill 1024, 1, 0
# What lock makes read only ends with the tables; the page of base is its first
        .balign 4096
tables:
pdlow:  .fill 16384, 1, 0
pml4:   .fill 4096, 1, 0
pmlt:   .fill 4096, 1, 0
pdpt0:  .fill 4096, 1, 0
pdpt1:  .fill 4096, 1, 0
pd:     .fill 8192, 1, 0
pmlx:   .fill 4096, 1, 0
pdptx:  .fill 4096, 1, 0
pdfar:  .fill 4096, 1, 0        # for far
idt:    .fill 4096, 1, 0
spare:  .fill 16 * 4096, 1, 0   # for lock
spares: .long 0
locked: .long 0
        .balign 4096
lock_end:
pcs:    .fill 8 * 0x4000, 1, 0
fpa:    .fill 512 * 1024, 1, 0
gop:    .quad 0
scr:    .quad 0
scrx:   .long 0
scry:   .long 0
        .balign 8
trap:   .quad 0
tmul:   .quad 0
low:    .quad 0
ncpu:   .long 1, 0
block:  .quad 0
mapsize: .quad 0
mapkey: .quad 0
dsize:  .quad 0
dver:   .quad 0
memmap: .fill 0x8000, 1, 0
        .fill 16384, 1, 0
stk_end:
payload: .incbin "payload"
        .set payload_size, . - payload
        .balign 4096
pack:   .incbin "pack"
        .set pack_size, . - pack
        .balign 4096
image_end:
        .set image_size, image_end - base
