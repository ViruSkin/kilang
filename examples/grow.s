# The x86-64 code of grow! (emit-grow in kic.ki) and of map-file (map-file-x86), laid into kic.ki as words. Assembled with GNU as.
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
    lea rsi, [r12+rdx]        # mmap(page, n + d, READ | WRITE, PRIVATE | FIXED, fd, off - d)
    sub r9, rdx
    mov edx, 3
    mov r10d, 18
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
