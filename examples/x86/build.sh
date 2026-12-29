#!/bin/sh
# A program of Ki as a UEFI application for a machine x86-64 with no operating system (boot.s):
#   sh examples/x86/build.sh PROGRAM.ki OUT.efi     (KIC: the compiler, target/build/kic by default; PACK: a file put
#   behind the program; KERNEL: the program compiled already)
# It starts from a disk or a stick as EFI/BOOT/BOOTX64.EFI, or over the network (PXE). Needs clang and objcopy.
set -e
kic=${KIC:-$(dirname "$0")/../../target/build/kic}
d=$(mktemp -d); trap 'rm -r "$d"' EXIT
if [ -n "$KERNEL" ]; then cp "$KERNEL" "$d/payload"; else "$kic" x86_64-efi "$1" "$d/payload"; fi
if [ -n "$PACK" ]; then cp "$PACK" "$d/pack"; else : > "$d/pack"; fi
clang -c -target x86_64-linux-gnu -Wa,-I,"$d" -Wa,-I,"$(dirname "$0")" "$(dirname "$0")/boot.s" -o "$d/boot.o"
objcopy -O binary -j .text "$d/boot.o" "$2"
