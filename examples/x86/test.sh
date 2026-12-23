#!/bin/sh
# hello.ki in qemu (KVM, OVMF), started over the network: no disk at all
cd "$(dirname "$0")" && mkdir -p ../../target/x86/net && KIC=${KIC:-../../target/kic/kic1} sh build.sh hello.ki ../../target/x86/net/ki.efi || exit 1
cd ../../target/x86
timeout 60 qemu-system-x86_64 -M q35 -enable-kvm -cpu host -m 4G -smp 4 -bios /usr/share/edk2/x64/OVMF.4m.fd \
  -netdev user,id=n0,tftp=net,bootfile=ki.efi -device virtio-net-pci,netdev=n0,bootindex=0 -display none -serial stdio -no-reboot > net.log 2>&1
tr -d '\033\r' < net.log | grep -a 'NBP\|^ki:\|^Ki\|PXE' 
grep -aq 'sum of 1000000 squares is 333332833333500000' net.log && echo "ok   x86-64 with no operating system, started over the network" || { echo "FAIL x86-64 over the network"; exit 1; }
# user.ki: user mode, the timer and 1, 4 processors: the exit code is how many there are
KIC=${KIC:-../kic/kic1} sh ../../examples/x86/build.sh ../../examples/x86/user.ki net/ki.efi || exit 1
for n in 1 4; do
  timeout 60 qemu-system-x86_64 -M q35 -enable-kvm -cpu host -m 4G -smp $n -bios /usr/share/edk2/x64/OVMF.4m.fd \
    -netdev user,id=n0,tftp=net,bootfile=ki.efi -device virtio-net-pci,netdev=n0,bootindex=0 -display none -serial stdio -no-reboot > net.log 2>&1
  grep -aq "ended with 000000000000000$n" net.log && echo "ok   x86-64 user mode, $n processors" || { echo "FAIL x86-64 user mode, $n processors"; exit 1; }
done
