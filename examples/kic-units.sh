#!/bin/sh
# kic-units.sh KIC TARGET STORE OUT: build the program of a store one function at a time. The functions are compiled
# in the order kic gives (each after those it calls); one whose unit is already in STORE/code/TARGET is not compiled
# again. Then kic puts their code together into OUT.
set -e
kic=$1 t=$2 s=$3 o=$4
mkdir -p "$s/code/$t"
"$kic" "$t" "$s" "$o.order" order
while read -r h; do [ -f "$s/code/$t/$h" ] || "$kic" "$t" "$s" "$h" unit; done < "$o.order"
rm -f "$o.order"
"$kic" "$t" "$s" "$o" link
