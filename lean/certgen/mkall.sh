#!/bin/sh
# certificates for all 96 tetrahedron patterns (about 10 minutes)
gcc -O2 -o rup2hints rup2hints.c
mkdir -p out
for k in $(seq 0 95); do python3 mkcert.py $k out glucose4; done
