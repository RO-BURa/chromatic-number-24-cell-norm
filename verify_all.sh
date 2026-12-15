#!/bin/sh
# (L3): for each of the 96 tetrahedra C0 through 0, write the CNF of Q(C0,3), obtain a DRUP proof of unsatisfiability
# from one solver (glucose4), and check that proof with rupcheck (independent code).  A second solver (cadical153) is run as well.
set -e
gcc -O2 -o rupcheck rupcheck.c
T=${TMPDIR:-/tmp}
for k in $(seq 0 95); do
  a=$(python3 qsat.py $k 3 cadical153 $T/q_$k.cnf | grep -o "solver.*" | tr '\n' ' ')
  b=$(python3 mkproof.py $T/q_$k.cnf glucose4 $T/q_$k.drup | tr '\n' ' ')
  c=$(./rupcheck $T/q_$k.cnf $T/q_$k.drup | tail -1)
  echo "k=$k  $a| $b| cnf sha256 $(sha256sum $T/q_$k.cnf | cut -c1-16) | rupcheck: $c"
  rm -f $T/q_$k.cnf $T/q_$k.drup
done
