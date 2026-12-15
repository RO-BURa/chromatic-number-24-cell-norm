#!/usr/bin/env python3
"""Solve a DIMACS file with a proof-producing solver and write the DRUP proof.  usage: mkproof.py in.cnf solver out.drup"""
import sys, time
from pysat.formula import CNF
from pysat.solvers import Solver
cnf=CNF(from_file=sys.argv[1]); t0=time.time()
with Solver(name=sys.argv[2],bootstrap_with=cnf.clauses,with_proof=True) as S:
    r=S.solve(); print(sys.argv[2],"SAT" if r else "UNSAT","%.1fs"%(time.time()-t0))
    if not r:
        pr=S.get_proof(); open(sys.argv[3],"w").write("\n".join(pr)+"\n"); print("proof lines:",len(pr))
