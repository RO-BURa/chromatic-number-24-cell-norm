#!/usr/bin/env python3
"""Point-based SAT formulation, written from the definitions in model.py.
Question Q(C0,R): is there a set Y of points of V', all at graph distance >= 3 from the tetrahedron C0, such that
  (i)  no two points of Y are at P-distance 1 (difference = one of the 144 unit vectors),
  (ii) every point of Y lies in a 4-clique (tetrahedron) of the generator graph contained in Y,
  (iii) every point at graph distance 2..R from C0 is equal or adjacent to a point of Y ?
If Q(C0,R) has no solution, then no family of tetrahedral cliques with pairwise disjoint closed neighbourhoods and containing C0
covers the ball of radius R around C0.
usage: qsat.py <index of C0 among the 96 tetrahedra through 0> <R> <solver> [cnf-out]"""
import sys, time
from collections import deque
from model import gens, unit, add, sub, T0

from pysat.solvers import Solver
k=int(sys.argv[1]); R=int(sys.argv[2]); C0=T0[k]
d={c:0 for c in C0}; q=deque(C0)
while q:
    u=q.popleft()
    if d[u]==R+2: continue
    for g in gens:
        v=add(u,g)
        if v not in d: d[v]=d[u]+1; q.append(v)
P=sorted(v for v in d if d[v]>=3); yv={p:i+1 for i,p in enumerate(P)}; nv=len(P)
cl=[]
for p in P:                                   # (i)
    for u in unit:
        q_=add(p,u)
        if q_ in yv and yv[q_]>yv[p]: cl.append([-yv[p],-yv[q_]])
tets={}
for p in P:                                   # all tetrahedra inside P
    for T in T0:
        Tp=tuple(sorted(add(p,t) for t in T))
        if Tp not in tets and all(v in yv for v in Tp): nv+=1; tets[Tp]=nv
byp={}
for Tp,tv in tets.items():
    for v in Tp: cl.append([-tv,yv[v]]); byp.setdefault(v,[]).append(tv)
for p in P: cl.append([-yv[p]]+byp.get(p,[]))  # (ii)
targets=[z for z in d if 2<=d[z]<=R]
for z in targets:                              # (iii)
    cl.append([yv[v] for v in [z]+[add(z,g) for g in gens] if v in yv])
print("C0 index",k,"R",R,": points",len(P),"tetrahedra",len(tets),"targets",len(targets),"variables",nv,"clauses",len(cl),flush=True)
if len(sys.argv)>4:
    with open(sys.argv[4],"w") as f:
        f.write("p cnf %d %d\n"%(nv,len(cl)))
        for c in cl: f.write(" ".join(map(str,c))+" 0\n")
t0=time.time()
with Solver(name=sys.argv[3],bootstrap_with=cl) as S:
    r=S.solve()
    print("   solver",sys.argv[3],"->","SAT" if r else "UNSAT","%.1fs"%(time.time()-t0),flush=True)
    if r:
        m=set(x for x in S.get_model() if x>0); Y=[p for p in P if yv[p] in m]; Ys=set(Y); U=set(unit)
        bad=sum(1 for a in Y for u in unit if add(a,u) in Ys)
        unc=sum(1 for z in targets if not any(v in Ys for v in [z]+[add(z,g) for g in gens]))
        print("   |Y| =",len(Y)," unit pairs inside Y:",bad//2," uncovered targets:",unc)
