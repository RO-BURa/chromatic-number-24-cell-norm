#!/usr/bin/env python3
"""Which target points are really needed?  Deletion-based minimisation over the 'cover this point' clauses of Q(C0,3)
(all other clauses stay).  Prints a minimal set of points (by graph distance from C0) that cannot all be covered."""
import sys, time
from collections import deque
from model import gens, unit, add, T0

from pysat.solvers import Solver
k=int(sys.argv[1]); R=3; C0=T0[k]
d={c:0 for c in C0}; q=deque(C0)
while q:
    u=q.popleft()
    if d[u]==R+2: continue
    for g in gens:
        v=add(u,g)
        if v not in d: d[v]=d[u]+1; q.append(v)
P=sorted(v for v in d if d[v]>=3); yv={p:i+1 for i,p in enumerate(P)}; nv=len(P); hard=[]
for p in P:
    for u in unit:
        q_=add(p,u)
        if q_ in yv and yv[q_]>yv[p]: hard.append([-yv[p],-yv[q_]])
tets={}
for p in P:
    for T in T0:
        Tp=tuple(sorted(add(p,t) for t in T))
        if Tp not in tets and all(v in yv for v in Tp): nv+=1; tets[Tp]=nv
byp={}
for Tp,tv in tets.items():
    for v in Tp: hard.append([-tv,yv[v]]); byp.setdefault(v,[]).append(tv)
for p in P: hard.append([-yv[p]]+byp.get(p,[]))
targets=sorted((z for z in d if 2<=d[z]<=R),key=lambda z:(-d[z],z))      # try to delete far points first
sel={}
S=Solver(name='cadical153',bootstrap_with=hard)
for z in targets:
    nv+=1; sel[z]=nv
    S.add_clause([-nv]+[yv[v] for v in [z]+[add(z,g) for g in gens] if v in yv])
keep=list(targets); t0=time.time()
assert not S.solve(assumptions=[sel[z] for z in keep])
core=S.get_core(); keep=[z for z in keep if sel[z] in set(core)]
print("first core:",len(keep),flush=True)
i=0
while i<len(keep):
    trial=keep[:i]+keep[i+1:]
    if S.solve(assumptions=[sel[z] for z in trial]): i+=1
    else:
        core=set(S.get_core()); keep=[z for z in trial if sel[z] in core]; i=0 if False else min(i,len(keep))
print("minimal uncoverable set: %d points (distance 2: %d, distance 3: %d)  %.0fs"%(len(keep),sum(1 for z in keep if d[z]==2),sum(1 for z in keep if d[z]==3),time.time()-t0))
print("C0 =",C0); print("points:",keep)
