#!/usr/bin/env python3
"""Discrete model for the 24-cell norm, built directly from the definitions.

V' = {x in Z^4 : all four coordinates have the same parity}
N(x) = (sum of the two largest |x_i|) / 4 .   Its unit ball B = {x : |x_i|+|x_j| <= 4 for i<j} is the 24-cell with vertices
(+-4,0,0,0) and (+-2,+-2,+-2,+-2), i.e. the Voronoi cell of the lattice 4*D4.

Running this file checks the finite facts (L1), (L2) used in the proof."""
import itertools
def inV(x): return len({c%2 for c in x})==1
def N4(x):                                  # 4*N(x), an integer
    a=sorted((abs(c) for c in x),reverse=True); return a[0]+a[1]
def add(a,b): return tuple(p+q for p,q in zip(a,b))
def sub(a,b): return tuple(p-q for p,q in zip(a,b))
ZERO=(0,0,0,0)
_pts=[x for x in itertools.product(range(-4,5),repeat=4) if inV(x)]
gens=[x for x in _pts if N4(x)==2]          # the 24 vectors of norm 1/2
unit=[x for x in _pts if N4(x)==4]          # the 144 vectors of V' of norm 1
_G=set(gens)
def cliques_through_zero(k):
    """all k-cliques of the generator graph (x ~ y iff x-y in gens) that contain 0, as sorted tuples"""
    cl={(ZERO,)}
    for _ in range(k-1):
        new=set()
        for C in cl:
            for g in gens:
                if g not in C and all(sub(g,c) in _G for c in C): new.add(tuple(sorted(C+(g,))))
        cl=new
    return sorted(cl)
T0=cliques_through_zero(4)                  # the 96 tetrahedra through 0; every tetrahedron is a translate of one of them
def closed_nbhd(C):
    nb=set(C)
    for c in C:
        for g in gens: nb.add(add(c,g))
    return nb
if __name__=="__main__":
    U=set(unit); sums={add(g,h) for g in gens for h in gens}
    print("vectors of norm 1/2:",len(gens),"  vectors of norm 1:",len(unit))
    small=[x for x in _pts if x!=ZERO and N4(x)<4]
    print("nonzero vectors of V' of norm < 1 are exactly the generators:",set(small)==_G)
    print("(L1) g+h is 0, a generator or a unit vector for all generators g,h:",all(s==ZERO or s in _G or s in U for s in sums))
    print("     every unit vector is a sum of two generators:",U<=sums)
    for k in (1,2,3,4,5):
        cl=cliques_through_zero(k)
        print("(L2) cliques through 0 of size",k,":",len(cl)," closed-neighbourhood sizes:",sorted({len(closed_nbhd(C)) for C in cl}))
    from collections import deque
    d={ZERO:0}; q=deque([ZERO])
    while q:
        u=q.popleft()
        if d[u]==7: continue
        for g in gens:
            v=add(u,g)
            if v not in d: d[v]=d[u]+1; q.append(v)
    print("ball sizes |B(0,r)|, r=0..7:",[sum(1 for v in d if d[v]<=r) for r in range(8)])
