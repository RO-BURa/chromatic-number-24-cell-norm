#!/usr/bin/env python3
"""The 16-colouring restricted to V' is proper (finite check).
Colour of x = the point mu of 2*D4 whose half-open half-cell mu + (1/2)B' contains x, taken modulo 4*D4.
Half-open cell: x belongs to mu + (1/2)B' iff x + eps*u lies in the interior of mu + (1/2)B for small eps>0 (u generic)."""
import itertools
from fractions import Fraction as Fr
from model import inV, N4, add, sub, unit, gens
u=(Fr(1),Fr(1,7),Fr(1,61),Fr(1,523))                      # generic direction
normals=[n for n in itertools.product((-1,0,1),repeat=4) if sum(abs(c) for c in n)==2]   # 24 facet normals (+-1,+-1,0,0)
def in2D4(x): return all(c%2==0 for c in x) and (sum(x)//2)%2==0
def cell(x):
    """the unique mu in 2*D4 with x in mu + half-open half-cell"""
    if in2D4(x): return x
    cand=[]
    for g in gens:
        mu=sub(x,g)
        if not in2D4(mu): continue
        act=[n for n in normals if sum(a*b for a,b in zip(n,g))==2]      # facets of (1/2)B through g   (4*N(g)=2)
        if all(sum(a*b for a,b in zip(n,u))<0 for n in act): cand.append(mu)
    assert len(cand)==1,(x,cand); return cand[0]
def cls(mu):                                              # class of mu in 2*D4 / 4*D4 : canonical representative
    h=tuple(c//2 for c in mu)                             # h in D4 ; reduce modulo 2*D4
    best=None
    for d in itertools.product((-4,-2,0,2,4),repeat=4):
        pass
    # 2*D4 contains 2*(e_i +- e_j): reduce h mod 2 coordinatewise, then fix the parity of sum/2 ambiguity
    r=tuple(c%2 for c in h); k=(sum(h)-sum(r))//2 % 2      # h = r + 2m, m in Z^4 ; class also depends on sum(m) mod 2
    return (r,k)
reps=[x for x in itertools.product(range(0,8),repeat=4) if inV(x)]
cols={cls(cell(x)) for x in reps}
bad=0
for x in reps:
    cx=cls(cell(x))
    for w in unit:
        if cls(cell(add(x,w)))==cx: bad+=1
print("points checked:",len(reps),"(covers all classes of V' modulo 4*D4), colours used:",len(cols),", monochromatic unit pairs:",bad)
