#!/usr/bin/env python3
"""Encoding used for the Lean formalisation (everything defined by the norm N4, no graph distances).
Pattern P = a tetrahedron through 0 (list of 4 offsets, 0 among them).
Variables:  Y(v) for points v ;  t(v,i) for v and tetra pattern index i (T0[i] is a 4-clique pattern containing 0).
Clauses:
  unit  p        : Y(p)                                   p in P
  conf  u v      : -Y(u) -Y(v)                            Par(v-u), N4(v-u)=4
  cover d        : OR_{g in G0} Y(d+g)                     d a target: Par(d-p), N4(d-p)<=6 for some p in P
  tetimp v i p   : -t(v,i) Y(v+p)                          p in T0[i]
  ptimp v        : -Y(v) OR_i t(v,i)
"""
import sys, itertools, time
def N4(x):
    a=sorted((abs(c) for c in x),reverse=True); return a[0]+a[1]
def par(x): return len({c%2 for c in x})==1
def add(a,b): return tuple(p+q for p,q in zip(a,b))
def sub(a,b): return tuple(p-q for p,q in zip(a,b))
Z=(0,0,0,0)
box=lambda r: itertools.product(range(-r,r+1),repeat=4)
G0=[x for x in box(2) if par(x) and N4(x)<=2]            # 25, in lexicographic (box) order
UN=[x for x in box(4) if par(x) and N4(x)==4]            # 144
G0s=set(G0)
def compat(g,h): return sub(g,h) in G0s
def pw_sublists(l):
    if not l: return [[]]
    a=l[0]; r=pw_sublists(l[1:])
    return r+[[a]+s for s in r if all(compat(a,x) for x in s)]
CL=pw_sublists(G0)
T0=[P for P in CL if Z in P and len(P)==4]
def build(P):
    """returns (clauses, descriptions, nvars, var maps)"""
    Pset=set(P)
    targets=sorted({add(p,e) for p in P for e in box(6) if par(e) and N4(e)<=6})
    # region for Y variables: targets + G0 (cover literals) + tetra mates (G0 again)
    R1=sorted({add(d,g) for d in targets for g in G0})
    R2=sorted({add(v,g) for v in R1 for g in G0})
    yv={v:i+1 for i,v in enumerate(R2)}; nv=len(R2)
    tv={}
    cl=[]; desc=[]
    for p in P: cl.append([yv[p]]); desc.append(("unit",p))
    for u in R2:
        for w in UN:
            v=add(u,w)
            if v in yv and yv[v]>yv[u]: cl.append([-yv[u],-yv[v]]); desc.append(("conf",u,v))
    for d in targets:
        cl.append([yv[add(d,g)] for g in G0]); desc.append(("cover",d))
    R1s=set(R1)
    for v in R1:
        lits=[]
        for i,T in enumerate(T0):
            nv+=1; tv[(v,i)]=nv; lits.append(nv)
            for p in T:
                cl.append([-nv,yv[add(v,p)]]); desc.append(("tetimp",v,i,p))
        cl.append([-yv[v]]+lits); desc.append(("ptimp",v))
    return cl,desc,nv,yv,tv,targets
if __name__=="__main__":
    from pysat.solvers import Solver
    print("G0",len(G0),"units",len(UN),"cliques",len(CL),"tetra patterns",len(T0))
    ks=range(len(T0)) if len(sys.argv)<2 else [int(a) for a in sys.argv[1:]]
    for k in ks:
        t0=time.time(); cl,desc,nv,yv,tv,targets=build(T0[k])
        with Solver(name='cadical153',bootstrap_with=cl) as S: r=S.solve()
        print("k",k,"P",T0[k],"targets",len(targets),"vars",nv,"clauses",len(cl),"->","SAT" if r else "UNSAT","%.1fs"%(time.time()-t0),flush=True)
