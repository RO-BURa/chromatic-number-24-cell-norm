#!/usr/bin/env python3
"""Build the certificate for tetra pattern k:  CNF -> DRUP (solver) -> hints (rup2hints) -> structured certificate text.
usage: mkcert.py <k> <outdir> [solver]"""
import sys, os, subprocess, time
from enc2 import *
from pysat.solvers import Solver
def lit_tokens(l,inv_y,inv_t):
    s=1 if l>0 else 0; v=abs(l)
    if v in inv_y: p=inv_y[v]; return [s,0,p[0],p[1],p[2],p[3],0]
    p,i=inv_t[v]; return [s,1,p[0],p[1],p[2],p[3],i]
def desc_tokens(d):
    if d[0]=="unit": return [1]+list(d[1])
    if d[0]=="conf": return [2]+list(d[1])+list(d[2])
    if d[0]=="cover": return [3]+list(d[1])
    if d[0]=="tetimp": return [4]+list(d[1])+[d[2]]+list(d[3])
    if d[0]=="ptimp": return [5]+list(d[1])
def clause_of(tok,P):
    """the clause (list of structured literals) described by an 'orig' step, or None if the description is invalid for P"""
    t=tok[0]
    Y=lambda p,s: (s,0,p[0],p[1],p[2],p[3],0)
    if t==1:
        p=tuple(tok[1:5]); return [Y(p,1)] if p in P else None
    if t==2:
        u=tuple(tok[1:5]); v=tuple(tok[5:9]); w=sub(v,u); return [Y(u,0),Y(v,0)] if (par(w) and N4(w)==4) else None
    if t==3:
        d=tuple(tok[1:5]); ok=any(par(sub(d,p)) and N4(sub(d,p))<=6 for p in P); return [Y(add(d,g),1) for g in G0] if ok else None
    if t==4:
        v=tuple(tok[1:5]); i=tok[5]; p=tuple(tok[6:10]); ok=0<=i<len(T0) and p in T0[i]; return [(0,1,v[0],v[1],v[2],v[3],i),Y(add(v,p),1)] if ok else None
    if t==5:
        v=tuple(tok[1:5]); return [Y(v,0)]+[(1,1,v[0],v[1],v[2],v[3],i) for i in range(len(T0))]
def check_cert(steps,P):
    """reference implementation of the checker that is formalised in Lean"""
    db=[]
    for tok in steps:
        if tok[0]!=6:
            c=clause_of(tok,P)
            if c is None: return False
            db.append(c); continue
        n=tok[1]; lits=[tuple(tok[2+7*j:9+7*j]) for j in range(n)]; m=tok[2+7*n]; hs=tok[3+7*n:3+7*n+m]
        al={}
        for l in lits: al[l[1:]]=1-l[0]
        ok=False
        for h in hs:
            if not (0<=h<len(db)): return False
            rem=[l for l in db[h] if al.get(l[1:])!=1-l[0]]
            if not rem: ok=True; break
            if any(l!=rem[0] for l in rem): return False
            al[rem[0][1:]]=rem[0][0]
        if not ok: return False
        db.append(lits)
    return len(db)>0 and db[-1]==[]
if __name__=="__main__":
    k=int(sys.argv[1]); out=sys.argv[2]; solver=sys.argv[3] if len(sys.argv)>3 else "cadical153"
    t0=time.time(); P=T0[k]; cl,desc,nv,yv,tv,targets=build(P)
    tmp=os.environ.get("TMPDIR","/tmp"); cnf=f"{tmp}/e2_{k}.cnf"; drup=f"{tmp}/e2_{k}.drup"; hin=f"{tmp}/e2_{k}.hints"
    with open(cnf,"w") as f:
        f.write("p cnf %d %d\n"%(nv,len(cl)))
        for c in cl: f.write(" ".join(map(str,c))+" 0\n")
    with Solver(name=solver,bootstrap_with=cl,with_proof=True) as S:
        assert not S.solve(); pr=S.get_proof()
    open(drup,"w").write("\n".join(pr)+"\n")
    r=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),"rup2hints"),cnf,drup,hin],capture_output=True,text=True)
    assert r.returncode==0,(r.stdout,r.stderr)
    inv_y={v:p for p,v in yv.items()}; inv_t={v:pi for pi,v in tv.items()}
    steps=[]
    for line in open(hin):
        w=line.split()
        if w[0]=="o": steps.append(desc_tokens(desc[int(w[1])-1]))
        else:
            n=int(w[1]); ls=[int(x) for x in w[2:2+n]]; m=int(w[2+n]); hs=[int(x) for x in w[3+n:3+n+m]]
            tok=[6,n]
            for l in ls: tok+=lit_tokens(l,inv_y,inv_t)
            tok+=[m]+hs; steps.append(tok)
    ok=check_cert(steps,set(P)) if False else check_cert(steps,P)
    with open(os.path.join(out,"c%02d.txt"%k),"w") as f:
        for tok in steps: f.write(" ".join(map(str,tok))+"\n")
    for fn in (cnf,drup,hin): os.remove(fn)
    no=sum(1 for t in steps if t[0]!=6); nl=len(steps)-no; nh=sum(t[2+7*t[1]] for t in steps if t[0]==6)
    kinds=[sum(1 for t in steps if t[0]==j) for j in range(1,6)]
    print("k",k,r.stdout.strip().split(";")[-1],"| orig by kind (unit,conf,cover,tetimp,ptimp)",kinds,"| reference check:",ok,"| bytes",os.path.getsize(os.path.join(out,"c%02d.txt"%k)),"| %.0fs"%(time.time()-t0),flush=True)
