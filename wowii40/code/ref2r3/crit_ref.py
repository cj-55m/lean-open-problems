#!/usr/bin/env python3
"""R3 referee 2: p1_full (criticality) checks on ALL families (multisets of subsets) with given (|T|,|B|):
 (1) tight witness exists <=> deleting incidence (t,b) destroys HP;  (2) critical HP families have 2 <= |A_t| <= |T|+1;
 (3) P1 (deg v <= 1 linear forest, distinct edges) holds on every HP family and every v;  (4) p1_linear_forest_cover sanity."""
import itertools, sys
pc=lambda x: bin(x).count('1')
def c(A,S): return sum(1 for a in A if pc(a&~S)<=1)
def HP(A,m): return all(c(A,S)<=pc(S) for S in range(1<<m))
def wit(A,m,t,b):
    return any(not(S>>b&1) and pc(A[t]&~S)==2 and pc(S)<=c(A,S) for S in range(1<<m))
def P1(A,m,v):
    k=len(A); deg=[0]*m; par=list(range(m)); used=set()
    def f(z):
        while par[z]!=z: z=par[z]
        return z
    def rec(t):
        if t==k: return True
        for x in range(m):
            if not A[t]>>x&1: continue
            for y in range(x+1,m):
                if not A[t]>>y&1 or (x,y) in used: continue
                if deg[x]>=(1 if x==v else 2) or deg[y]>=(1 if y==v else 2): continue
                rx,ry=f(x),f(y)
                if rx==ry: continue
                par[rx]=ry; deg[x]+=1; deg[y]+=1; used.add((x,y))
                ok=rec(t+1)
                par[rx]=rx; deg[x]-=1; deg[y]-=1; used.discard((x,y))
                if ok: return True
        return False
    return rec(0)
def run(k,m):
    fams=0; hp=0; crit=0; mis=0; bnd=0; p1f=0
    for A in itertools.combinations_with_replacement(range(1<<m),k):
        fams+=1
        if not HP(A,m): continue
        hp+=1
        iscrit=True
        for t in range(k):
            for b in range(m):
                if A[t]>>b&1:
                    A2=list(A); A2[t]&=~(1<<b)
                    d=not HP(A2,m); w=wit(A,m,t,b)
                    if d!=w: mis+=1
                    if not w: iscrit=False
        if iscrit:
            crit+=1
            if any(not(2<=pc(a)<=k+1) for a in A): bnd+=1
        for v in range(m):
            if not P1(A,m,v): p1f+=1
    print(f"(|T|,|B|)=({k},{m}) multiset families={fams} HP={hp} critical={crit} witness<=>destroys mismatches={mis} size-bound violations={bnd} P1 failures={p1f}",flush=True)
for k,m in [(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(4,5)]:
    run(k,m)
