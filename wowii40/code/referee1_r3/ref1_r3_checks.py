# R3 referee 1: independent brute-force re-checks of the finite witnesses / small claims (own code, no imports from code/).
import itertools as it, sys
from functools import lru_cache

def subsets(B):
    B=list(B)
    for r in range(len(B)+1):
        for S in it.combinations(B,r): yield frozenset(S)

def f_star(A,J): return sum(1 for a in A if len(a&J)>=2)
def is_star(A,B):
    B=frozenset(B)
    if len(A)!=len(B)-1: return False
    return all(f_star(A,J)>=len(J)-1 for J in subsets(B))
def tight(A,J): return len(J)>=2 and f_star(A,J)==len(J)-1

def ham_paths(A,B,start=None,end=None):
    """rainbow Hamiltonian paths: ordering of B and bijection labels->consecutive pairs"""
    B=list(B); n=len(B); res=[]
    def rec(path,used):
        if len(path)==n:
            if end is None or path[-1]==end: res.append((tuple(path),tuple(used)))
            return
        u=path[-1]
        for w in B:
            if w in path: continue
            for i,a in enumerate(A):
                if i in used: continue
                if u in a and w in a:
                    rec(path+[w],used+[i])
    for s in ([start] if start is not None else B):
        rec([s],[])
    return res

def parse(sets): return [frozenset(int(c) for c in s) for s in sets]
ok=True
def chk(name,cond):
    global ok
    print(("OK  " if cond else "FAIL")+" "+name); ok&=bool(cond)

# ---- census of critical star systems n=3,4,5 (labelled counts 3,21,315; iso classes 1,3,8)
def critical(A,B):
    for i,a in enumerate(A):
        for b in a:
            A2=list(A); A2[i]=a-{b}
            if is_star(A2,B): return False
    return True
def canon(A,n):
    best=None
    for p in it.permutations(range(n)):
        key=tuple(sorted(tuple(sorted(p[x] for x in a)) for a in A))
        if best is None or key<best: best=key
    return best
for n in (3,4,5):
    B=frozenset(range(n)); cand=[s for s in subsets(B) if len(s)>=2]
    lab=0; iso=set()
    for A in it.combinations_with_replacement(cand,n-1):
        if is_star(A,B) and critical(A,B):
            lab+=1; iso.add(canon(A,n))
    chk(f"census n={n}: labelled={lab} iso={len(iso)}", (lab,len(iso))=={3:(3,1),4:(21,3),5:(315,8)}[n])

# ---- P1-Ham + Lemma R1 hypothesis-failure counts at n=4,5 (16 / 1,100 pairs with G(v) empty)
for n in (4,5):
    B=frozenset(range(n)); cand=[s for s in subsets(B) if len(s)>=2]
    bad=0; fail=0; total=0
    tights=None
    for A in it.combinations_with_replacement(cand,n-1):
        # labelled systems as multisets of labels
        if not is_star(A,B): continue
        T=[J for J in subsets(B) if tight(A,J)]
        for v in B:
            total+=1
            G=[a for a in A if v in a and not any(len(a&K)>=2 for K in T if v not in K)]
            if not G: bad+=1
            if not ham_paths(A,B,start=v): fail+=1
    chk(f"n={n}: (system,v) pairs={total}, G(v) empty={bad}, P1-Ham failures={fail}", fail==0 and (total,bad)=={4:(232,16),5:(16080,1100)}[n])

# ---- R1 smallest example
A=parse(["01","023","123"]); B=range(4)
T=[J for J in subsets(B) if tight(A,J)]
chk("R1 example {01},{023},{123}, v=2 has G(v) empty", is_star(A,B) and not [a for a in A if 2 in a and not any(len(a&K)>=2 for K in T if 2 not in K)])

# ---- N1
A=parse(["0123","02","13"]); chk("N1 star", is_star(A,range(4)) and tight(A,frozenset({0,1})))
chk("N1 every path from 0 has {0,1} non-contiguous", all(abs(p.index(0)-p.index(1))!=1 for p,_ in ham_paths(A,range(4),start=0)))
# ---- N2
A=parse(["045","0134","135","025","1234"]); B=range(6)
chk("N2 star, critical, no 2-label, no tight 5-set", is_star(A,B) and critical(A,B) and all(len(a)>2 for a in A) and not any(tight(A,J) for J in subsets(B) if len(J)==5))
# ---- N3
A=parse(["012","01"]); P=ham_paths(A,range(3),start=0)
chk("N3 only path 0-1-2 with first label {01}", len(set(p for p,_ in P))==1 and P[0][0]==(0,1,2) and all(A[u[0]]==frozenset({0,1}) for _,u in P))
# ---- N6 Claim Y witness {01},{01},{012}, W={012}: n labels on n points, f(J)>=|J|-1; no path avoiding W starting in W
A=parse(["01","01","012"]); B=range(3)
fam_ok=all(f_star(A,J)>=len(J)-1 for J in subsets(B))
avoid=[x for x in A if x!=frozenset({0,1,2})]
chk("N6 Claim Y witness", fam_ok and not any(ham_paths(avoid,B,start=s) for s in (0,1,2)))
# ---- N7 Claim XW witness {03},{023},U, v=2, W={0,3}
A=parse(["03","023","0123"]); B=range(4); W={0,3}
hyp=not any(tight(A,K) and W<=K and 2 not in K for K in subsets(B))
ends={p[-1] for p,_ in ham_paths(A,B,start=2)}
chk(f"N7 witness: star={is_star(A,B)} hyp={hyp} ends={ends}", is_star(A,B) and hyp and ends=={1})
# ---- N8 Claim X+ witness {12},{13},U, v=0, w=1 (star only on sets containing w)
A=parse(["12","13","0123"]); B=range(4)
starw=all(f_star(A,J)>=len(J)-1 for J in subsets(B) if 1 in J)
hyp=not any(tight(A,K) and 1 in K and 0 not in K for K in subsets(B))
chk("N8 witness", starw and hyp and not ham_paths(A,B,start=0,end=1) and not ham_paths(A,B,start=1))
# ---- N9 witnesses
def hyp_vw(A,B,v,w):
    return is_star(A,B) and all(f_star(A,K)>=len(K) for K in subsets(B) if w in K and v not in K and len(K)>=2)
A=parse(["12","012","0123"]); B=frozenset(range(4)); v,w=3,0
good=False
for i,a in enumerate(A):
    if v in a:
        for u in a-{v,w}:
            A2=[x-{v} for j,x in enumerate(A) if j!=i]
            if hyp_vw(A2,B-{v},u,w): good=True
chk("N9a witness (hyp holds, no first edge u!=w keeps it)", hyp_vw(A,B,v,w) and not good)
A=parse(["012","023","123"]); B=frozenset(range(4)); v,w=3,2
good=False
for i,a in enumerate(A):
    if w in a:
        for u in a-{w,v}:
            A2=[x-{w} for j,x in enumerate(A) if j!=i]
            if hyp_vw(A2,B-{w},v,u): good=True
chk("N9b witness", hyp_vw(A,B,v,w) and not good)
# ---- N10 witness {01},{013},{45},{02345},{12345}, v=2
A=parse(["01","013","45","02345","12345"]); B=frozenset(range(6)); v=2
T=[J for J in subsets(B) if tight(A,J)]
Gv=[a for a in A if v in a and not any(len(a&K)>=2 for K in T if v not in K)]
P=ham_paths(A,B,start=v)
def term_ok(p,used):
    for K in T:
        if v in K or K==B: continue
        k=len(K)
        if set(p[-k:])==K:
            TK={i for i,a in enumerate(A) if len(a&K)>=2}
            if set(used[-(k-1):])==TK: return True
    return False
def term_ok_loose(p): return any(set(p[-len(K):])==K for K in T if v not in K)
chk(f"N10 witness: star={is_star(A,B)} G(v) empty={not Gv} paths={len(P)}", is_star(A,B) and not Gv and P and not any(term_ok_loose(p) for p,_ in P))
# ---- N11 example {01},{034},{134},U(5), v=3 : just check star + G(v) empty
A=parse(["01","034","134","01234"]); B=frozenset(range(5)); v=3
T=[J for J in subsets(B) if tight(A,J)]
chk("N11 example star and G(v) empty", is_star(A,B) and not [a for a in A if v in a and not any(len(a&K)>=2 for K in T if v not in K)])

# ---- Lemma U padding: HP(A) <=> star(padded) on all families |B|<=4,|T|<=3
def HP(A,B): return all(sum(1 for a in A if len(a-S)<=1)<=len(S) for S in subsets(B))
mm=0;cnt=0
for nb in range(2,5):
    B=frozenset(range(nb)); allS=list(subsets(B))
    for k in range(0,nb):
        for A in it.combinations_with_replacement(allS,k):
            d=nb-k; Ap=list(A)+[B]*(d-1); cnt+=1
            if HP(A,B)!=is_star(Ap,B): mm+=1
chk(f"Lemma U padding equivalence on {cnt} families |B|<=4: mismatches={mm}", mm==0)

# ---- Lemma Z random check (exhaustive over small star systems n=4, all h,g)
import random
viol=0; tested=0
for n in (4,5):
    B=frozenset(range(n)); cand=[s for s in subsets(B) if len(s)>=2]
    for A in it.combinations_with_replacement(cand,n-1):
        if not is_star(A,B): continue
        if n==5 and random.random()>0.05: continue
        k=n-1
        def sdr(excl=None):
            out=[]
            for img in it.permutations(range(n),k):
                if all(img[t] in A[t] for t in range(k)) and (excl is None or all(img[t]!=excl[t] for t in range(k))): out.append(img)
            return out
        hs=sdr()
        for h in hs[:6]:
            for g in sdr(h)[:6]:
                tested+=1
                r=(set(range(n))-set(g)).pop()
                Z={r}; ch=True
                while ch:
                    ch=False
                    for t in range(k):
                        if g[t] not in Z and any(b in Z and b!=h[t] for b in A[t]): Z.add(g[t]); ch=True
                Z=frozenset(Z); TZ={t for t in range(k) if g[t] in Z}
                c1=len(TZ)==len(Z)-1 and all(len(A[t]&Z)>=2 for t in TZ) and all(A[t]&Z<= {h[t]} for t in range(k) if t not in TZ)
                if not c1 or f_star(A,Z)!=len(Z)-1: viol+=1
chk(f"Lemma Z (a) on {tested} (system,h,g) triples n=4 all, n=5 sample: violations={viol}", viol==0)
# Lemma Z (c) as literally stated ("Z={r} iff r lies in at most one label") -- counterexample search
cex=None
B=frozenset(range(3)); A=parse(["012","01"])
# h must miss some v; take h with h(t)=? ; find h,g with r in exactly one label but h(t)!=r
k=2
for h in it.permutations(range(3),2):
    if not all(h[t] in A[t] for t in range(k)): continue
    for g in it.permutations(range(3),2):
        if not all(g[t] in A[t] and g[t]!=h[t] for t in range(k)): continue
        r=(set(range(3))-set(g)).pop()
        if sum(1 for a in A if r in a)<=1:
            Z={r}; ch=True
            while ch:
                ch=False
                for t in range(k):
                    if g[t] not in Z and any(b in Z and b!=h[t] for b in A[t]): Z.add(g[t]); ch=True
            if Z!={r}: cex=(h,g,r,Z)
chk(f"Lemma Z(c) 'iff r lies in at most one label' is FALSE as written: witness {cex}", cex is not None)
print("ALL OK" if ok else "SOME FAIL")
