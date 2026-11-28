# lx_verify.py (R3): independent brute-force verifier (pure Python, from the definitions) for the LX claims in BOARD "R3 p1-counterexample-data" final section.
import itertools
def comps(m, L0):
    p=list(range(m))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in L0: p[f(a)]=f(b)
    return [f(x) for x in range(m)]
def LX(sets, m, L0, U):
    w=[0]*m
    for a,b in L0: w[a]+=1; w[b]+=1
    for u in U: w[u]+=1
    if max(w)>2: return False
    cp=comps(m,L0)
    for r in range(m+1):
        for S in itertools.combinations(range(m),r):
            S=set(S); c=sum(1 for A in sets if len({cp[x] for x in A-S})<=1)
            if 2*c > 2*len(S)-sum(w[x] for x in S)+1: return False
    return True
def HYPC(sets,m,L0):
    cp=comps(m,L0); C=[{cp[x] for x in A} for A in sets]; G=sorted(set(cp))
    for r in range(len(G)+1):
        for S in itertools.combinations(G,r):
            if sum(1 for A in C if len(A-set(S))<=1)>r: return False
    return True
def HYPW(sets,m,L0):
    w=[0]*m
    for a,b in L0: w[a]+=1; w[b]+=1
    for r in range(m+1):
        for S in itertools.combinations(range(m),r):
            S=set(S); c=sum(1 for A in sets if len(A-S)<=1)
            if 2*c>2*len(S)-sum(w[x] for x in S)+1: return False
    return True
def goal(sets,m,L0,U):
    for choice in itertools.product(*[list(itertools.combinations(sorted(A),2)) for A in sets]):
        E=list(L0)+list(choice); deg=[0]*m
        for a,b in E: deg[a]+=1; deg[b]+=1
        if any(deg[x]>2-(x in U) for x in range(m)): continue
        p=list(range(m)); ok=True
        def f(x):
            while p[x]!=x: x=p[x]
            return x
        for a,b in E:
            if f(a)==f(b): ok=False; break
            p[f(a)]=f(b)
        if ok: return True
    return False
def steps(sets,m,L0,U):
    w=[0]*m
    for a,b in L0: w[a]+=1; w[b]+=1
    for u in U: w[u]+=1
    cp=comps(m,L0); good=[]
    for i,A in enumerate(sets):
        for a,b in itertools.combinations(sorted(A),2):
            if w[a]<=1 and w[b]<=1 and cp[a]!=cp[b]:
                if LX(sets[:i]+sets[i+1:],m,L0+[(a,b)],U): good.append((i,a,b))
    return good
S=lambda *xs:[set(x) for x in xs]
# 1. HYPC & HYPW but unsolvable (3x7)
F1=S({0,1,2,3,4},{3,4,5,6},{5,6}); L1=[(1,5),(2,6),(3,4)]
print("inst1 HP",LX(F1,7,[],[]),"HYPC",HYPC(F1,7,L1),"HYPW",HYPW(F1,7,L1),"LX",LX(F1,7,L1,[]),"solvable",goal(F1,7,L1,set()))
# 2. LX true, solvable, but NO single step keeps LX (4x7)
F2=S({0,1,3,4,5,6},{2,3,4,5},{2,4,5,6},{3,6}); L2=[(0,6),(1,3)]; U2={2}   # lx_ind prints U as a hex bitmask: U=4 means element 2
print("inst2 HP",LX(F2,7,[],[]),"LX",LX(F2,7,L2,U2),"solvable",goal(F2,7,L2,U2),"LX-preserving steps",steps(F2,7,L2,U2))
