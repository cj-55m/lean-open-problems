# 2-set encoding witness: {01},{23},{0124},{0135},{2345}; normalise = merge two 2-sets sharing x into their symmetric difference and delete x elsewhere.
import itertools as it
def subsets(B):
    B=list(B)
    for r in range(len(B)+1):
        for S in it.combinations(B,r): yield frozenset(S)
def HP(A):
    B=set().union(*A) if A else set()
    return all(sum(1 for a in A if len(a-S)<=1)<=len(S) for S in subsets(B))
def normalise(A):
    A=[set(a) for a in A]
    while True:
        if any(len(a)<2 for a in A): return None
        ch=False
        for i,j in it.combinations(range(len(A)),2):
            if len(A[i])==2 and len(A[j])==2 and A[i]&A[j]:
                if A[i]==A[j]: return None
                x=A[i]&A[j]; m=A[i]^A[j]; A[i]=m; del A[j]
                for q in range(len(A)):
                    if q!=i: A[q]-=x
                ch=True; break
        if not ch: return [frozenset(a) for a in A]
A=[frozenset(map(int,s)) for s in ["01","23","0124","0135","2345"]]
print("HP",HP(A), "normalised-HP", (lambda g: g is not None and HP(g))(normalise(A)))
good=[]
for t,a in enumerate(A):
    if len(a)<3: continue
    for b in a:
        g=list(A); g[t]=a-{b}; g=normalise(g)
        if g is not None and HP(g): good.append(("del",t,b))
    for x,y in it.combinations(sorted(a),2):
        g=list(A); g[t]=frozenset({x,y}); g=normalise(g)
        if g is not None and HP(g): good.append(("shrink",t,x,y))
print("good moves:",good)
