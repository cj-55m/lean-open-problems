# Claim X implication (ii): in an inclusion-minimal tight K containing v, X's hypothesis holds in K for every a in K-v
# i.e. no tight J subset K with a in J, v not in J.  Also check E_K(v,a) directly.
import itertools as it
def subsets(B):
    B=list(B)
    for r in range(len(B)+1):
        for S in it.combinations(B,r): yield frozenset(S)
def f(A,J): return sum(1 for a in A if len(a&J)>=2)
def ham(A,B,s,e):
    B=list(B); n=len(B)
    def rec(p,used):
        if len(p)==n: return p[-1]==e
        u=p[-1]
        for w in B:
            if w in p or (w==e and len(p)<n-1): continue
            for i,a in enumerate(A):
                if i not in used and u in a and w in a and rec(p+[w],used|{i}): return True
        return False
    return rec([s],frozenset())
for n in (3,4,5):
    B=frozenset(range(n)); cand=[s for s in subsets(B) if len(s)>=2]
    hypfail=0; Efail=0; tot=0; ex=None
    for A in it.combinations_with_replacement(cand,n-1):
        if not all(f(A,J)>=len(J)-1 for J in subsets(B)): continue
        T=[J for J in subsets(B) if len(J)>=2 and f(A,J)==len(J)-1]
        for v in B:
            Kv=[K for K in T if v in K]
            mins=[K for K in Kv if not any(K2<K for K2 in Kv)]
            for K in mins:
                AK=[a&K for a in A if len(a&K)>=2]
                for a in K-{v}:
                    tot+=1
                    if any(J<=K and a in J and v not in J for J in T):
                        hypfail+=1; ex=ex or (A,v,K,a)
                    if not ham(AK,K,v,a): Efail+=1
    print(n,"triples",tot,"X-hypothesis fails in K:",hypfail,"E_K(v,a) false:",Efail,ex)
