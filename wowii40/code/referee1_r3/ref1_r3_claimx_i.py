# Claim X implication (i): "X(n) => P1-Ham at every v lying in no proper tight set (take any w)".
# Count (system, v) with v in no proper tight set, and with tight sets avoiding v covering B - v (then no w satisfies X's hypothesis).
import itertools as it
def subsets(B):
    B=list(B)
    for r in range(len(B)+1):
        for S in it.combinations(B,r): yield frozenset(S)
def f(A,J): return sum(1 for a in A if len(a&J)>=2)
for n in (3,4,5):
    B=frozenset(range(n)); cand=[s for s in subsets(B) if len(s)>=2]
    tot=0; cover=0; anyw_bad=0; ex=None
    for A in it.combinations_with_replacement(cand,n-1):
        if not all(f(A,J)>=len(J)-1 for J in subsets(B)): continue
        T=[J for J in subsets(B) if len(J)>=2 and f(A,J)==len(J)-1 and J!=B]
        for v in B:
            if any(v in J for J in T): continue
            tot+=1
            covered=set().union(*T) if T else set()
            if any(w in covered for w in B-{v}): anyw_bad+=1
            if covered>=B-{v}: cover+=1; ex=ex or (A,v)
    print(n,"pairs v in no proper tight set:",tot,"| some w blocked:",anyw_bad,"| all w blocked:",cover, ex)
