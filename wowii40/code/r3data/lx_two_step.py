# lx_two_step.py (R3): for the F5 instances of lemmas/lx_component_weighted_hypothesis.md, list all commits of TWO sets (i, pair_i), (j, pair_j)
# after which the remaining state satisfies LX.  Uses the brute-force definitions in lx_verify_lib.py.
import itertools, sys
sys.path.insert(0,'.')
from lx_verify_lib import LX, comps
def two_steps(sets,m,L0,U):
    res=[]
    for i,j in itertools.combinations(range(len(sets)),2):
        for pi in itertools.combinations(sorted(sets[i]),2):
            for pj in itertools.combinations(sorted(sets[j]),2):
                L=L0+[pi,pj]; deg=[0]*m
                for a,b in L: deg[a]+=1; deg[b]+=1
                if any(deg[x]+(x in U)>2 for x in range(m)): continue
                cp=list(range(m)); ok=True
                def f(x):
                    while cp[x]!=x: x=cp[x]
                    return x
                for a,b in L:
                    if f(a)==f(b): ok=False;break
                    cp[f(a)]=f(b)
                if not ok: continue
                rest=[s for k,s in enumerate(sets) if k not in (i,j)]
                if LX(rest,m,L,U): res.append(((i,pi),(j,pj)))
    return res
F=[{0,1,5,6},{2,3,5,6},{2,4,5,6},{3,4}]
print("small F5:", two_steps(F,7,[(0,4),(1,3)],{2}))
F=[{0,1,3,4,5,6},{2,3,4,5},{2,4,5,6},{3,6}]
print("twin F5:", two_steps(F,7,[(0,6),(1,3)],{2}))
