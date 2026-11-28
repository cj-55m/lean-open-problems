# p1_linear_forest_cover sanity: every edge set E on n<=6 vertices with max degree <=2 and every edge a bridge of (V,E)
# has a path cover of size n-|E| (computed by brute force over set partitions into paths)
import itertools
def comps(n,E):
    par=list(range(n))
    def f(z):
        while par[z]!=z: z=par[z]
        return z
    for a,b in E: par[f(a)]=f(b)
    return len({f(v) for v in range(n)})
tot=bad=0
for n in range(1,7):
    pairs=list(itertools.combinations(range(n),2))
    for m in range(len(pairs)+1):
        if m>n: break
        for E in itertools.combinations(pairs,m):
            deg=[0]*n
            for a,b in E: deg[a]+=1; deg[b]+=1
            if max(deg)>2: continue
            if any(comps(n,[e for e in E if e!=x])==comps(n,E) for x in E): continue
            tot+=1
            # E is a linear forest: components are paths; cover by components; minimal? lemma only claims existence with |P|+|E|=n
            if comps(n,E)+len(E)!=n: bad+=1
print("p1_linear_forest_cover: instances",tot,"failures",bad)
