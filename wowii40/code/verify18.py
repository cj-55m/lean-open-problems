# Independent (pure python, different algorithms) verification that the 18-vertex graph of h2_example18.py satisfies all H2 hypotheses.
import sys, itertools
sys.setrecursionlimit(10000)
D=[(0,5),(1,6),(2,6),(1,7),(3,7),(0,8),(2,8),(3,8),(0,9),(1,9),(4,9)]
xa,xc,xb,s1,s2,s3,s4,w=10,11,12,13,14,15,16,17
E=D+[(xa,s3),(xa,s4),(xc,s3),(xc,s4),(xb,s1),(xb,s2),(s3,3),(s1,5),(s2,9),(4,s4),(w,s1),(w,s2),(w,s3),(w,s4)]
n=18
adj=[set() for _ in range(n)]
for a,b in E: adj[a].add(b); adj[b].add(a)
def comps(V):
    V=set(V); c=0
    while V:
        s=V.pop(); st=[s]; c+=1
        while st:
            x=st.pop()
            for y in adj[x]:
                if y in V: V.remove(y); st.append(y)
    return c
def bip(V):
    V=set(V); col={}
    for s in V:
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in V: continue
                if y not in col: col[y]=1-col[x]; st.append(y)
                elif col[y]==col[x]: return False
    return True
def hampath(V):
    V=frozenset(V); m=len(V)
    def dfs(v,seen,k):
        if k==m: return [v]
        for u in adj[v]:
            if u in V and u not in seen:
                seen.add(u); r=dfs(u,seen,k+1); seen.discard(u)
                if r: return [v]+r
        return None
    for s in V:
        r=dfs(s,{s},1)
        if r: return r
    return None
allv=set(range(n))
print("connected:",comps(allv)==1, " 2-connected:",all(comps(allv-{v})==1 for v in allv))
print("G bipartite:",bip(allv))
print("vertices v with G-v bipartite:",[v for v in allv if bip(allv-{v})], "(so b=17 and the max induced bipartite subgraphs are exactly these G-v)")
hp=hampath(allv-{w}); print("Hamiltonian path of G-w:",hp)
print("G has Hamiltonian path:",hampath(allv) is not None)
cover=[hp,[w]]; print("so p(G)=2 (cover = that path + {w}), p(G-w)=1 < p(G)")
best=-99;arg=None
for mask in range(1<<n):
    if mask==(1<<n)-1: continue
    S={v for v in range(n) if mask>>v&1}
    val=comps(allv-S)-len(S)
    if val>best: best=val;arg=S
print("scattering number max_S c(G-S)-|S| =",best,"attained e.g. at S =",sorted(arg))
