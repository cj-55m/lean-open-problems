# peel_optL.py g6 Tmask(hex) v : print adjacency, tau, and all optimal (T,v)-forests (as path lists) up to 12
import sys, itertools
sys.setrecursionlimit(10000)
exec(open('peel_show.py').read().split("g=sys.argv[1]")[0])
g=sys.argv[1]; Tm=int(sys.argv[2],16); v=int(sys.argv[3]); n,E=dec(g)
T={i for i in range(n) if (Tm>>i)&1}
adj=[set() for _ in range(n)]
for a,b in E: adj[a].add(b); adj[b].add(a)
for x in range(n): print(x,'T' if x in T else 'F',sorted(adj[x]))
E2=[(a,b) for a,b in E if not (a in T and b in T)]; m=len(E2); best=[-1,[]]; deg=[0]*n
def find(par,x):
    while par[x]!=x: x=par[x]
    return x
def rec(i,ch,par):
    if len(ch)+(m-i)<best[0]: return
    if i==m:
        if all(deg[t]==2 for t in T if t!=v) and deg[v]<=1:
            if len(ch)>best[0]: best[0]=len(ch); best[1]=[]
            if len(ch)==best[0] and len(best[1])<12: best[1].append(list(ch))
        return
    a,b=E2[i]
    if deg[a]<2 and deg[b]<2 and not (a==v and deg[a]>=1) and not (b==v and deg[b]>=1):
        ra,rb=find(par,a),find(par,b)
        if ra!=rb:
            q=par[:]; q[ra]=rb; deg[a]+=1;deg[b]+=1; ch.append((a,b)); rec(i+1,ch,q); ch.pop(); deg[a]-=1;deg[b]-=1
    rec(i+1,ch,par)
rec(0,[],list(range(n)))
def paths(ch):
    nb={x:[] for x in range(n)}
    for a,b in ch: nb[a].append(b); nb[b].append(a)
    seen=set(); out=[]
    for s in range(n):
        if s in seen or len(nb[s])!=1: continue
        p=[s]; seen.add(s)
        while True:
            nx=[y for y in nb[p[-1]] if y not in seen]
            if not nx: break
            p.append(nx[0]); seen.add(nx[0])
        out.append(p)
    return out
print('T',sorted(T),'v',v,'best edges',best[0])
for ch in best[1]: print(paths(ch))
