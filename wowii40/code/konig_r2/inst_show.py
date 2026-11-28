import sys, itertools
exec(open('dec.py').read().split("for g in sys.argv")[0])
g=sys.argv[1]; tm=int(sys.argv[2],16); um=int(sys.argv[3],16)
n,E=dec(g); T={i for i in range(n) if tm>>i&1}; U={i for i in range(n) if um>>i&1}
adj={i:set() for i in range(n)}
for a,b in E: adj[a].add(b); adj[b].add(a)
col={}
for s in range(n):
    if s in col: continue
    col[s]=0; q=[s]
    for a in q:
        for b in adj[a]:
            if b not in col: col[b]=1-col[a]; q.append(b)
t0=min(T); A={v for v in col if col[v]==col[t0]}; B=set(range(n))-A
print('A',sorted(A),'B',sorted(B),'T',sorted(T),'U',sorted(U))
for v in range(n): print(v,sorted(adj[v]))
def acyc(keep):
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in E:
        if a in keep and b in keep:
            ra,rb=f(a),f(b)
            if ra==rb: return False
            p[ra]=rb
    return True
for k in range(1,n):
    for R in itertools.combinations(sorted(T|B),k):
        if acyc(set(range(n))-set(R)):
            d=len(set(R)&U)-2*(k-len(T))-1
            if d>=-1 and set(R)!=T: print('R',R,'tight' if d==0 else 'weight-tau')
Tl=sorted(T)
def sols(i,deg,comp,ch):
    if i==len(Tl):
        if all(deg.get(u,0)<=1 for u in U): print('sol',ch)
        return
    t=Tl[i]
    for a,b in itertools.combinations(sorted(adj[t]&B),2):
        if deg.get(a,0)>=2 or deg.get(b,0)>=2 or comp[a]==comp[b]: continue
        c2=dict(comp); ca,cb=comp[a],comp[b]
        for v in c2:
            if c2[v]==cb: c2[v]=ca
        d2=dict(deg); d2[a]=d2.get(a,0)+1; d2[b]=d2.get(b,0)+1
        sols(i+1,d2,c2,ch+[(t,a,b)])
sols(0,{},{v:v for v in range(n)},[])
