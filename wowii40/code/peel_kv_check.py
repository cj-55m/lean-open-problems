# independent brute-force check of peel_kv: reads "D g6 Tmask v best" lines, recomputes max edges of a (T,v)-linear forest by edge-subset DFS
import sys
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        x=ord(c)-63
        bits+=[(x>>k)&1 for k in range(5,-1,-1)]
    E=[];i=0
    for j in range(1,n):
        for a in range(j):
            if bits[i]: E.append((a,j))
            i+=1
    return n,E
def best(n,E,T,v):
    E=[(a,b) for a,b in E if not (a in T and b in T)]
    m=len(E); res=[-10**6]; deg=[0]*n
    def find(par,x):
        while par[x]!=x: x=par[x]
        return x
    def rec(i,cnt,par):
        if i==m:
            if all(deg[t]==2 for t in T if t!=v) and deg[v]<=1: res[0]=max(res[0],cnt)
            return
        a,b=E[i]
        if deg[a]<2 and deg[b]<2 and not (a==v and deg[a]>=1) and not (b==v and deg[b]>=1):
            ra,rb=find(par,a),find(par,b)
            if ra!=rb:
                q=par[:]; q[ra]=rb; deg[a]+=1;deg[b]+=1
                rec(i+1,cnt+1,q); deg[a]-=1;deg[b]-=1
        rec(i+1,cnt,par)
    rec(0,0,list(range(n))); return res[0]
tot=0;bad=0
for line in sys.stdin:
    if not line.startswith('D '): continue
    _,g,Tm,v,b=line.split(); Tm=int(Tm); v=int(v); b=int(b); n,E=dec(g)
    T={i for i in range(n) if (Tm>>i)&1}
    r=best(n,E,T,v); tot+=1
    if r<0: r=n-99
    if r!=b: bad+=1; print('MISMATCH',g,sorted(T),v,'cpp',b,'py',r)
print('triples checked',tot,'mismatches',bad)
