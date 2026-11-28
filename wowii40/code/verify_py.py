# Independent (slow, different algorithms) recomputation of f, b, p for cross-validation of cx_check/cx_big.
#  f: subsets + union-find;  b: subsets + BFS 2-colouring;  p: n - (max edges of a spanning linear forest) by DFS over edge subsets
#  with degree<=2 and union-find acyclicity (edge-based, unrelated to the subset DP used in the C++ tools).
# usage: geng -c n | cx_check 99 0 -1 | python3 verify_py.py     (cx_check with T=99 prints every graph)
import sys, itertools
def dec(s):
    n=ord(s[0])-63; E=[]; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1: E.append((i,j))
            k+=1
    return n,E
def forest(V,E):
    par={v:v for v in V}
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    for a,b in E:
        if a in par and b in par:
            ra,rb=fd(a),fd(b)
            if ra==rb: return False
            par[ra]=rb
    return True
def bipartite(V,E):
    adj={v:[] for v in V}
    for a,b in E:
        if a in adj and b in adj: adj[a].append(b); adj[b].append(a)
    col={}
    for s in V:
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            u=st.pop()
            for w in adj[u]:
                if w not in col: col[w]=1-col[u]; st.append(w)
                elif col[w]==col[u]: return False
    return True
def maxlin(n,E):
    best=0; deg=[0]*n; par=list(range(n))
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    def rec(i,cnt):
        nonlocal best
        if cnt+len(E)-i<=best: return
        if i==len(E): best=cnt; return
        a,b=E[i]
        if deg[a]<2 and deg[b]<2:
            ra,rb=fd(a),fd(b)
            if ra!=rb:
                par[ra]=rb; deg[a]+=1; deg[b]+=1
                rec(i+1,cnt+1)
                par[ra]=ra; deg[a]-=1; deg[b]-=1
        rec(i+1,cnt)
    rec(0,0); return best
bad=0; tot=0
for line in sys.stdin:
    t=line.split()
    if len(t)<6 or t[0].startswith('DOM'): continue
    s=t[0]; n,E=dec(s); f0,b0,p0=int(t[2]),int(t[3]),int(t[4])
    f=b=0
    for r in range(n,0,-1):
        if f and b: break
        for V in itertools.combinations(range(n),r):
            if not f and forest(V,E): f=r
            if not b and bipartite(V,E): b=r
            if f and b: break
    p=n-maxlin(n,E); tot+=1
    if (f,b,p)!=(f0,b0,p0): bad+=1; print('MISMATCH',s,(f,b,p),(f0,b0,p0))
print('checked',tot,'mismatches',bad)
