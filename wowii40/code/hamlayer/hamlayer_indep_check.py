# independent (slow, different algorithms) re-check of (**) p + nu <= f and of HL3/Claim Z (max matchings only) for small n.
import sys, itertools
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    E=[]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def is_forest(vs,E):
    par={v:v for v in vs}
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    for a,b in E:
        if a in par and b in par:
            ra,rb=fd(a),fd(b)
            if ra==rb: return False
            par[ra]=rb
    return True
def fnum(n,E):
    for k in range(n,0,-1):
        for vs in itertools.combinations(range(n),k):
            if is_forest(vs,E): return k
def linforest_max(n,E):  # max edges of a linear forest: brute force over edge subsets by DFS
    best=0; deg=[0]*n; par=list(range(n))
    def fd(x):
        while par[x]!=x: x=par[x]
        return x
    def rec(i,c):
        nonlocal best
        if c+len(E)-i<=best: return
        if i==len(E): best=max(best,c); return
        a,b=E[i]
        if deg[a]<2 and deg[b]<2:
            ra,rb=fd(a),fd(b)
            if ra!=rb:
                par[ra]=rb; deg[a]+=1; deg[b]+=1; rec(i+1,c+1); deg[a]-=1; deg[b]-=1; par[ra]=ra
        rec(i+1,c)
    rec(0,0); return best
def matchings_max(n,E):
    best=[]; bs=0
    def rec(i,used,cur):
        nonlocal best,bs
        if i==len(E):
            if len(cur)>bs: bs=len(cur); best=[list(cur)]
            elif len(cur)==bs: best.append(list(cur))
            return
        a,b=E[i]
        if not (used>>a&1) and not (used>>b&1):
            cur.append(E[i]); rec(i+1,used|1<<a|1<<b,cur); cur.pop()
        rec(i+1,used,cur)
    rec(0,0,[]); return bs,best
tot=0; bad=0; zbad=0; ztr=0
for line in sys.stdin:
    n,E=dec(line.strip()); f=fnum(n,E); l=linforest_max(n,E); p=n-l; nu,Ms=matchings_max(n,E); tot+=1
    if p+nu>f: bad+=1; print("VIOLATION",line.strip(),p,nu,f)
    # Claim Z for all maximum matchings and all minimum FVS: brute force over N
    tau=n-f; Ts=[set(T) for T in itertools.combinations(range(n),tau) if is_forest([v for v in range(n) if v not in T],E)]
    adj={v:set() for v in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    for M in Ms:
        Mset=set(M)|set((b,a) for a,b in M)
        for T in Ts:
            ztr+=1; Tl=sorted(T); ok=False
            for choice in itertools.product(*[[h for h in adj[t] if h not in T and (t,h) not in Mset] for t in Tl]):
                if len(set(choice))<len(choice): continue
                L=list(M)+[(t,h) for t,h in zip(Tl,choice)]
                if is_forest(range(n),L): ok=True; break
            if not ok: zbad+=1; print("ZFAIL",line.strip(),M,T)
print("graphs",tot,"(**) violations",bad,"| Z triples (max matchings x min FVS)",ztr,"failures",zbad)
