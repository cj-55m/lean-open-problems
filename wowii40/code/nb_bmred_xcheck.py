# nb_bmred_xcheck.py -- R3b independent brute-force re-implementation (pure Python, no shared code with the C++ tools):
# for every connected bipartite graph (geng -cb n on stdin) and every matching M: BM- check and irreducibility count (Lemma BR (a)-(c)).
import sys, itertools
def g6(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]: v=ord(ch)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def acyclic(vs,E):
    p={v:v for v in vs}
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in E:
        if a in p and b in p:
            ra,rb=f(a),f(b)
            if ra==rb: return False
            p[ra]=rb
    return True
def contract(n,E,M):
    rep=list(range(n))
    for a,b in M: rep[max(a,b)]=min(a,b)
    V=sorted(set(rep)); EE=set()
    for a,b in E:
        x,y=rep[a],rep[b]
        if x!=y: EE.add((min(x,y),max(x,y)))
    return V,sorted(EE)
def tau(V,E):
    for k in range(len(V)+1):
        for T in itertools.combinations(V,k):
            S=set(V)-set(T)
            if acyclic(S,[e for e in E if e[0] in S and e[1] in S]): return k
def connected(n,E):
    adj={i:set() for i in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    seen={0}; st=[0]
    while st:
        v=st.pop()
        for u in adj[v]:
            if u not in seen: seen.add(u); st.append(u)
    return len(seen)==n
def twoconn(n,E):
    if n<3 or not connected(n,E): return False
    for v in range(n):
        idx=[u for u in range(n) if u!=v]; m={u:i for i,u in enumerate(idx)}
        if not connected(n-1,[(m[a],m[b]) for a,b in E if a!=v and b!=v]): return False
    return True
def lM(n,E,M):
    Ms=set(M); rest=[e for e in E if e not in Ms]
    for k in range(len(rest),-1,-1):
        for S in itertools.combinations(rest,k):
            L=list(M)+list(S); deg=[0]*n
            ok=True
            for a,b in L:
                deg[a]+=1; deg[b]+=1
                if deg[a]>2 or deg[b]>2: ok=False;break
            if ok and acyclic(range(n),L): return len(L)
def matchings(E):
    def rec(i,used,cur):
        if i==len(E): yield list(cur); return
        yield from rec(i+1,used,cur)
        a,b=E[i]
        if a not in used and b not in used:
            cur.append(E[i]); yield from rec(i+1,used|{a,b},cur); cur.pop()
    yield from rec(0,frozenset(),[])
pairs=irr=fail=0; minmar=99
for line in sys.stdin:
    s=line.strip()
    if not s: continue
    n,E=g6(s)
    tc=twoconn(n,E)
    for M in matchings(E):
        pairs+=1; t=tau(*contract(n,E,M)); l=lM(n,E,M)
        if l<2*t+1: fail+=1; print("FAIL",s,M)
        if not tc: continue
        red=False
        for e in M:
            if tau(*contract(n,E,[x for x in M if x!=e]))>=t+1: red=True;break
        if not red:
            for e in E:
                if e in M: continue
                E2=[x for x in E if x!=e]
                if connected(n,E2) and tau(*contract(n,E2,M))==t: red=True;break
        if not red: irr+=1; minmar=min(minmar,l-2*t-1)
print("SUM pairs=%d BMminus_fail=%d irreducible=%d minIrrMargin=%d"%(pairs,fail,irr,minmar))
