# R3 referee 1, part 2: Theorem DE (a),(c), LX F4/F5, BM- small n -- independent brute force from the written definitions.
import itertools as it
def subsets(B):
    B=list(B)
    for r in range(len(B)+1):
        for S in it.combinations(B,r): yield frozenset(S)
ok=True
def chk(name,c):
    global ok; print(("OK  " if c else "FAIL")+" "+name); ok&=bool(c)

class UF:
    def __init__(s): s.p={}
    def f(s,x):
        s.p.setdefault(x,x)
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        a,b=s.f(a),s.f(b)
        if a==b: return False
        s.p[a]=b; return True
def linear_forest(edges):
    deg={}; uf=UF()
    for a,b in edges:
        if a==b: return False
        deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
        if deg[a]>2 or deg[b]>2: return False
        if not uf.u(a,b): return False
    return True

# ---------- two-ended model
def hpplus(A,B,M):
    U=set(x for p in M for x in p); Ms=set(frozenset(p) for p in M)
    for S in subsets(B):
        c=0
        for a in A:
            r=a-S
            if len(r)<=1 or r in Ms: c+=1
        if c>len(S)-len(S&U)//2: return False
    return True
def solutions(A,M):
    Ms=[tuple(p) for p in M]; cnt=0
    choices=[list(it.combinations(sorted(a),2)) for a in A]
    for ch in it.product(*choices):
        if linear_forest(Ms+list(ch)): cnt+=1
    return cnt
def moves(A,B,M):
    Ms=set(frozenset(p) for p in M); U={x for p in M for x in p}
    partner={}
    for p in M:
        a,b=tuple(p); partner[a]=b; partner[b]=a
    for i,a in enumerate(A):
        for x,y in it.combinations(sorted(a),2):
            if frozenset({x,y}) in Ms: continue
            D={x,y}&U
            xs=partner.get(x,x); ys=partner.get(y,y)
            M2=[p for p in M if not (set(p)&{x,y})]+[frozenset({xs,ys})]
            A2=[b-D for j,b in enumerate(A) if j!=i]
            yield (i,x,y),A2,frozenset(B)-D,M2
def S(sets): return [frozenset(int(c) for c in s) for s in sets]
A=S(["27","1457","1346","1245"]); B=frozenset(range(8)); M=[frozenset({0,5}),frozenset({2,6}),frozenset({3,7})]
mv=list(moves(A,B,M)); good=[m for m,A2,B2,M2 in mv if hpplus(A2,B2,M2)]
chk(f"DE(a): HP+={hpplus(A,B,M)} solutions={solutions(A,M)} moves={len(mv)} good={len(good)}", hpplus(A,B,M) and solutions(A,M)==8 and len(mv)==19 and not good)
# DE(b): t1..t4,B,B,B with M empty, commit B's to 05, 26, 37 keeping HP+ each step
A0=A+[B,B,B]; st=(A0,B,[]); okb=hpplus(*st)
cur_A,cur_B,cur_M=A0,B,[]
for idx,(x,y) in zip([4,4,4],[(0,5),(2,6),(3,7)]):
    found=None
    for m,A2,B2,M2 in moves(cur_A,cur_B,cur_M):
        if m==(idx,x,y): found=(A2,B2,M2)
    cur_A,cur_B,cur_M=found; okb&=hpplus(cur_A,cur_B,cur_M)
chk(f"DE(b): reachable, end state equals Sigma*: {okb and sorted(map(sorted,cur_A))==sorted(map(sorted,A)) and set(cur_M)==set(M)}", okb and sorted(map(sorted,cur_A))==sorted(map(sorted,A)) and set(cur_M)==set(M))
# DE(c): P1 start
A=S(["012","01235","0145","016","246","3456"]); B=frozenset(range(8)); M=[frozenset({5,7})]
mv=list(moves(A,B,M)); good=[m for m,A2,B2,M2 in mv if hpplus(A2,B2,M2)]
def HP(A,B): return all(sum(1 for a in A if len(a-S)<=1)<=len(S) for S in subsets(B))
chk(f"DE(c): HP={HP(A,frozenset(range(7)))} HP+={hpplus(A,B,M)} solutions={solutions(A,M)} moves={len(mv)} good={len(good)}", HP(A,frozenset(range(7))) and hpplus(A,B,M) and solutions(A,M)==148 and len(mv)==31 and not good)

# ---------- LX
def comps(B,L0):
    uf=UF()
    for b in B: uf.f(b)
    for a,b in L0: uf.u(a,b)
    return {b:uf.f(b) for b in B}
def LX(A,B,L0,U):
    cp=comps(B,L0); deg={b:0 for b in B}
    for a,b in L0: deg[a]+=1; deg[b]+=1
    w={b:deg[b]+(b in U) for b in B}
    if max(w.values())>2: return False
    for Sx in subsets(B):
        c=sum(1 for a in A if len({cp[x] for x in a-Sx})<=1)
        if 2*c>2*len(Sx)-sum(w[b] for b in Sx)+1: return False
    return True
def goal(A,B,L0,U):
    for ch in it.product(*[list(it.combinations(sorted(a),2)) for a in A]):
        E=list(L0)+list(ch)
        if not linear_forest(E): continue
        deg={b:0 for b in B}
        for a,b in E: deg[a]+=1; deg[b]+=1
        if all(deg[b]<=2-(b in U) for b in B): return True
    return False
def HPc(A,B): return all(sum(1 for a in A if len(a-S)<=1)<=len(S) for S in subsets(B))
# F4
A=S(["01234","3456","56"]); B=frozenset(range(7)); L0=[(1,5),(2,6),(3,4)]
cp=comps(B,L0); roots=sorted(set(cp.values())); Ac=[frozenset(cp[x] for x in a) for a in A]
deg={b:0 for b in B}
for a,b in L0: deg[a]+=1; deg[b]+=1
hypw=all(2*sum(1 for a in A if len(a-Sx)<=1)<=2*len(Sx)-sum(deg[b] for b in Sx)+1 for Sx in subsets(B))
chk(f"LX F4: HP={HPc(A,B)} HYPC={HPc(Ac,frozenset(roots))} HYPW={hypw} LX={LX(A,B,L0,set())} Goal={goal(A,B,L0,set())}", HPc(A,B) and HPc(Ac,frozenset(roots)) and hypw and not LX(A,B,L0,set()) and not goal(A,B,L0,set()))
# F5
for A,L0 in ((S(["0156","2356","2456","34"]),[(0,4),(1,3)]),(S(["013456","2345","2456","36"]),[(0,6),(1,3)])):
    B=frozenset(range(7)); U={2}
    lx=LX(A,B,L0,U); gl=goal(A,B,L0,U); keep=[]
    cp=comps(B,L0); deg={b:0 for b in B}
    for a,b in L0: deg[a]+=1; deg[b]+=1
    for i,a in enumerate(A):
        for x,y in it.combinations(sorted(a),2):
            if cp[x]==cp[y] or deg[x]+(x in U)>1 or deg[y]+(y in U)>1: continue
            if LX([b for j,b in enumerate(A) if j!=i],B,L0+[(x,y)],U): keep.append((i,x,y))
    chk(f"LX F5 instance {A}: LX={lx} Goal={gl} LX-preserving commits={keep}", lx and gl and not keep)

# ---------- BM- for all labelled connected bipartite graphs n<=6, all matchings
def connected(n,E):
    adj={i:set() for i in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==n
def bip(n,E):
    col={}
    adj={i:set() for i in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    for s in range(n):
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in col: col[y]=1-col[x]; st.append(y)
                elif col[y]==col[x]: return False
    return True
def tau(V,E):
    V=list(V)
    for k in range(len(V)+1):
        for T in it.combinations(V,k):
            Ts=set(T); uf=UF(); good=True
            for a,b in E:
                if a in Ts or b in Ts: continue
                if not uf.u(a,b): good=False; break
            if good: return k
def contract(n,E,M):
    lab=list(range(n))
    for a,b in M: lab[b]=a
    V=set(lab); E2=set()
    for a,b in E:
        x,y=lab[a],lab[b]
        if x!=y: E2.add((min(x,y),max(x,y)))
    return V,E2
def lM(E,M):
    rest=[e for e in E if e not in M]; best=-1
    for k in range(len(rest),-1,-1):
        for C in it.combinations(rest,k):
            if linear_forest(list(M)+list(C)): return len(M)+k
    return len(M)
def matchings(E):
    E=list(E); res=[[]]
    def rec(i,cur,used):
        for j in range(i,len(E)):
            a,b=E[j]
            if a in used or b in used: continue
            res.append(cur+[E[j]]); rec(j+1,cur+[E[j]],used|{a,b})
    rec(0,[],set()); return res
fails=0; pairs=0
for n in range(2,7):
    allE=list(it.combinations(range(n),2))
    for mask in range(1<<len(allE)):
        E=[allE[i] for i in range(len(allE)) if mask>>i&1]
        if not connected(n,E) or not bip(n,E): continue
        for M in matchings(E):
            pairs+=1
            V2,E2=contract(n,E,M)
            if lM(E,M)<2*tau(V2,E2)+1: fails+=1
chk(f"BM- all labelled connected bipartite graphs n<=6, all matchings: pairs={pairs} failures={fails}", fails==0)
print("ALL OK" if ok else "SOME FAIL")
