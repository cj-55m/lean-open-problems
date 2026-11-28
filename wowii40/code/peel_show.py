# peel_show.py g6 v : print structure, all min FVS, all (*)-witness paths from v (bipartite), with Delta-tau
import sys, itertools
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
g=sys.argv[1]; v=int(sys.argv[2]); n,E=dec(g)
adj=[set() for _ in range(n)]
for a,b in E: adj[a].add(b); adj[b].add(a)
def forest(S):
    S=set(S); seen=set()
    for s in S:
        if s in seen: continue
        st=[(s,-1)]; seen.add(s)
        while st:
            x,p=st.pop()
            for y in adj[x]:
                if y in S and y!=p:
                    if y in seen: return False
                    seen.add(y); st.append((y,x))
    return True
from functools import lru_cache
@lru_cache(None)
def f(S):
    S=frozenset(S)
    if forest(S): return len(S)
    return max(f(S-{x}) for x in S)
V=frozenset(range(n)); F=f(V); tau=n-F
print('n',n,'m',len(E),'f',F,'tau',tau); 
for x in range(n): print(x,sorted(adj[x]))
Ts=[set(T) for T in itertools.combinations(range(n),tau) if forest(V-set(T))]
print('min FVS:',len(Ts),[sorted(T) for T in Ts][:60])
def ntc(S):
    S=set(S); seen=set(); c=0
    for s in S:
        if s in seen: continue
        comp={s}; st=[s]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y in S and y not in comp: comp.add(y); st.append(y)
        seen|=comp
        if len(comp)>1: c+=1
    return c
res=[]
def dfs(P):
    X=frozenset(P); R=V-X
    if R:
        dt=(n-F)-(len(R)-f(R)); c=ntc(R)
        lhs=2*(len(X)-dt)+c
        if lhs>=len(X)+2 or (lhs>=len(X)+1 and adj[P[-1]]&R): res.append((len(P),list(P),dt,c,max(len(T&X) for T in Ts)))
    if len(P)>=int(sys.argv[3]) if len(sys.argv)>3 else 6: return
    for y in adj[P[-1]]:
        if y not in X: dfs(P+[y])
dfs([v]); res.sort()
print('witnesses (len,path,dtau,c,max|T∩X|):',len(res))
for r in res[:25]: print(r)
