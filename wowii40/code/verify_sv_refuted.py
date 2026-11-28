# Independent pure-python check (no shared code with the C++ DPs) that the 14-vertex bipartite graphs below are
# 2-connected, have p = 2, and admit NO valid single-vertex reduction:
#   for every v:  f(G-v) = f(G)  and  p(G-v) <= p(G)   (bipartite, so b(G-v) = b(G)-1; hence val(v) = -1 or -2).
import sys
def dec(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+=[(v>>(5-t))&1 for t in range(6)]
    adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
def analyse(n,adj,V):
    # returns (connected, bipartite, f, p<=1, p<=2) for the induced subgraph on bitmask V
    verts=[v for v in range(n) if V>>v&1]
    seen=1<<verts[0]; fr=[verts[0]]
    while fr:
        x=fr.pop(); nb=adj[x]&V&~seen
        while nb:
            y=(nb&-nb).bit_length()-1; nb&=nb-1; seen|=1<<y; fr.append(y)
    conn=(seen==V)
    # forest: S acyclic iff edges(S) = |S| - components(S); use peeling: acyclic iff repeatedly removing deg<=1 vertices empties S
    def acyclic(S):
        ch=True
        while ch and S:
            ch=False; t=S
            while t:
                v=(t&-t).bit_length()-1; t&=t-1
                if bin(adj[v]&S).count('1')<=1: S&=~(1<<v); ch=True
        return S==0
    f=0; sub=V
    while sub:
        c=bin(sub).count('1')
        if c>f and acyclic(sub): f=c
        sub=(sub-1)&V
    # Hamiltonian-path sets: ends[S] = bitmask of possible last vertices of a Hamiltonian path of G[S]
    ends={}
    subs=[]; sub=V
    while sub: subs.append(sub); sub=(sub-1)&V
    subs.sort(key=lambda s: bin(s).count('1'))
    for S in subs:
        if S&(S-1)==0: ends[S]=S; continue
        e=0; t=S
        while t:
            v=(t&-t).bit_length()-1; t&=t-1
            if ends[S^(1<<v)]&adj[v]: e|=1<<v
        ends[S]=e
    p1 = ends[V]!=0
    p2 = p1 or any(ends[S] and ends[V^S] for S in subs if S!=V)
    return conn,f,p1,p2
for g in sys.argv[1:]:
    n,adj=dec(g); full=(1<<n)-1
    bip=all((adj[i]>>j&1)==0 for i in range(7) for j in range(7)) and all((adj[i]>>j&1)==0 for i in range(7,14) for j in range(7,14))
    conn,f,p1,p2=analyse(n,adj,full)
    ok=True; twoc=True
    for v in range(n):
        c,fv,q1,q2=analyse(n,adj,full^(1<<v))
        twoc&=c; ok&=(fv==f) and q2
    print(g,"n=",n,"bipartite(0-6|7-13)=",bip,"2-connected=",conn and twoc,"f=",f,"traceable=",p1,"p<=2=",p2,
          "all v: f(G-v)=f and p(G-v)<=2 :",ok)
