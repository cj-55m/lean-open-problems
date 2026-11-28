# for given g6 graphs: print p, nu, n, and all minimal reducing sets S (|S|<=2) with (dp, dnu), adjacency of S, classes
import sys, itertools
sys.setrecursionlimit(10000)
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
def tables(n,adj):
    N=1<<n; mm=[0]*N; EE=[0]*N; nu=[0]*N
    for S in range(1,N):
        best=99; e=0; t=S
        while t:
            v=(t&-t).bit_length()-1; t&=t-1; U=S^(1<<v)
            d=mm[U] if (adj[v]&EE[U]) else mm[U]+1
            if d<best: best=d; e=1<<v
            elif d==best: e|=1<<v
        mm[S]=best; EE[S]=e
        v=(S&-S).bit_length()-1; U=S^(1<<v); b=nu[U]; t=adj[v]&U
        while t:
            w=(t&-t).bit_length()-1; t&=t-1
            c=1+nu[U^(1<<w)]
            if c>b: b=c
        nu[S]=b
    return mm,nu
for line in sys.stdin:
    s=line.split()[0]; n,adj=dec(s); mm,nu=tables(n,adj); A=(1<<n)-1; p,v=mm[A],nu[A]
    col=[-1]*n; col[0]=0; st=[0]
    while st:
        a=st.pop()
        for b in range(n):
            if adj[a]>>b&1 and col[b]<0: col[b]=1-col[a]; st.append(b)
    out=[]
    for k in (1,2):
        for S in itertools.combinations(range(n),k):
            m=A
            for x in S: m&=~(1<<x)
            if mm[m]+nu[m]>=p+v:
                adjS = k==2 and (adj[S[0]]>>S[1]&1)
                out.append((S,mm[m]-p,nu[m]-v,'adj' if adjS else ('same' if k==2 and col[S[0]]==col[S[1]] else 'opp-nonadj' if k==2 else '')))
        if out: break
    from collections import Counter
    print(s,'n',n,'p',p,'nu',v,'sizes',sum(1 for c in col if c==0),sum(1 for c in col if c==1),'#red',len(out),Counter((o[1],o[2],o[3]) for o in out))
