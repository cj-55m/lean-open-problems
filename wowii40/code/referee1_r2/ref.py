import sys, itertools
def g6(s):
    d=[ord(c)-63 for c in s]; n=d[0]; bits=[]
    for x in d[1:]: bits+= [(x>>i)&1 for i in range(5,-1,-1)]
    adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
def sub(adj,keep):
    idx=[i for i in range(len(adj)) if keep>>i&1]; pos={v:i for i,v in enumerate(idx)}
    na=[]
    for v in idx:
        m=0
        for u in idx:
            if adj[v]>>u&1: m|=1<<pos[u]
        na.append(m)
    return len(idx),na
def comps(n,adj,mask):
    c=0; rem=mask; sizes=[]
    while rem:
        v=rem&-rem; comp=v; fr=v
        while fr:
            x=fr&-fr; fr^=x; nb=adj[x.bit_length()-1]&mask&~comp; comp|=nb; fr|=nb
        rem&=~comp; c+=1; sizes.append(bin(comp).count('1'))
    return c,sizes
def edges_in(n,adj,mask):
    e=0; m=mask
    while m:
        x=m&-m; m^=x; e+=bin(adj[x.bit_length()-1]&mask).count('1')
    return e//2
def is_forest(n,adj,mask):
    c,_=comps(n,adj,mask); return edges_in(n,adj,mask)==bin(mask).count('1')-c
def is_bip(n,adj,mask):
    col={}; rem=mask
    while rem:
        v=(rem&-rem).bit_length()-1; col[v]=0; st=[v]; rem&=~(1<<v)
        while st:
            x=st.pop(); nb=adj[x]&mask
            while nb:
                y=(nb&-nb).bit_length()-1; nb&=nb-1
                if y in col:
                    if col[y]==col[x]: return False
                else: col[y]=1-col[x]; st.append(y); rem&=~(1<<y)
    return True
def fmax(n,adj):
    best=0
    for mask in range(1<<n):
        k=bin(mask).count('1')
        if k>best and is_forest(n,adj,mask): best=k
    return best
def bmax(n,adj):
    if is_bip(n,adj,(1<<n)-1): return n
    best=0
    for mask in range(1<<n):
        k=bin(mask).count('1')
        if k>best and is_bip(n,adj,mask): best=k
    return best
def hamsets(n,adj):
    # ends[mask] = bitmask of possible end vertices of a Hamiltonian path of G[mask]
    ends=[0]*(1<<n)
    for v in range(n): ends[1<<v]=1<<v
    for mask in range(1,1<<n):
        e=ends[mask]
        if not e: continue
        nb=0; ee=e
        while ee:
            x=(ee&-ee).bit_length()-1; ee&=ee-1; nb|=adj[x]
        nb&=~mask
        while nb:
            y=nb&-nb; nb^=y; ends[mask|y]|=y
    return ends
def pcov(n,adj,maxp=3):
    ends=hamsets(n,adj); full=(1<<n)-1
    if ends[full]: return 1
    ok=[m for m in range(1,full) if ends[m]]
    oks=set(ok)
    for m in ok:
        if (full^m) in oks: return 2
    return 3  # means >=3
def scat(n,adj):
    best=-99; full=(1<<n)-1
    for S in range(full):
        c,_=comps(n,adj,full^S); best=max(best,c-bin(S).count('1'))
    return best
def twoconn(n,adj):
    full=(1<<n)-1
    return all(comps(n,adj,full^(1<<v))[0]==1 for v in range(n)) and comps(n,adj,full)[0]==1
if __name__=="__main__":
    mode=sys.argv[1]
    for s in sys.argv[2:]:
        n,adj=g6(s); full=(1<<n)-1
        f=fmax(n,adj); b=bmax(n,adj); p=pcov(n,adj)
        print(s,"n",n,"m",sum(bin(a).count('1') for a in adj)//2,"f",f,"b",b,"p",p,"2conn",twoconn(n,adj),"bip",b==n, "scat",scat(n,adj),flush=True)
        if mode=="sv":
            res=[]
            for v in range(n):
                n2,a2=sub(adj,full^(1<<v)); res.append((fmax(n2,a2),pcov(n2,a2),bmax(n2,a2)))
            print("  per-vertex (f,p,b) of G-v:",res)
            print("  SVR fails:",all(r[0]==f and r[1]<=p for r in res))
        if mode=="h2":
            # all max bipartite sets
            mb=[m for m in range(1<<n) if bin(m).count('1')==b and is_bip(n,adj,m)]
            for m in mb:
                n2,a2=sub(adj,m); print("  maxbip missing",[v for v in range(n) if not m>>v&1],"p(G[B])",pcov(n2,a2))
