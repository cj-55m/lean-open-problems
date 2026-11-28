# From the 370 two-connected n=10 graphs with p > scat: subdivide every edge subset of size <=K that makes the graph bipartite.
# Output graph6 (n<=10+K) to stdout; feed to cx_big and grep dom=1 & bip=1 to find H1-domain graphs.
import sys, itertools, glob
K=int(sys.argv[1])
def dec(s):
    n=ord(s[0])-63; E=[]; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1: E.append((i,j))
            k+=1
    return n,E
def g6(n,E):
    E=set(E); bits=[]
    for j in range(1,n):
        for i in range(j):
            bits.append(1 if (i,j) in E else 0)
    while len(bits)%6: bits.append(0)
    s=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for t in bits[k:k+6]: v=v*2+t
        s+=chr(v+63)
    return s
def bip(n,E):
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    col=[-1]*n
    for s in range(n):
        if col[s]>=0: continue
        col[s]=0; st=[s]
        while st:
            u=st.pop()
            for w in adj[u]:
                if col[w]<0: col[w]=1-col[u]; st.append(w)
                elif col[w]==col[u]: return False
    return True
src=set()
for fn in glob.glob('run10/out_*.txt'):
    for l in open(fn):
        if l.startswith('DOM'): src.add(l.split()[1])
for s in sorted(src):
    n,E=dec(s)
    for r in range(1,K+1):
        for D in itertools.combinations(range(len(E)),r):
            EE=[e for i,e in enumerate(E) if i not in D]; nn=n
            for i in D:
                a,b=E[i]; EE+= [(a,nn),(b,nn)]; nn+=1
            if bip(nn,EE): print(g6(nn,EE), 'sub%d(%s)'%(r,s))
