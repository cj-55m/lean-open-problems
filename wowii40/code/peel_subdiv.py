# peel_subdiv.py: from 2-connected tau-edge-critical graphs (CRIT lines on stdin) build BIPARTITE critical graphs by subdividing
# exactly the monochromatic edges of a vertex 2-colouring (Lemma C3 keeps criticality).  Output graph6 with nmin <= n <= nmax.
import sys, random
nmin=int(sys.argv[1]); nmax=int(sys.argv[2]); cap=int(sys.argv[3]); random.seed(1)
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
def enc(n,E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[]
    for j in range(1,n):
        for a in range(j): bits.append(1 if (a,j) in S else 0)
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
out=set()
for line in sys.stdin:
    if not line.startswith('CRIT'): continue
    g=line.split()[-1]; n,E=dec(g)
    cols=list(range(1<<(n-1))); random.shuffle(cols)
    got=0
    for c in cols:
        mono=[(a,b) for a,b in E if ((c>>a)&1)==((c>>b)&1)]
        N=n+len(mono)
        if N<nmin or N>nmax: continue
        E2=[(a,b) for a,b in E if ((c>>a)&1)!=((c>>b)&1)]; k=n
        for a,b in mono: E2+= [(a,k),(b,k)]; k+=1
        out.add(enc(N,E2)); got+=1
        if got>=3: break
out=sorted(out); random.shuffle(out)
for g in out[:cap]: print(g)
