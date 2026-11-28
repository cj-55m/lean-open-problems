# R2 lean-R2: from a non-bipartite f-edge-critical 2-connected graph with p > sc, build bipartite graphs by choosing a
# 2-colouring of V and subdividing every monochromatic edge once (subdivision preserves 2-connectivity, the feedback
# vertex number and f-edge-criticality). Output graph6 of all results with at most MAXN vertices.
import sys, itertools
def dec(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+= [(v>>(5-i))&1 for i in range(6)]
    E=[]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def enc(n,E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(1 if (i,j) in S else 0)
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
MAXN=int(sys.argv[2]); n,E=dec(sys.argv[1]); out=set()
for mask in range(1<<(n-1)):
    col=[(mask>>i)&1 for i in range(n-1)]+[0]
    mono=[e for e in E if col[e[0]]==col[e[1]]]
    if n+len(mono)>MAXN: continue
    E2=[e for e in E if col[e[0]]!=col[e[1]]]; nn=n
    for a,b in mono:
        E2+=[(a,nn),(b,nn)]; nn+=1
    out.add(enc(nn,E2))
for g in sorted(out): print(g)
