# peel_c3.py : test Lemma C3 (subdivision / suppression) on the 2-connected tau-edge-critical graphs listed on stdin (g6, n<=9)
import sys, itertools
from functools import lru_cache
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
def fmax(n,E):
    adj=[0]*n
    for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
    full=(1<<n)-1
    acy=bytearray(1<<n); acy[0]=1; best=0
    for S in range(1,full+1):
        t=S
        while t:
            x=(t&-t).bit_length()-1
            if bin(adj[x]&S).count('1')<=1:
                acy[S]=acy[S^(1<<x)]; break
            t&=t-1
        if acy[S]:
            c=bin(S).count('1')
            if c>best: best=c
    return best
def critical(n,E):
    f=fmax(n,E)
    return all(fmax(n,[e for e in E if e!=d])==f+1 for d in E), f
tot=0; sub=0; sup=0; bad=0
for line in sys.stdin:
    g=line.split()[-1]; n,E=dec(g); ok,f=critical(n,E); assert ok, g
    tot+=1
    # subdivide every edge once (one at a time)
    for (a,b) in E:
        E2=[e for e in E if e!=(a,b)]+[(a,n),(b,n)]
        ok2,f2=critical(n+1,E2); sub+=1
        if not ok2 or f2!=f+1: bad+=1; print('SUBDIV FAIL',g,(a,b))
    # suppress every degree-2 vertex with non-adjacent neighbours
    for z in range(n):
        nb=[y for e in E for y in e if z in e and y!=z]
        if len(nb)==2 and (min(nb),max(nb)) not in E:
            m={x:(x if x<z else x-1) for x in range(n) if x!=z}
            E2=[tuple(sorted((m[a],m[b]))) for a,b in E if z not in (a,b)]+[tuple(sorted((m[nb[0]],m[nb[1]])))]
            ok2,f2=critical(n-1,E2); sup+=1
            if not ok2 or f2!=f-1: bad+=1; print('SUPPRESS FAIL',g,z)
print('critical graphs',tot,'subdivisions tested',sub,'suppressions tested',sup,'failures',bad)
