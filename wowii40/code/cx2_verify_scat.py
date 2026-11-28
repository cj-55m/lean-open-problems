# independent brute-force check of scattering number and 2-connectivity (python sets + DFS); input lines "g6 n f b p x scat"
import sys, itertools
def dec(s):
    n=ord(s[0])-63; A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1: A[i].add(j); A[j].add(i)
            k+=1
    return n,A
def ncomp(A,keep):
    seen=set(); c=0
    for s in keep:
        if s in seen: continue
        c+=1; seen.add(s); st=[s]
        while st:
            u=st.pop()
            for w in A[u]:
                if w in keep and w not in seen: seen.add(w); st.append(w)
    return c
bad=0; tot=0
for line in sys.stdin:
    t=line.split(); n,A=dec(t[0]); V=set(range(n)); sc=-99
    for r in range(0,n):
        for S in itertools.combinations(range(n),r):
            c=ncomp(A,V-set(S))-r
            if c>sc: sc=c
    two=all(ncomp(A,V-{v})==1 for v in range(n)) and ncomp(A,V)==1
    tot+=1
    if sc!=int(t[6]) or not two: bad+=1; print('MISMATCH',t[0],sc,two)
print('scat/2conn checked',tot,'mismatches',bad)
