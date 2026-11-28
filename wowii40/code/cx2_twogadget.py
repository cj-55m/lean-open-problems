# domain graphs with p - scat >= 2: k hubs, (k-1) free vertices, r copies of gadget "K_4 + pendants on 3 of its vertices"; pendants adjacent to all hubs
import sys
def enc(n,E):
    A=[[0]*n for _ in range(n)]
    for a,b in E: A[a][b]=A[b][a]=1
    bits=[]
    for j in range(1,n):
        for a in range(j): bits.append(A[a][j])
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
def build(k,r,free,variant):
    E=[]; hubs=list(range(k)); n=k
    fr=list(range(n,n+free)); n+=free
    for x in fr:
        for s in hubs: E.append((x,s))
    for g in range(r):
        K=list(range(n,n+4)); n+=4; P=list(range(n,n+3)); n+=3
        E+=[(K[i],K[j]) for i in range(4) for j in range(i+1,4)]
        for i in range(3): E.append((K[i],P[i]))
        att = P+[K[3]] if variant==1 else P
        for x in att:
            for s in hubs: E.append((x,s))
    return enc(n,E)
for k in (2,3):
    for r in (2,3):
        for free in (k-1,k,k+1):
            for variant in (0,1):
                if k+free+7*r<=24: print(k,r,free,variant,build(k,r,free,variant))
