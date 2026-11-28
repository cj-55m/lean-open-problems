# random k-step minors (vertex deletions / edge contractions) of a graph6 seed, connected results only; prints graph6
import sys, random
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>k)&1 for k in range(5,-1,-1)]
    A=[set() for _ in range(n)]; i=0
    for j in range(1,n):
        for a in range(j):
            if bits[i]: A[a].add(j); A[j].add(a)
            i+=1
    return A
def enc(A):
    n=len(A); bits=[]
    for j in range(1,n):
        for a in range(j): bits.append(1 if a in A[j] else 0)
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
def conn(A):
    seen={0}; st=[0]
    while st:
        v=st.pop()
        for u in A[v]:
            if u not in seen: seen.add(u); st.append(u)
    return len(seen)==len(A)
def step(A,rng):
    n=len(A); v=rng.randrange(n); B=[set(x) for x in A]
    if rng.random()<0.5 and B[v]:
        u=rng.choice(sorted(B[v]))
        for w in B[v]:
            if w!=u: B[u].add(w); B[w].add(u)
    for w in B[v]: B[w].discard(v)
    idx=[i for i in range(n) if i!=v]; mp={x:i for i,x in enumerate(idx)}
    return [set(mp[w] for w in B[x]) for x in idx]
seed=sys.argv[1]; target=int(sys.argv[2]); cnt=int(sys.argv[3]); rng=random.Random(int(sys.argv[4])); out=set()
tries=0
while len(out)<cnt and tries<cnt*50:
    tries+=1; A=dec(seed)
    while len(A)>target: A=step(A,rng)
    if conn(A): out.add(enc(A))
print('\n'.join(sorted(out)))
