# random block graphs (cliques of size 2..5 glued at cut vertices), optionally with a few extra random edges; graph6 + label
import random, sys
def g6(n,E):
    bits=[]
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
N=int(sys.argv[1]); cnt=int(sys.argv[2]); random.seed(int(sys.argv[3])); extra=int(sys.argv[4]) if len(sys.argv)>4 else 0
seen=set()
for it in range(cnt):
    nmax=random.randint(8,N); n=1; E=set(); w=[1,3,1,0.3]
    w=[random.random()+0.05 for _ in range(4)]
    while n<nmax:
        k=min(random.choices([2,3,4,5],weights=w)[0], nmax-n+1)
        v=random.randrange(n) if random.random()<0.7 else max(0,n-1-random.randrange(3))
        new=[v]+list(range(n,n+k-1)); n+=k-1
        for a in new:
            for b in new:
                if a<b: E.add((a,b))
    for _ in range(random.randint(0,extra)):
        a,b=random.sample(range(n),2); E.add((min(a,b),max(a,b)))
    s=g6(n,E)
    if s not in seen: seen.add(s); print(s)
