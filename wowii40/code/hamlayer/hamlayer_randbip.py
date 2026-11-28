# random bipartite graphs in graph6: usage: hamlayer_randbip.py count seed nmin nmax
import sys, random
cnt=int(sys.argv[1]); random.seed(int(sys.argv[2])); nmin=int(sys.argv[3]); nmax=int(sys.argv[4])
def g6(n,edges):
    bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(1 if (i,j) in edges else 0)
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[k:k+6])),2)) for k in range(0,len(bits),6))
out=0
while out<cnt:
    n=random.randint(nmin,nmax); a=random.randint(n//2-1 if n>4 else 1,n//2+1); a=max(1,min(n-1,a)); b=n-a
    mode=random.random(); E=set()
    if mode<0.4:
        d=random.uniform(0.12,0.7)
        for i in range(a):
            for j in range(a,n):
                if random.random()<d: E.add((i,j))
    elif mode<0.8:  # near-regular sparse: each vertex picks k random nbrs
        k=random.choice([2,3,3,4])
        for i in range(a):
            for j in random.sample(range(a,n),min(k,b)): E.add((i,j))
        for j in range(a,n):
            if random.random()<0.5:
                for i in random.sample(range(a),min(2,a)): E.add((i,j))
    else:  # planted structure: union of a Ham path-ish spanning tree + few edges
        vs=list(range(n))
        for i in range(a):
            E.add((i,random.randrange(a,n)))
        for j in range(a,n):
            E.add((random.randrange(a),j))
        for _ in range(random.randint(0,n)):
            E.add((random.randrange(a),random.randrange(a,n)))
    # connectivity check
    adj=[[] for _ in range(n)]
    for (i,j) in E: adj[i].append(j); adj[j].append(i)
    seen={0}; st=[0]
    while st:
        v=st.pop()
        for w in adj[v]:
            if w not in seen: seen.add(w); st.append(w)
    if len(seen)<n: continue
    print(g6(n,E)); out+=1
