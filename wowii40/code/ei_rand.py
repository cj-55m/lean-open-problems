# random structured connected graphs -> graph6 on stdout.  usage: ei_rand.py seed count nmin nmax
import sys,random
seed,count,nmin,nmax=map(int,sys.argv[1:5]); rnd=random.Random(seed)
def g6(n,E):
    bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(1 if (i,j) in E else 0)
    while len(bits)%6: bits.append(0)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,bits[k:k+6])),2)) for k in range(0,len(bits),6))
def conn(n,E):
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==n
def gen():
    n=rnd.randint(nmin,nmax); t=rnd.randrange(6); E=set()
    def add(a,b):
        if a!=b: E.add((min(a,b),max(a,b)))
    if t==0:
        p=rnd.uniform(0.15,0.8)
        for j in range(n):
            for i in range(j):
                if rnd.random()<p: add(i,j)
    elif t==1:
        a=rnd.randint(2,n-2); p=rnd.uniform(0.3,0.95)
        for i in range(a):
            for j in range(a,n):
                if rnd.random()<p: add(i,j)
    elif t==2: # two dense blobs + few links
        a=rnd.randint(3,n-3); p=rnd.uniform(0.5,1.0); bipb=rnd.random()<0.5
        for blk in (range(a),range(a,n)):
            blk=list(blk); h=len(blk)//2
            for x in blk:
                for y in blk:
                    if x<y and rnd.random()<p and (not bipb or ((blk.index(x)<h)!=(blk.index(y)<h))): add(x,y)
        for _ in range(rnd.randint(1,4)): add(rnd.randrange(a),rnd.randrange(a,n))
    elif t==3: # dense core with pendant paths / subdivided ears
        c=rnd.randint(3,n-2); p=rnd.uniform(0.5,1.0); bipb=rnd.random()<0.5; h=c//2
        for x in range(c):
            for y in range(x+1,c):
                if rnd.random()<p and (not bipb or ((x<h)!=(y<h))): add(x,y)
        for z in range(c,n):
            add(z,rnd.randrange(z))
            if rnd.random()<0.6: add(z,rnd.randrange(z))
    elif t==4: # complete multipartite-ish minus few edges
        k=rnd.randint(2,4); part=[rnd.randrange(k) for _ in range(n)]
        for j in range(n):
            for i in range(j):
                if part[i]!=part[j] and rnd.random()<0.92: add(i,j)
    else: # subdivision of a small dense graph
        c=rnd.randint(3,6); c=min(c,n-1); edges=[(i,j) for j in range(c) for i in range(j) if rnd.random()<0.8]
        nxt=c
        for (i,j) in edges:
            k=rnd.choice([0,0,1,1,2]) 
            if nxt+k>n: k=0
            chain=[i]+list(range(nxt,nxt+k))+[j]; nxt+=k
            for x,y in zip(chain,chain[1:]): add(x,y)
        n=max(nxt,c)
    return n,E
out=0
while out<count:
    n,E=gen()
    if n>=2 and conn(n,E): print(g6(n,E)); out+=1
