# structured families -> graph6 + label lines (n<=25)
import itertools, sys
def g6(n,E):
    bits=[]
    for j in range(1,n):
        for i in range(j):
            bits.append(1 if (i,j) in E or (j,i) in E else 0)
    while len(bits)%6: bits.append(0)
    s=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for t in bits[k:k+6]: v=v*2+t
        s+=chr(v+63)
    return s
out=[]
def emit(name,n,E):
    E={(min(a,b),max(a,b)) for a,b in E if a!=b}
    if 2<=n<=MAXN: out.append((g6(n,E),name))
MAXN=int(sys.argv[1]) if len(sys.argv)>1 else 22
def cart(n1,E1,n2,E2):
    E=set()
    for a in range(n1):
        for (u,v) in E2: E.add((a*n2+u,a*n2+v))
    for b in range(n2):
        for (u,v) in E1: E.add((u*n2+b,v*n2+b))
    return n1*n2,E
def tensor(n1,E1,n2,E2):
    E=set()
    for (a,b) in E1:
        for (u,v) in E2: E.add((a*n2+u,b*n2+v)); E.add((a*n2+v,b*n2+u))
    return n1*n2,E
def strong(n1,E1,n2,E2):
    n,E=cart(n1,E1,n2,E2); _,T=tensor(n1,E1,n2,E2); return n,E|T
def lex(n1,E1,n2,E2):
    E=set()
    for a in range(n1):
        for (u,v) in E2: E.add((a*n2+u,a*n2+v))
    for (a,b) in E1:
        for u in range(n2):
            for v in range(n2): E.add((a*n2+u,b*n2+v))
    return n1*n2,E
def path(n): return n,{(i,i+1) for i in range(n-1)}
def cyc(n): return n,{(i,(i+1)%n) for i in range(n)}
def comp(n): return n,{(i,j) for i in range(n) for j in range(i+1,n)}
def kb(a,b): return a+b,{(i,a+j) for i in range(a) for j in range(b)}
def star(k): return kb(1,k)
def circ(n,S): return n,{(i,(i+s)%n) for i in range(n) for s in S}
def line(n,E):
    E=sorted({(min(a,b),max(a,b)) for a,b in E}); L=set()
    for i in range(len(E)):
        for j in range(i+1,len(E)):
            if set(E[i])&set(E[j]): L.add((i,j))
    return len(E),L
def compl(n,E):
    E={(min(a,b),max(a,b)) for a,b in E}
    return n,{(i,j) for i in range(n) for j in range(i+1,n) if (i,j) not in E}
def subdiv(n,E):
    E=sorted({(min(a,b),max(a,b)) for a,b in E}); F=set()
    for k,(a,b) in enumerate(E): F.add((a,n+k)); F.add((b,n+k))
    return n+len(E),F
def kneser(n,k):
    V=list(itertools.combinations(range(n),k))
    return len(V),{(i,j) for i in range(len(V)) for j in range(i+1,len(V)) if not set(V[i])&set(V[j])}
def johnson(n,k):
    V=list(itertools.combinations(range(n),k))
    return len(V),{(i,j) for i in range(len(V)) for j in range(i+1,len(V)) if len(set(V[i])&set(V[j]))==k-1}
def bipdouble(n,E): return tensor(n,E,*comp(2))
def gp(n,k):
    E=set()
    for i in range(n): E|={(i,(i+1)%n),(i,n+i),(n+i,n+(i+k)%n)}
    return 2*n,E
def hyper(d):
    return 2**d,{(i,i^(1<<k)) for i in range(2**d) for k in range(d)}
def multipart(parts):
    lab=[]; 
    for i,a in enumerate(parts): lab+= [i]*a
    n=len(lab); return n,{(i,j) for i in range(n) for j in range(i+1,n) if lab[i]!=lab[j]}
def blowup(n,E,t,clique=False):  # replace each vertex by t twins
    return lex(n,E,*(comp(t) if clique else (t,set())))
def paley(q):
    sq={(x*x)%q for x in range(1,q)}
    return q,{(i,j) for i in range(q) for j in range(i+1,q) if (j-i)%q in sq}
def incidence(pts,blocks):
    E=set()
    for bi,B in enumerate(blocks):
        for x in B: E.add((x,pts+bi))
    return pts+len(blocks),E
base={}
for k in range(2,9): base['P%d'%k]=path(k)
for k in range(3,12): base['C%d'%k]=cyc(k)
for k in range(2,7): base['K%d'%k]=comp(k)
for a in range(1,6):
    for b in range(a,7): base['K%d,%d'%(a,b)]=kb(a,b)
base['Pet']=kneser(5,2); base['Q3']=hyper(3)
for nm,(n,E) in list(base.items()):
    emit(nm,n,E); emit('L(%s)'%nm,*line(n,E)); emit('co(%s)'%nm,*compl(n,E)); emit('sub(%s)'%nm,*subdiv(n,E)); emit('bd(%s)'%nm,*bipdouble(n,E))
    emit('L(sub(%s))'%nm,*line(*subdiv(n,E)))
    for t in (2,3): emit('blow%d(%s)'%(t,nm),*blowup(n,E,t)); emit('cblow%d(%s)'%(t,nm),*blowup(n,E,t,True))
names=list(base)
for a in names:
    for b in names:
        n1,E1=base[a]; n2,E2=base[b]
        if n1*n2>MAXN: continue
        if a<=b:
            emit('%s[]%s'%(a,b),*cart(n1,E1,n2,E2)); emit('%s x %s'%(a,b),*tensor(n1,E1,n2,E2)); emit('%s strong %s'%(a,b),*strong(n1,E1,n2,E2))
        emit('%s lex %s'%(a,b),*lex(n1,E1,n2,E2))
for d in range(2,5): emit('Q%d'%d,*hyper(d))
for n in range(5,13):
    for k in range(1,n//2+1):
        if 2*n<=MAXN: emit('GP(%d,%d)'%(n,k),*gp(n,k))
for n in range(5,MAXN+1):
    gens=list(range(1,n//2+1))
    for r in range(1,min(4,len(gens))+1):
        for S in itertools.combinations(gens,r): emit('Circ(%d;%s)'%(n,','.join(map(str,S))),*circ(n,S))
for (n,k) in [(5,2),(6,2),(7,2),(6,3),(7,3)]:
    emit('Kn(%d,%d)'%(n,k),*kneser(n,k)); emit('J(%d,%d)'%(n,k),*johnson(n,k)); emit('bd(Kn(%d,%d))'%(n,k),*bipdouble(*kneser(n,k)))
for q in (5,9,13,17):
    if q!=9: emit('Paley%d'%q,*paley(q))
for parts in itertools.chain.from_iterable(itertools.combinations_with_replacement(range(1,7),r) for r in range(2,6)):
    if sum(parts)<=min(MAXN,16): emit('K'+str(parts),*multipart(parts))
fano=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
emit('Heawood',*incidence(7,fano)); emit('coHeawood_bip',*incidence(7,[tuple(set(range(7))-set(B)) for B in fano]))
# PG(2,3) incidence too big(26). biplane (11,5,2) =22
bp=[tuple(sorted((x+i)%11 for x in (1,3,4,5,9))) for i in range(11)]
emit('Biplane11',*incidence(11,bp)); emit('coBiplane11',*incidence(11,[tuple(set(range(11))-set(B)) for B in bp]))
# K_n minus perfect matching bip (crown), Mobius-Kantor etc
for m in range(3,12): emit('Crown%d'%m,2*m,{(i,m+j) for i in range(m) for j in range(m) if i!=j})
# theta graphs / K_{2,t} with subdivided paths, and K_{s,t} edge-subdivisions already via sub()
for t in range(3,7):
    for L in range(1,5):
        n=2+t*L; E=set()
        for i in range(t):
            vs=[0]+[2+i*L+j for j in range(L)]+[1]
            E|={(vs[j],vs[j+1]) for j in range(len(vs)-1)}
        emit('Theta(%d paths len %d)'%(t,L),n,E)
# Petersen variants
n,E=kneser(5,2)
for v in range(1): emit('Pet-v',*(lambda n,E:(n-1,{(a,b) for a,b in E if a<n-1 and b<n-1}))(n,E))
seen=set()
for g,nm in out:
    if g in seen: continue
    seen.add(g); print(g,nm)
