# Test of the "one-sided forest" claim for bipartite G=(X,Y): is max over sides S in {X,Y} of
#   |S| + max{|Z| : Z subset of other side, G[S u Z] acyclic}   >= ceil((n+p+1)/2) ?
# Counterexample: two K_{2,4} glued "oppositely" (small side of one in X, small side of other in Y).
import itertools, subprocess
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
def acyclic(V,E):
    par={v:v for v in V}
    def fd(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for a,b in E:
        if a in par and b in par:
            ra,rb=fd(a),fd(b)
            if ra==rb: return False
            par[ra]=rb
    return True
def onesided(n,E,X,Y):
    best=0
    for S,O in ((X,Y),(Y,X)):
        for r in range(len(O),-1,-1):
            if any(acyclic(set(S)|set(Z),E) for Z in itertools.combinations(O,r)):
                best=max(best,len(S)+r); break
    return best
def twoK(s,t,extra):
    # first K_{s,t}: small side A=0..s-1 (in X), leaves s..s+t-1 (in Y)
    # second K_{s,t}: small side B (in Y), leaves (in X)
    A=list(range(s)); LA=list(range(s,s+t)); B=list(range(s+t,2*s+t)); LB=list(range(2*s+t,2*s+2*t))
    E={(a,l) for a in A for l in LA}|{(b,l) for b in B for l in LB}
    E|={(A[i],B[i]) for i in range(extra)}
    return 2*s+2*t,E,A+LB,B+LA
for (s,t,extra) in [(2,4,1),(2,4,2),(2,5,2),(3,5,3),(3,6,3)]:
    n,E,X,Y=twoK(s,t,extra)
    out=subprocess.run(['./cx_big','1'],input=g6(n,E)+'\n',capture_output=True,text=True).stdout.split()
    d=dict(x.split('=') for x in out[1:]); f=int(d['f']); p=int(d['p'])
    print('twoK(%d,%d,bridges=%d)'%(s,t,extra),g6(n,E),'n',n,'f',f,'p',p,'slack',d['slack'],'2c',d['2c'],'scat',d['scat'],'| need',(n+p+2)//2,'one-sided max',onesided(n,E,X,Y))
