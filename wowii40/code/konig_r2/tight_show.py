import sys, itertools
exec(open('dec.py').read().split("for g in sys.argv")[0])
g=sys.argv[1]; T=set(int(x) for x in sys.argv[2].split(',')); U=set(int(x) for x in sys.argv[3].split(',')) if sys.argv[3] else set()
n,E=dec(g)
def acyc(keep):
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in E:
        if a in keep and b in keep:
            ra,rb=f(a),f(b)
            if ra==rb: return False
            p[ra]=rb
    return True
tau=len(T)
for k in range(1,n):
    for R in itertools.combinations(range(n),k):
        if acyc(set(range(n))-set(R)):
            d=len(set(R)&U)-2*(k-tau)-1
            if d>=0: print('R',R,'d',d)
