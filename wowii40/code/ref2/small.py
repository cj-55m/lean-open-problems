import itertools,sys
def g6(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>(5-i))&1 for i in range(6)]
    E=set();k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.add((i,j))
            k+=1
    return n,E
def forest(n,E,S):
    S=set(S); par={v:v for v in S}
    def fd(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for (i,j) in E:
        if i in S and j in S:
            a,b=fd(i),fd(j)
            if a==b: return False
            par[a]=b
    return True
# R1
n,E=g6('I??FF?^Fo'); print(sorted(E))
X={0,1,2,8,9};Y={3,4,5,6,7}
best=0
for side,oth in ((X,Y),(Y,X)):
    for r in range(len(oth)+1):
        for T in itertools.combinations(oth,r):
            if forest(n,E,side|set(T)): best=max(best,len(side)+r)
print('R1 best one-sided forest',best,'need 7; f>=8 witness',forest(n,E,{0,1,2,3,4,5,6,8}))
n,E=g6('IgEgLC@?G'); print(sorted(E)); print('R2 majority union is forest?',forest(n,E,{0,2,3,5,7,9}), 'alt forest ok', forest(n,E,{0,1,2,3,4,6,9}))
n,E=g6('Q?ABAaoq??????@?_AO_WAB??@w'); print(sorted(E))
hp=[2,6,1,7,3,8,0,5,13,12,14,9,4,16,10,15,11]; print('ham path of G-w valid',all((min(a,b),max(a,b)) in E for a,b in zip(hp,hp[1:])), len(set(hp)))
n,E=g6('Q?ABAaoq?????????_W?eCB?GK?'); print(sorted(E))
