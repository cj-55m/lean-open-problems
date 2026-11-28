import sys
from ref import *
for r in (4,5,6):
    # vertices: s1,s2,x1,x2,c1..cr,y1,y2,y3
    names=['s1','s2','x1','x2']+['c%d'%i for i in range(1,r+1)]+['y1','y2','y3']; ix={v:i for i,v in enumerate(names)}; n=len(names); adj=[0]*n
    def E(a,b):
        adj[ix[a]]|=1<<ix[b]; adj[ix[b]]|=1<<ix[a]
    for x in ('x1','x2'):
        for s in ('s1','s2'): E(x,s)
    for i in range(1,r+1):
        for j in range(i+1,r+1): E('c%d'%i,'c%d'%j)
    for i in (1,2,3): E('y%d'%i,'c%d'%i)
    for s in ('s1','s2'):
        for i in (1,2,3): E(s,'y%d'%i)
        for i in range(4,r+1): E(s,'c%d'%i)
    f=fmax(n,adj); b=bmax(n,adj); p=pcov(n,adj)
    print("r",r,"n",n,"f",f,"b",b,"p",p,"scat",scat(n,adj),"2conn",twoconn(n,adj),"slack",2*f-b-p-1,flush=True)
