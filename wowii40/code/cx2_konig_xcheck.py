# independent cross-check of cx2_konig (failA / failB counts per graph) on all connected graphs with n vertices; brute force over edge subsets
import sys, itertools, subprocess
sys.path.insert(0,'.')
GENG='./geng'
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>k)&1 for k in range(5,-1,-1)]
    E=[];i=0
    for j in range(1,n):
        for a in range(j):
            if bits[i]: E.append((a,j))
            i+=1
    return n,E
def acyc(n,E,keep):
    p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in E:
        if a in keep and b in keep:
            ra,rb=f(a),f(b)
            if ra==rb: return False
            p[ra]=rb
    return True
def bip(n,E,keep):
    col={}
    for s in keep:
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            v=st.pop()
            for a,b in E:
                for x,y in ((a,b),(b,a)):
                    if x==v and y in keep:
                        if y not in col: col[y]=1-col[v]; st.append(y)
                        elif col[y]==col[v]: return False
    return True
def best(n,E,T,allowTT):
    res=-1
    EE=[e for e in E if allowTT or not (e[0] in T and e[1] in T)]
    def rec(i,deg,comp,cnt):
        nonlocal res
        if i==len(EE):
            if all(deg[t]==2 for t in T): res=max(res,cnt)
            return
        a,b=EE[i]
        if deg[a]<2 and deg[b]<2 and comp[a]!=comp[b]:
            d2=deg[:]; d2[a]+=1; d2[b]+=1; ca,cb=comp[a],comp[b]; c2=[ca if x==cb else x for x in comp]
            rec(i+1,d2,c2,cnt+1)
        rec(i+1,deg,comp,cnt)
    rec(0,[0]*n,list(range(n)),0)
    return res
n=int(sys.argv[1])
out=subprocess.run([GENG,'-cq',str(n)],capture_output=True,text=True).stdout.split()
for g in out:
    _,E=dec(g); V=set(range(n))
    f=max(k for k in range(n+1) for K in itertools.combinations(range(n),k) if acyc(n,E,set(K)))
    b=max(k for k in range(n+1) for K in itertools.combinations(range(n),k) if bip(n,E,set(K)))
    tau=n-f; oct_=n-b
    if tau==0: continue
    need=2*tau-oct_+1; Ts=[set(T) for T in itertools.combinations(range(n),tau) if acyc(n,E,V-set(T))]
    fa=sum(1 for T in Ts if best(n,E,T,False)<need); fb=sum(1 for T in Ts if best(n,E,T,True)<need) if oct_>0 else 0
    print(g,len(Ts),fa,fb)
