import sys, itertools, subprocess
GENG='<repo>/pipeline/attempts/wowii40/code/geng'
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63
        bits+=[(v>>k)&1 for k in range(5,-1,-1)]
    E=[];i=0
    for j in range(1,n):
        for a in range(j):
            if bits[i]: E.append((a,j))
            i+=1
    return n,E
def acyclic(n,E,keep):
    p=list(range(n))
    def f(x):
        while p[x]!=x:
            p[x]=p[p[x]]; x=p[x]
        return x
    for a,b in E:
        if (keep>>a)&1 and (keep>>b)&1:
            ra,rb=f(a),f(b)
            if ra==rb: return False
            p[ra]=rb
    return True
def best(n,E,T):
    # max edges linear forest with deg(t)=2 for t in T ; return -1 if infeasible
    m=len(E); res=[-1]
    deg=[0]*n; p=list(range(n))
    rem=[0]*n
    for a,b in E: rem[a]+=1; rem[b]+=1
    def find(par,x):
        while par[x]!=x: x=par[x]
        return x
    def rec(i,cnt,par):
        if cnt+(m-i)<=res[0]: return
        if i==m:
            if all(deg[t]==2 for t in T): res[0]=max(res[0],cnt)
            return
        a,b=E[i]
        rem[a]-=1; rem[b]-=1
        if deg[a]<2 and deg[b]<2 and not (a in T and b in T):
            ra,rb=find(par,a),find(par,b)
            if ra!=rb:
                q=par[:]; q[ra]=rb
                deg[a]+=1;deg[b]+=1
                rec(i+1,cnt+1,q)
                deg[a]-=1;deg[b]-=1
        if all(deg[t]+rem[t]>=2 for t in (a,b) if t in T):
            rec(i+1,cnt,par)
        rem[a]+=1; rem[b]+=1
    rec(0,0,p)
    return res[0]
for n in range(4,int(sys.argv[1])+1):
    out=subprocess.run([GENG,'-cbq',str(n)],capture_output=True,text=True).stdout.split()
    tot=0; failsome=0; failevery=0; conjfail=0; ex=[]
    for g in out:
        _,E=dec(g)
        full=(1<<n)-1
        tau=None
        for k in range(0,n):
            Ts=[T for T in itertools.combinations(range(n),k) if acyclic(n,E,full&~sum(1<<t for t in T))]
            if Ts: tau=k;break
        if tau==0: continue
        tot+=1
        ell=best(n,E,())
        if ell<2*tau+1: conjfail+=1
        oks=[best(n,E,set(T))>=2*tau+1 for T in Ts]
        if not any(oks): failsome+=1; ex.append(g)
        if not all(oks): failevery+=1
    print(n,'graphs tau>=1:',tot,'conj fail',conjfail,'no T works:',failsome,'some T fails:',failevery,ex[:5],flush=True)
