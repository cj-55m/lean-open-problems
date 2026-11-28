# Referee 1: exhaustive test of Lemma HPF, Lemma N, D3, HL3 (all matchings) on connected bipartite graphs (stdin graph6)
import sys, itertools
MAXM=int(sys.argv[1]) if len(sys.argv)>1 else 8
from ref import g6, is_forest
def pc(x): return bin(x).count('1')
tot=0; hpf=0; ln=0; hl3=0; d3=0; fails=0
for line in sys.stdin:
    s=line.strip()
    if not s: continue
    n,adj=g6(s); full=(1<<n)-1
    # bipartition
    col=[-1]*n; col[0]=0; st=[0]
    while st:
        x=st.pop()
        for y in range(n):
            if adj[x]>>y&1 and col[y]<0: col[y]=1-col[x]; st.append(y)
    forest=[is_forest(n,adj,m) for m in range(1<<n)]
    f=max(pc(m) for m in range(1<<n) if forest[m]); tau=n-f
    if tau==0: continue
    edges=[(a,b) for a in range(n) for b in range(a+1,n) if adj[a]>>b&1]
    # all matchings
    matchings=[]
    def rec(i,used,cur):
        if i==len(edges): matchings.append(list(cur)); return
        rec(i+1,used,cur)
        a,b=edges[i]
        if not (used>>a&1) and not (used>>b&1): cur.append((a,b)); rec(i+1,used|1<<a|1<<b,cur); cur.pop()
    rec(0,0,[])
    for T in range(1<<n):
        if pc(T)!=tau or not forest[full^T]: continue
        tot+=1; F=full^T
        for side in (0,1):
            Ts=[t for t in range(n) if T>>t&1 and col[t]==side]
            # D3: T_side is a minimum FVS of G - T_other
            other=sum(1<<t for t in range(n) if T>>t&1 and col[t]!=side); rest=full^other
            mn=min(pc(R) for R in range(1<<n) if R&~rest==0 and forest[rest^R]); d3+=1
            if mn!=len(Ts): fails+=1; print("D3 FAIL",s,T)
            Fs=[v for v in range(n) if F>>v&1]
            # HPF: all S subset V(F)
            for k in range(1<<len(Fs)):
                Sm=sum(1<<Fs[i] for i in range(len(Fs)) if k>>i&1)
                c=sum(1 for t in Ts if pc(adj[t]&F&~Sm)<=1); hpf+=1
                if c>pc(Sm): fails+=1; print("HPF FAIL",s,T,Sm)
            # Lemma N
            for k in range(1,1<<len(Ts)):
                nb=0
                for i in range(len(Ts)):
                    if k>>i&1: nb|=adj[Ts[i]]&F
                ln+=1
                if pc(nb)<pc(k)+1: fails+=1; print("N FAIL",s,T,k)
        # HL3: for every matching M, Hall in E(T,F)\M per side
        if n<=MAXM:
            for M in matchings:
                mate={}
                for a,b in M: mate[a]=b; mate[b]=a
                for side in (0,1):
                    Ts=[t for t in range(n) if T>>t&1 and col[t]==side]
                    nbr=[adj[t]&F&~((1<<mate[t]) if t in mate else 0) for t in Ts]
                    for k in range(1,1<<len(Ts)):
                        w=0
                        for i in range(len(Ts)):
                            if k>>i&1: w|=nbr[i]
                        hl3+=1
                        if pc(w)<pc(k): fails+=1; print("HL3 FAIL",s,T,M)
print("REFHPF (G,T)=%d HPF-instances=%d N-instances=%d D3=%d HL3-Hall-instances=%d fails=%d"%(tot,hpf,ln,d3,hl3,fails))
