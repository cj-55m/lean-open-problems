# nb_gluecx.py -- R3: build the cut-vertex gluing of two rooted (G,M,v) instances and verify BM failure with nb_lm (and independent brute force).
import subprocess, itertools, sys
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        x=ord(c)-63; bits+=[(x>>(5-i))&1 for i in range(6)]
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def enc(n,E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(1 if (i,j) in S else 0)
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
def pms(verts,E):
    verts=sorted(verts)
    if not verts: yield []; return
    a=verts[0]
    for (x,y) in E:
        if x==a and y in verts:
            for r in pms([u for u in verts if u not in (a,y)],E): yield [(a,y)]+r
def run(lines):
    out=subprocess.run(['./nb_lm'],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout.strip().split('\n'); return out
def types(g6,v,mask):
    n,E=dec(g6); verts=[i for i in range(n) if mask>>i&1]; res=[]
    for M in pms(verts,E):
        ms=','.join('%d-%d'%e for e in M); o=run(['%s %s %d'%(g6,ms,v)])[0]; res.append((M,o))
    return res
if __name__=='__main__':
    A=types('G?rff_',0,0xe7); B=types('I?BFFbw}?',0,0x38e)
    for M,o in A: print('Q3-side',M,o)
    for M,o in B: print('n10-side',M,o)
    # ---- glue
    def glue(g1,M1,g2,M2):   # both rooted at vertex 0
        n1,E1=dec(g1); n2,E2=dec(g2); sh=lambda i: 0 if i==0 else n1-1+i
        E=E1+[(sh(a),sh(b)) for a,b in E2]; M=M1+[(sh(a),sh(b)) for a,b in M2]; return n1+n2-1,E,M
    def lM_py(n,E,M):       # independent: DP over items (M-edges as 2-port items, other vertices as 1-port items)
        adj=[set() for _ in range(n)]
        for a,b in E: adj[a].add(b); adj[b].add(a)
        mate={}; 
        for a,b in M: mate[a]=b; mate[b]=a
        items=[]; item_of={}
        for a,b in M: item_of[a]=item_of[b]=len(items); items.append((a,b))
        for u in range(n):
            if u not in mate: item_of[u]=len(items); items.append((u,))
        k=len(items); INF=10**9; full=(1<<k)-1
        # best[S][end] = min #paths covering items S, current path ends at vertex 'end'
        best=[dict() for _ in range(1<<k)]; closed=[INF]*(1<<k); closed[0]=0
        for S in range(1<<k):
            if S: closed[S]=min(best[S].values()) if best[S] else INF
            if closed[S]>=INF: continue
            for it in range(k):
                if S>>it&1: continue
                S2=S|1<<it; ports=items[it]
                for enter in ports:
                    ext=mate.get(enter,enter)   # leave through the other port
                    c=closed[S]+1
                    if best[S2].get(ext,INF)>c: best[S2][ext]=c
                    for e,cv in best[S].items():
                        if enter in adj[e] and best[S2].get(ext,INF)>cv: best[S2][ext]=cv
        return n-closed[full]
    def contract(n,E,M):
        rep=list(range(n))
        for a,b in M: rep[b]=a
        keep=sorted(set(rep)); idx={v:i for i,v in enumerate(keep)}
        E2=set()
        for a,b in E:
            x,y=idx[rep[a]],idx[rep[b]]
            if x!=y: E2.add((min(x,y),max(x,y)))
        return len(keep),sorted(E2)
    Q=('G?rff_',[(0,6),(1,7),(2,5)]); U=('I?BFFbw}?',[(1,8),(2,9),(3,7)])
    for name,(P1,P2) in {'S+U':(Q,U),'U+U':(U,U)}.items():
        n,E,M=glue(P1[0],P1[1],P2[0],P2[1]); g6=enc(n,E); ms=','.join('%d-%d'%e for e in M)
        print(name,'g6=',g6,'M=',ms); print('  C++  :',run(['%s %s'%(g6,ms)])[0]); print('  indep python l_M =',lM_py(n,E,M))
        nc,Ec=contract(n,E,M); gc=enc(nc,Ec); print('  G/M g6=',gc, run(['%s -'%gc])[0])
        open('nb_bm_counterexample_%s.txt'%name.replace('+',''),'w').write('%s %s\n'%(g6,ms))
