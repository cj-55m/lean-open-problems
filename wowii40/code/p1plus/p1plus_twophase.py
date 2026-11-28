# Two-phase scheme test: v free (kept in the sets), moves avoid v and keep HP+; a "closing move" (t0,v,y) deletes v from all other sets
# and needs HP+ for the resulting state (v dead end); afterwards ordinary HP+-good moves. Is there a complete trajectory?
import sys,itertools,functools
sys.setrecursionlimit(10000)
def hplus(sets,par,alive):
    al=sorted(alive); U=set(a for a in al if a in par); n=len(al)
    for mask in range(1<<n):
        S={al[i] for i in range(n) if mask>>i&1}
        rhs=len(S)-len(S&U)//2; c=0
        for a in sets:
            rem=a-S
            if len(rem)<=1 or (len(rem)==2 and par.get(min(rem))==max(rem)):
                c+=1
                if c>rhs: return False
    return True
def move(sets,par,alive,t,x,y):
    par=dict(par); alive=set(alive); ex,ey=x,y
    if x in par: ex=par[x]; del par[x]; alive.discard(x)
    if y in par: ey=par[y]; del par[y]; alive.discard(y)
    par[ex]=ey; par[ey]=ex
    return [a&alive for i,a in enumerate(sets) if i!=t],par,alive
def key(sets,par,alive,vfree): return (tuple(sorted(tuple(sorted(a)) for a in sets)),tuple(sorted(par.items())),vfree)
def run(sets,v):
    memo={}
    def rec(sets,par,alive,vfree):
        if not sets: return []
        k=key(sets,par,alive,vfree)
        if k in memo: return memo[k]
        res=None
        for t,a in enumerate(sets):
            for x,y in itertools.combinations(sorted(a),2):
                if par.get(x)==y: continue
                if vfree and v in (x,y):
                    ns,np_,na=move(sets,par,alive,t,x,y)
                    ns=[b-{v} for b in ns]
                    if hplus(ns,np_,na):
                        r=rec(ns,np_,na,False)
                        if r is not None: res=[('close',t,x,y)]+r; break
                else:
                    ns,np_,na=move(sets,par,alive,t,x,y)
                    if hplus(ns,np_,na):
                        r=rec(ns,np_,na,vfree)
                        if r is not None: res=[(t,x,y)]+r; break
            if res is not None: break
        memo[k]=res; return res
    alive=set().union(*sets)
    return rec(sets,{},alive,True),len(memo)
if __name__=="__main__":
    for line in open(sys.argv[1]):
        if not line.startswith("NOMOVE"): continue
        parts=line.split(); sets=[set(int(ch,16) for ch in p.strip('{}')) for p in parts if p.startswith('{')]
        m=line.split('M=(')[1]; v=int(m.split()[0],16)
        r,nm=run(sets,v); print(line.strip()[8:], "v=%d"%v, "TWO-PHASE trajectory:",r, "memo",nm); sys.stdout.flush()
