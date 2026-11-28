import itertools,sys
def hplus(sets,par,alive):
    """return None if HP+ holds else (S, counted, rhs)"""
    al=sorted(alive); U={a for a in al if a in par}
    best=None
    for r in range(len(al)+1):
        for S in itertools.combinations(al,r):
            S=set(S); c=[]
            for i,a in enumerate(sets):
                rem=a-S
                if len(rem)<=1 or (len(rem)==2 and par.get(min(rem))==max(rem)): c.append(i)
            rhs=len(S)-len(S&U)//2
            if len(c)>rhs: return (sorted(S),c,rhs)
    return None
def tight(sets,par,alive):
    al=sorted(alive); U={a for a in al if a in par}; out=[]
    for r in range(1,len(al)+1):
        for S in itertools.combinations(al,r):
            S=set(S); c=[]
            for i,a in enumerate(sets):
                rem=a-S
                if len(rem)<=1 or (len(rem)==2 and par.get(min(rem))==max(rem)): c.append(i)
            if len(c)==len(S)-len(S&U)//2: out.append((sorted(S),c))
    return out
def move(sets,par,alive,t,x,y):
    par=dict(par); alive=set(alive); ex,ey=x,y
    if x in par: ex=par[x]; del par[x]; alive.discard(x)
    if y in par: ey=par[y]; del par[y]; alive.discard(y)
    par[ex]=ey; par[ey]=ex
    ns=[a&alive for i,a in enumerate(sets) if i!=t]
    return ns,par,alive
def solutions(sets,par,alive):
    res=[]
    def rec(i,deg,comp,ch):
        if i==len(sets): res.append(list(ch)); return
        for x,y in itertools.combinations(sorted(sets[i]),2):
            if deg[x]<2 and deg[y]<2 and comp[x]!=comp[y]:
                d2=dict(deg); d2[x]+=1; d2[y]+=1; c2={z:(comp[x] if comp[z]==comp[y] else comp[z]) for z in comp}
                ch.append((x,y)); rec(i+1,d2,c2,ch); ch.pop()
    deg={a:(1 if a in par else 0) for a in alive}; comp={a:(min(a,par[a]) if a in par else a) for a in alive}
    rec(0,deg,comp,[]); return res
if __name__=="__main__":
    sets=[set(int(ch,16) for ch in s) for s in sys.argv[1].split(',')]
    par={}
    for p in (sys.argv[2].split(',') if len(sys.argv)>2 and sys.argv[2] else []):
        a,b=int(p[0],16),int(p[1],16); par[a]=b; par[b]=a
    alive=set().union(*sets)|set(par)
    print("HP+ violation:",hplus(sets,par,alive))
    tl=tight(sets,par,alive); print(len(tl),"tight sets; minimal ones:")
    mins=[s for s in tl if not any(set(o[0])<set(s[0]) for o in tl)]
    for s in mins: print("  ",s)
    sols=solutions(sets,par,alive); print(len(sols),"solutions")
    seen={}
    for sol in sols:
        for t,(x,y) in enumerate(sol):
            if (t,x,y) in seen: continue
            ns,np_,na=move(sets,par,alive,t,x,y); seen[(t,x,y)]=hplus(ns,np_,na)
    for kx,v in sorted(seen.items()): print(" move t%d %s: violation S,counted(idx in reduced family),rhs ="%(kx[0],kx[1:]),v)
