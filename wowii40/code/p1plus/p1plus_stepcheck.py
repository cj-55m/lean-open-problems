# Machine check of Lemma STEP (exact criterion for a commit move to preserve HP+), against the direct definition.
import random,itertools
import p1plus_diag as d
def counted(a,S,par):
    rem=a-S
    return len(rem)<=1 or (len(rem)==2 and par.get(min(rem))==max(rem))
def criterion(sets,par,B,t0,x,y):
    U=set(par); D={x,y}&U; ex=par.get(x,x); ey=par.get(y,y); P={ex,ey}; dd=len(D)
    rest=sorted(B-D)
    for r in range(len(rest)+1):
        for S0 in itertools.combinations(rest,r):
            S=set(S0)|D; u=len(S&U); e=len(S&({x,y}-U))
            c=sum(counted(a,S,par) for a in sets); sigma=len(S)-u//2-c
            tw=sum(1 for i,a in enumerate(sets) if i!=t0 and a-S==P)
            delta=dd+(u-dd+e)//2-u//2
            if tw+delta>sigma+(1 if counted(sets[t0],S,par) else 0): return False
    return True
random.seed(5); nstate=0; nmoves=0; mism=0; ngood=0
while nstate<4000:
    nb=random.randint(4,7); k=random.randint(1,4); B=set(range(nb))
    perm=list(range(nb)); random.shuffle(perm); par={}
    for i in range(random.randint(0,nb//2)): a,b=perm[2*i],perm[2*i+1]; par[a]=b; par[b]=a
    p=random.uniform(0.35,0.8); sets=[{b for b in B if random.random()<p} for _ in range(k)]
    if d.hplus(sets,par,B) is not None: continue
    nstate+=1
    for t,a in enumerate(sets):
        for x,y in itertools.combinations(sorted(a),2):
            if par.get(x)==y: continue
            ns,np_,na=d.move(sets,par,B,t,x,y); direct=d.hplus(ns,np_,na) is None
            crit=criterion(sets,par,B,t,x,y); nmoves+=1; ngood+=direct
            if direct!=crit: mism+=1; print("MISMATCH",sets,par,t,x,y,direct,crit)
print("HP+ states",nstate,"moves",nmoves,"good",ngood,"mismatches",mism)
