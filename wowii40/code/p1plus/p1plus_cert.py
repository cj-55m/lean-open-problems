# Prints a hand-checkable certificate that a state is an HP+ dead end: for EVERY admissible move a set S' violating HP+ afterwards.
import sys,itertools,re
import p1plus_diag as d
def fmt(s): return "{"+",".join(map(str,sorted(s)))+"}"
sets=[set(int(ch,16) for ch in s) for s in sys.argv[1].split(',')]
par={}
for p in (sys.argv[2].split(',') if len(sys.argv)>2 and sys.argv[2] else []):
    a,b=int(p[0],16),int(p[1],16); par[a]=b; par[b]=a
B=set().union(*sets)|set(par)
print("state: sets",", ".join("t%d=%s"%(i+1,fmt(a)) for i,a in enumerate(sets)),"; M =",sorted((a,b) for a,b in par.items() if a<b))
print("HP+ holds:",d.hplus(sets,par,B) is None,"; number of solutions:",len(d.solutions(sets,par,B)),"; one solution:",d.solutions(sets,par,B)[:1])
n=0;bad=0
for t,a in enumerate(sets):
    for x,y in itertools.combinations(sorted(a),2):
        if par.get(x)==y: continue
        n+=1; ns,np_,na=d.move(sets,par,B,t,x,y); v=d.hplus(ns,np_,na)
        if v is None: print("  GOOD move t%d: %d-%d"%(t+1,x,y)); continue
        bad+=1
        print("  t%d: %d-%d -> sets %s, M'=%s : S'=%s counts %d > %d"%(t+1,x,y," ".join(fmt(b) for b in ns),sorted((p,q) for p,q in np_.items() if p<q),fmt(v[0]),len(v[1]),v[2]))
print("admissible moves:",n,"violating:",bad)
if len(sys.argv)>3:
    k=len(par)//2; fam=sets+[set(B) for _ in range(k)]
    print("ancestor family = sets + %d copies of B=%s : HP holds: %s"%(k,fmt(B),d.hplus(fam,{},B) is None))
    cur={}; pairs=sorted((a,b) for a,b in par.items() if a<b)
    for j,(a,b) in enumerate(pairs):
        cur[a]=b; cur[b]=a; rest=sets+[set(B) for _ in range(k-j-1)]
        print("   after committing a copy of B to %d-%d: HP+ holds: %s"%(a,b,d.hplus(rest,cur,B) is None))
