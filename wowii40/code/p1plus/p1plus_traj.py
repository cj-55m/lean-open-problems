# Does the M-empty HP family (ancestor of the dead end of Theorem DE) admit SOME complete trajectory of HP+-preserving commit moves?
import sys,itertools
import p1plus_diag as d
sys.setrecursionlimit(10000)
def run(sets,par,B):
    memo={}; stats={'states':0,'dead':0}
    def key(sets,par): return (tuple(sorted(tuple(sorted(a)) for a in sets)),tuple(sorted(par.items())))
    def rec(sets,par,alive):
        if not sets: return []
        k=key(sets,par)
        if k in memo: return memo[k]
        stats['states']+=1; res=None; anygood=False
        for t,a in enumerate(sets):
            for x,y in itertools.combinations(sorted(a),2):
                if par.get(x)==y: continue
                ns,np_,na=d.move(sets,par,alive,t,x,y)
                if d.hplus(ns,np_,na) is None:
                    anygood=True; r=rec(ns,np_,na)
                    if r is not None: res=[(sorted(a),x,y)]+r; break
            if res is not None: break
        if not anygood: stats['dead']+=1
        memo[k]=res; return res
    return rec(sets,par,B),stats
B=set(range(8))
fam=[{2,7},{1,4,5,7},{1,3,4,6},{1,2,4,5},set(B),set(B),set(B)]
print("HP:",d.hplus(fam,{},B) is None); r,st=run(fam,{},B); print("complete good trajectory:",r); print(st)
