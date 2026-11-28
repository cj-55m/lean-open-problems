# For HP+ dead-end states: smallest j such that some sequence of j commit moves leads again to an HP+ state (j = k always works if solvable).
import sys,itertools,re
import p1plus_diag as d
def parse(line):
    parts=line.split(); sets=[set(int(ch,16) for ch in p.strip('{}')) for p in parts if p.startswith('{')]
    par={}
    for a,b in re.findall(r'\(([0-9a-f]) ([0-9a-f])\)',line): par[int(a,16)]=int(b,16); par[int(b,16)]=int(a,16)
    return sets,par
def minj(sets,par,alive,depth,limit):
    # returns True if within `limit` further moves an HP+ state is reached
    if limit==0: return False
    for t,a in enumerate(sets):
        for x,y in itertools.combinations(sorted(a),2):
            if par.get(x)==y: continue
            ns,np_,na=d.move(sets,par,alive,t,x,y)
            if any(len(b)<2 for b in ns): continue
            if d.hplus(ns,np_,na) is None: return True
            if limit>1 and minj(ns,np_,na,depth+1,limit-1): return True
    return False
hist={}
for fn in sys.argv[1:]:
  for line in open(fn):
    if not line.startswith('NOMOVE'): continue
    sets,par=parse(line); B=set().union(*sets)|set(par)
    j=None
    for lim in range(1,len(sets)+1):
        if minj(sets,par,B,0,lim): j=lim;break
    hist[(len(sets),j)]=hist.get((len(sets),j),0)+1
    if j is None or j>=3: print("j=%s:"%j,line.strip())
print("histogram (k, min j):",sorted(hist.items(),key=str))
