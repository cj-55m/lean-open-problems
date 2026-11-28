# For NOMOVE states (HP+ holds, solvable, no HP+-preserving move): is the state reachable from an M-empty HP family by HP+-preserving moves?
# Sufficient test: lift every pair (a,a') to a full set B (HP and HP+ are monotone under enlarging sets), in every order.
import sys,itertools
import p1plus_diag as d
def parse(line):
    parts=line.split(); sets=[set(int(ch,16) for ch in p.strip('{}')) for p in parts if p.startswith('{')]
    par={}; ms=line.split('M=')[1].replace(')(',') (').split(') (')
    import re
    for a,b in re.findall(r'\(([0-9a-f]) ([0-9a-f])\)',line): par[int(a,16)]=int(b,16); par[int(b,16)]=int(a,16)
    return sets,par
for fn in sys.argv[1:]:
  for line in open(fn):
    if not line.startswith('NOMOVE'): continue
    sets,par=parse(line); B=set().union(*sets)|set(par); pairs=sorted((a,b) for a,b in par.items() if a<b)
    full=sets+[set(B) for _ in pairs]
    hp=d.hplus(full,{},B) is None
    reach=False
    if hp:
        for order in itertools.permutations(range(len(pairs))):
            ok=True; cur=dict(); 
            for j,i in enumerate(order):
                a,b=pairs[i]; cur[a]=b; cur[b]=a
                rest=sets+[set(B) for _ in range(len(pairs)-j-1)]
                if d.hplus(rest,cur,B) is not None: ok=False;break
            if ok: reach=True;break
    print(line.strip().split(':',1)[1] if ':' in line else line.strip(),"| lifted family HP:",hp,"| reachable via HP+ moves:",reach)
