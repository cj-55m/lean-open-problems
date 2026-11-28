# reads descent2 PGTSC lines (adj=hex,...) ; prints counts of graphs with / without a Lemma-S configuration
# (adjacent degree-2 vertices x,y whose other neighbours a,b are distinct and non-adjacent), split by B1 flag.
import sys, collections
cnt=collections.Counter(); free=[]
seen=set()
for line in sys.stdin:
    if 'adj=' not in line: continue
    key=line.split('adj=')[1].strip()
    if key in seen: continue
    seen.add(key)
    a=[int(t,16) for t in key.split(',')]; n=len(a)
    N=[[j for j in range(n) if (a[i]>>j)&1] for i in range(n)]
    cfg=False; c4=False
    for x in range(n):
        if len(N[x])!=2: continue
        for y in N[x]:
            if len(N[y])!=2: continue
            aa=[t for t in N[x] if t!=y][0]; bb=[t for t in N[y] if t!=x][0]
            if aa!=bb and bb not in N[aa]: cfg=True
            elif aa!=bb: c4=True
    b1='B1=1' in line
    cnt[(b1,cfg)]+=1
    if not cfg: free.append(line.strip())
print({f'B1={int(k[0])},Sconfig={int(k[1])}':v for k,v in cnt.items()})
for l in free[:20]: print('SFREE',l)
