# designs.py (R3): design-based pure families, one per line "k m hexmasks..." with a label after '#'
import itertools, random
out=[]
def emit(name,sets,m=None):
    pts=sorted(set(x for s in sets for x in s),key=str); idx={p:i for i,p in enumerate(pts)}
    m=len(pts); k=len(sets)
    if k>16 or m>20: return
    out.append("%d %d %s # %s"%(k,m,' '.join('%x'%sum(1<<idx[x] for x in s) for s in sets),name))
def cyc(n,D): return [sorted(((d+i)%n) for d in D) for i in range(n)]
def variants(name,blocks,n):
    k=len(blocks)
    emit(name+"+inf", [b+['inf'] for b in blocks])
    emit(name+"+inf+inf2", [b+['inf','inf2'] for b in blocks])
    emit(name+"+privates", [b+[('p',i)] for i,b in enumerate(blocks)])
    emit(name+"+inf+privates", [b+['inf',('p',i)] for i,b in enumerate(blocks)])
    for drop in (1,2,3):
        if k-drop>=2:
            emit(name+"-%dblocks"%drop, blocks[drop:])
            emit(name+"-%dblocks+inf"%drop, [b+['inf'] for b in blocks[drop:]])
    comp=[[x for x in range(n) if x not in b] for b in blocks]
    emit(name+"^c+inf",[b+['inf'] for b in comp]); emit(name+"^c-1block",comp[1:]); emit(name+"^c-2blocks",comp[2:]); emit(name+"^c-1block+inf",[b+['inf'] for b in comp[1:]])
fano=cyc(7,[0,1,3]); variants("Fano",fano,7)
bip=cyc(11,[1,3,4,5,9]); variants("biplane11",bip,11)
pg23=cyc(13,[0,1,3,9]); variants("PG(2,3)",pg23,13)
pal15=cyc(15,[0,1,2,4,5,8,10]); variants("PG(3,2)planes",pal15,15)
def cube(d,closed):
    return [sorted([v^(1<<i) for i in range(d)]+([v] if closed else [])) for v in range(1<<d)]
for d in (3,4):
    for cl in (0,1): variants("Q%d-%s"%(d,"closedN" if cl else "N"),cube(d,cl),1<<d)
# K_{m,m}-like
for m in range(7,15):
    emit("K_{%d,%d}"%(m-1,m), [list(range(m)) for _ in range(m-1)])
    emit("K_{%d,%d}-matching"%(m-1,m), [[x for x in range(m) if x!=i] for i in range(m-1)])
    emit("K_{%d,%d}-2matchings"%(m-1,m), [[x for x in range(m) if x not in (i,(i+1)%m)] for i in range(m-1)])
    emit("chain%d"%(m-1), [list(range(i+2)) for i in range(m-1)])
    emit("intervals3_%d"%m, [[i,(i+1)%m,(i+2)%m] for i in range(m-1)])
    emit("intervals4_%d"%m, [[i,(i+1)%m,(i+2)%m,(i+3)%m] for i in range(m-1)])
    for D in ([0,1,3],[0,1,4],[0,2,5],[0,1,3,7],[0,1,2,5],[0,1,4,6]):
        for drop in (1,2,3):
            emit("circ%d%s-%d"%(m,D,drop), cyc(m,D)[drop:])
# STS(9)=AG(2,3) lines, STS(13)
ag=[[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]]
random.seed(1)
for r in range(30):
    for kk in (6,7,8):
        emit("AG(2,3)-sub%d-%d"%(kk,r), random.sample(ag,kk)); emit("AG(2,3)-sub%d-%d+inf"%(kk,r), [b+['inf'] for b in random.sample(ag,kk)])
sts13=cyc(13,[0,1,4])+cyc(13,[0,2,7])
for r in range(40):
    for kk in (8,10,12):
        emit("STS13-sub%d-%d"%(kk,r), random.sample(sts13,kk)); emit("STS13-sub%d-%d+inf"%(kk,r), [b+['inf'] for b in random.sample(sts13,kk)])
print('\n'.join(out))
