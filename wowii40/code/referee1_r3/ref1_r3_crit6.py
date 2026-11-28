# census of critical star-systems at n=6 (claimed: 668,988 labelled star-systems; 15,135 labelled critical; 53 iso classes; 3 classes without a 2-label)
import itertools as it
n=6; FULL=(1<<n)-1
pc=[bin(i).count('1') for i in range(1<<n)]
cand=[m for m in range(1<<n) if pc[m]>=2]
Js=[J for J in range(1<<n) if pc[J]>=2]
# meets2[a][J]
m2={a:[pc[a&J]>=2 for J in range(1<<n)] for a in cand}
def star(A):
    for J in Js:
        c=0
        for a in A:
            if m2[a][J]: c+=1
        if c<pc[J]-1: return False
    return True
stars=0; crit=[]
for A in it.combinations_with_replacement(cand,n-1):
    # quick: every pair J covered
    if not star(A): continue
    stars+=1
    iscrit=True
    for i,a in enumerate(A):
        for b in range(n):
            if a>>b&1:
                A2=list(A); A2[i]=a&~(1<<b)
                if pc[A2[i]]>=2 and star(A2): iscrit=False; break
                if pc[A2[i]]<2: pass  # deletion makes |A_t|<2 -> f(B) drops -> not star
        if not iscrit: break
    if iscrit: crit.append(A)
perms=list(it.permutations(range(n)))
def img(a,p):
    r=0
    for b in range(n):
        if a>>b&1: r|=1<<p[b]
    return r
classes={}
for A in crit:
    key=min(tuple(sorted(img(a,p) for a in A)) for p in perms)
    classes[key]=1
no2=sum(1 for k in classes if all(pc[a]>2 for a in k))
print("stars",stars,"critical labelled",len(crit),"classes",len(classes),"classes without 2-label",no2)
