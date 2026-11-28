# verify_lemmas.py: numeric checks of the PROVED lemmas in lemmas/p1open_ham_form.md
import itertools, random
pc=lambda x: bin(x).count('1')
def f(A,J): return sum(1 for a in A if pc(a&J)>=2)
def HP(A,m):   # c(S)<=|S| for all S subset of B=[m]
    for S in range(1<<m):
        if sum(1 for a in A if pc(a&~S)<=1)>pc(S): return False
    return True
def star(A,m):
    return all(f(A,J)>=pc(J)-1 for J in range(1,1<<m))
# Lemma U: HP(A) <=> star(A + (d-1) universal labels), d=m-|A| (all families, m<=5, |A|<=4, sets of size>=1 allowed)
cnt=0; bad=0
for m in range(1,6):
    subs=list(range(1,1<<m))
    for k in range(0,min(m,4)):
        for A in itertools.combinations_with_replacement(subs,k):
            d=m-k; P=list(A)+[(1<<m)-1]*(d-1)
            cnt+=1
            if HP(A,m)!=star(P,m): bad+=1; print("LEMMA U MISMATCH",m,A)
print("Lemma U: families checked",cnt,"mismatches",bad)
# also HP false whenever k>=m (so d>=1 is automatic)
bad=0
for m in range(1,5):
    subs=list(range(1,1<<m))
    for A in itertools.combinations_with_replacement(subs,m):
        if HP(A,m): bad+=1
print("HP with |T|=|B|: number satisfying HP (should be 0):",bad)
# 2-labels pairwise disjoint in star systems (exact count), Lemma Z (alternating closure tight), on random star systems
rng=random.Random(5)
def rand_star(n):
    full=(1<<n)-1; A=[full]*(n-1); inc=[(t,b) for t in range(n-1) for b in range(n)]; rng.shuffle(inc); tgt=rng.randrange(len(inc))
    d=0
    for (t,b) in inc:
        if d>=tgt: break
        A[t]^=1<<b
        if pc(A[t])<2 or not star(A,n): A[t]^=1<<b
        else: d+=1
    return A
def matching(A,n,forb,miss):
    # T-saturating matching avoiding forb[t] and vertex miss (or None); returns list g or None
    g=[-1]*len(A); owner={}
    def aug(t,seen):
        for b in range(n):
            if A[t]>>b&1 and b!=forb[t] and b!=miss and b not in seen:
                seen.add(b)
                if b not in owner or aug(owner[b],seen): owner[b]=t; g[t]=b; return True
        return False
    for t in range(len(A)):
        if not aug(t,set()): return None
    return g
zc=0; zbad=0; twobad=0; nomatch=0
for it in range(3000):
    n=rng.choice([4,5,6,7]); A=rand_star(n)
    two=[a for a in A if pc(a)==2]
    for i in range(len(two)):
        for j in range(i+1,len(two)):
            if two[i]&two[j]: twobad+=1
    v=rng.randrange(n); h=matching(A,n,[-1]*(n-1),v)
    if h is None: nomatch+=1; continue
    g=matching(A,n,h,None)
    if g is None: nomatch+=1; continue
    r=[b for b in range(n) if b not in g][0]
    Z=1<<r; ch=True
    while ch:
        ch=False
        for t in range(n-1):
            if (A[t]&~(1<<h[t]))&Z and not Z>>g[t]&1: Z|=1<<g[t]; ch=True
    zc+=1
    TZ=[t for t in range(n-1) if Z>>g[t]&1]
    ok = len(TZ)==pc(Z)-1 and all(pc(A[t]&Z)>=2 for t in TZ) and all(pc(A[t]&Z)<=1 for t in range(n-1) if t not in TZ) and f(A,Z)==pc(Z)-1
    if not ok: zbad+=1
print("random star systems: Lemma Z checks",zc,"violations",zbad,"| two 2-labels sharing a point:",twobad,"| matching failures (should be 0):",nomatch)
# explicit counterexample: quotient by tight set is not star
A=[0b1111,0b0101,0b1010]; n=4
print("example U,{02},{13}: star",star(A,4),"f({0,1})=",f(A,0b0011),"-> tight; quotient labels {j,2},{j,3} on {j,2,3}: pair {2,3} uncovered")
# critical n=6 example without 2-label / without tight chain
A=[0b110001,0b011011,0b101010,0b100101,0b011110]; n=6
crit=True
for t in range(5):
    for b in range(6):
        if A[t]>>b&1:
            B2=list(A); B2[t]^=1<<b
            if pc(B2[t])>=2 and star(B2,6): crit=False
print("n=6 example: star",star(A,6),"critical",crit,"sizes",[pc(a) for a in A],"tight (n-1)-sets:",[J for J in range(1,64) if pc(J)==5 and f(A,J)==4])
