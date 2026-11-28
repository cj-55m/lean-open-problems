# Referee 1: tests of konig_pure_form 5.2 (plain + weighted), 5.4, Lemma H, on random + exhaustive small families
import random, itertools
def pc(x): return bin(x).count('1')
def c(A,S): return sum(1 for a in A if pc(a&~S)<=1)
def HP(A,nb): return all(c(A,S)<=pc(S) for S in range(1<<nb))
def nu(A,Tp):
    U=0
    for a in Tp: U|=a
    best=0
    for X in range(1<<U.bit_length()):
        if X&~U: continue
        if all(pc(X&a)<=1 for a in Tp): best=max(best,pc(X))
    return pc(U)-best
def lemH(A): 
    return all(nu(A,[A[i] for i in range(len(A)) if k>>i&1])>=pc(k) for k in range(1,1<<len(A)))
random.seed(1); st=dict(H=0,t52=0,t52w=0,t54=0); fails=0
def test(A,nb):
    global fails
    hp=HP(A,nb)
    st['H']+=1
    if hp!=lemH(A): fails+=1; print("LemmaH FAIL",A)
    if not hp: return
    for S in range(1,1<<nb):
        if c(A,S)==pc(S):
            out=[a&~S for a in A if pc(a&~S)>1]; st['t52']+=1
            for S2 in range(1<<nb):
                if S2&S: continue
                if c(out,S2)>pc(S2): fails+=1; print("5.2 FAIL",A,S); break
    for U in range(1<<nb):
        if all(2*c(A,S)<=2*pc(S)-pc(S&U)+1 for S in range(1<<nb)):
            for S in range(1,1<<nb):
                if 2*c(A,S)==2*pc(S)-pc(S&U)+1:
                    out=[a&~S for a in A if pc(a&~S)>1]; st['t52w']+=1
                    for S2 in range(1<<nb):
                        if S2&S: continue
                        if 2*c(out,S2)>2*pc(S2)-pc(S2&U): fails+=1; print("5.2w FAIL",A,S,U); break
    for i,a in enumerate(A):
        if pc(a)==2:
            b=a.bit_length()-1; b2=(a&-a).bit_length()-1  # merge b into b2
            B=[]
            for j,x in enumerate(A):
                if j==i: continue
                if x>>b&1: x=(x&~(1<<b))|(1<<b2)
                B.append(x)
            st['t54']+=1
            if not all(c(B,S)<=pc(S) for S in range(1<<nb) if not S>>b&1): fails+=1; print("5.4 FAIL",A,i)
# exhaustive |T|<=3,|B|<=5 ; random |T|=4,5 |B|=6,7
for nb in range(2,6):
    for k in range(1,4):
        for A in itertools.product(range(1,1<<nb),repeat=k): test(list(A),nb)
for _ in range(1500):
    nb=random.choice([6,7]); k=random.choice([4,5]); A=[]
    for i in range(k):
        a=0
        while pc(a)<2: a=sum(1<<j for j in range(nb) if random.random()<0.45)
        A.append(a)
    test(A,nb)
print("REFPURE",st,"fails",fails)
