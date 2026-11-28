# crit_sample.py: sample critical star-systems (random greedy incidence deletion from a random star-system) and test
#  (a) existence of a 2-element label, (b) existence of a full tight chain J_2 < J_3 < ... < J_n=B (all tight, sizes 2..n).
import random, sys, itertools
def fvals(A,n):
    full=(1<<n)-1; f=[0]*(full+1)
    for J in range(full+1):
        f[J]=sum(1 for a in A if bin(a&J).count('1')>=2)
    return f
def star(A,n):
    for J in range(1,1<<n):
        s=bin(J).count('1')
        if s>=2 and sum(1 for a in A if bin(a&J).count('1')>=2)<s-1: return False
    return True
def crit(n,rng,dens):
    full=(1<<n)-1
    while True:
        A=[ (rng.getrandbits(n)|rng.getrandbits(n)) if rng.random()<dens else full for _ in range(n-1)]
        if star(A,n): break
    inc=[(t,b) for t in range(n-1) for b in range(n) if A[t]>>b&1]; rng.shuffle(inc)
    for (t,b) in inc:
        A[t]^=1<<b
        if not star(A,n): A[t]^=1<<b
    return A
def chain(A,n):
    f=fvals(A,n); full=(1<<n)-1
    tight=lambda J: f[J]==bin(J).count('1')-1
    # DFS downward from B
    seen=set(); st=[full]
    while st:
        J=st.pop()
        if bin(J).count('1')==2: return True
        for b in range(n):
            if J>>b&1:
                K=J^(1<<b)
                if K not in seen and tight(K): seen.add(K); st.append(K)
    return False
if __name__=="__main__":
    n=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 1)
    seen=set(); no2=0; nochain=0
    for i in range(N):
        A=crit(n,rng,rng.choice([0,0.3,0.6,1.0])); key=tuple(sorted(A))
        if key in seen: continue
        seen.add(key)
        if not any(bin(a).count('1')==2 for a in A): no2+=1; print("NO2",[bin(a) for a in A])
        if not chain(A,n): nochain+=1; print("NOCHAIN",[format(a,'0%db'%n) for a in A])
    print("n",n,"distinct labelled critical",len(seen),"no 2-label",no2,"no tight chain",nochain)
