import sys, itertools
sys.argv=[sys.argv[0],'3']+sys.argv[1:]
src=open('konig_ind.py').read().split("for n in range(4")[0]
exec(src)
bad=0;tot=0;nT=0
for g in open(sys.argv[2]).read().split()[:int(sys.argv[3])]:
    n,E=dec(g); full=(1<<n)-1
    for k in range(0,n):
        Ts=[T for T in itertools.combinations(range(n),k) if acyclic(n,E,full&~sum(1<<t for t in T))]
        if Ts: tau=k;break
    tot+=1
    for T in Ts:
        nT+=1
        if best(n,E,set(T))<2*tau+1: bad+=1; print('FAIL',g,T)
print('graphs',tot,'(G,T) pairs',nT,'fails',bad)
