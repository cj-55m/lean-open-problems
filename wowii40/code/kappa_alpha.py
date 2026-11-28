# for tight graphs (slack 0): compare connectivity kappa with independence number alpha (Chvatal-Erdos: alpha<=kappa+1 => traceable)
import sys, itertools, collections
def dec(s):
    n=ord(s[0])-63; A=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1: A[i]|=1<<j;A[j]|=1<<i
            k+=1
    return n,A
def conn(A,S):
    if S==0: return True
    seen=S&-S; fr=seen
    while fr:
        v=fr.bit_length()-1; fr&=~(1<<v); nb=A[v]&S&~seen; seen|=nb; fr|=nb
    return seen==S
cnt=collections.Counter(); bad=[]
for fn in sys.argv[1:]:
    for line in open(fn):
        t=line.split(); s=t[0]; n,A=dec(s); full=(1<<n)-1
        alpha=0; kappa=n-1
        for S in range(1,full+1):
            c=bin(S).count('1')
            if c>alpha and all((A[v]&S)==0 for v in range(n) if S>>v&1): alpha=c
            if c<kappa and c<=n-2 and not conn(A,full^S): kappa=c
        if kappa>0 and not conn(A,full): kappa=0
        key=(n,alpha,kappa, alpha<=kappa+1); cnt[key]+=1
        if alpha>kappa+1: bad.append((s,alpha,kappa))
for k in sorted(cnt): print(k,cnt[k])
print('violations of alpha<=kappa+1:',len(bad), bad[:10])
