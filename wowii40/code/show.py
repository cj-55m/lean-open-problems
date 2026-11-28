import sys
def dec(s):
    n=ord(s[0])-63; A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1: A[i].add(j);A[j].add(i)
            k+=1
    return n,A
for s in sys.argv[1:]:
    n,A=dec(s); print(s,'n',n,'m',sum(map(len,A))//2,'deg',sorted(len(a) for a in A))
    for i in range(n): print(' ',i,sorted(A[i]))
