import sys
for line in sys.stdin:
    if 'adj=' not in line: continue
    a=[int(x,16) for x in line.strip().split('adj=')[1].split(',')]; n=len(a); bits=[]
    for j in range(1,n):
        for i in range(j): bits.append((a[i]>>j)&1)
    while len(bits)%6: bits.append(0)
    print(chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6)))
