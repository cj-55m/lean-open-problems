# explicit hub families: h hubs, 'free' free vertices, gadget = K_r core with q pendant vertices (one per core vertex, q<=r);
# attachments (joined to all hubs): all pendants, plus the first 'ca' core vertices WITHOUT pendant.   prints "h free r q ca g6"
def enc(n,E):
    A=[[0]*n for _ in range(n)]
    for a,b in E: A[a][b]=A[b][a]=1
    bits=[]
    for j in range(1,n):
        for a in range(j): bits.append(A[a][j])
    while len(bits)%6: bits.append(0)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
for h in (2,3,4):
  for free in (h,):
    for r in range(3,10):
      for q in range(3,r+1):
        for ca in range(0,r-q+1):
          n=h+free+r+q
          if n>23: continue
          hubs=list(range(h)); fr=list(range(h,h+free)); core=list(range(h+free,h+free+r)); pen=list(range(h+free+r,n))
          E=[(x,s) for x in fr for s in hubs]+[(core[i],core[j]) for i in range(r) for j in range(i+1,r)]+[(core[i],pen[i]) for i in range(q)]
          E+=[(x,s) for x in pen for s in hubs]+[(core[q+i],s) for i in range(ca) for s in hubs]
          print(h,free,r,q,ca,enc(n,E))
