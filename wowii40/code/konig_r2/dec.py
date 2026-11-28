import sys
def dec(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]:
        v=ord(c)-63; bits+=[(v>>k)&1 for k in range(5,-1,-1)]
    E=[];i=0
    for j in range(1,n):
        for a in range(j):
            if bits[i]: E.append((a,j))
            i+=1
    return n,E
for g in sys.argv[1:]:
    n,E=dec(g); adj={i:[] for i in range(n)}
    for a,b in E: adj[a].append(b); adj[b].append(a)
    print(g,n,adj)
