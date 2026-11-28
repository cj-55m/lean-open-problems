# helper: build graph6 from edge list
import sys
def g6(n,edges):
    A=[[0]*n for _ in range(n)]
    for a,b in edges: A[a][b]=A[b][a]=1
    bits=[]
    for j in range(1,n):
        for i in range(j): bits.append(A[i][j])
    while len(bits)%6: bits.append(0)
    s=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for t in range(6): v=v*2+bits[k+t]
        s+=chr(v+63)
    return s
def theta_apex(lens, wn):
    # components C_i = path of length lens[i] vertices; u ~ first vertex of each, v ~ last vertex of each; w ~ positions wn[i] (list of indices) in C_i
    E=[];idx=0;comp=[]
    for L in lens:
        vs=list(range(idx,idx+L)); idx+=L; comp.append(vs)
        E+= [(vs[i],vs[i+1]) for i in range(L-1)]
    u=idx; v=idx+1; w=idx+2
    for i,vs in enumerate(comp):
        E.append((u,vs[0])); E.append((v,vs[-1]))
        for j in wn[i]: E.append((w,vs[j]))
    return g6(idx+3,E)
if __name__=="__main__":
    import itertools
    for lens in [(4,4,4),(4,4,2),(4,2,2),(4,4,3),(2,2,2),(3,3,3),(4,3,3),(5,5,4)]:
        k=len(lens)
        opts=[]
        for L in lens:
            inner=list(range(1,L-1))
            o=[()]+[c for r in (1,2) for c in itertools.combinations(inner,r)]
            opts.append(o)
        for wn in itertools.product(*opts):
            if sum(len(x) for x in wn)<2: continue
            print(theta_apex(lens,wn))
