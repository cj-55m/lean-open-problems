// R1 nonbipartite-H2 agent.  Reads graph6 (connected graphs, n<=13) on stdin.
// For every vertex subset S computes fS (max induced forest inside S), bS (max induced bipartite inside S),
// pS (path cover number of G[S]), nt (number of nontrivial components of G[S]).
// Flags:
//  H2  : 2-connected, non-bipartite, scattering max_S c(G-S)-|S| < p, and every max induced bipartite B has p(G[B]) < p(G)
//  H2ns: same without the scattering condition
//  IRR : "deletion-irreducible": no proper nonempty R (kept set, |R|>=1) with
//        pS[R]+bS[R]+nt[R]+2(f-fS[R]) >= p+b+1   (if such R exists, induction on components of G[R] proves the bound for G)
// Output lines: g6 n f b p slack bip twoconn H2 H2ns IRR   for graphs with (mode&1: H2) (mode&2: H2ns) (mode&4: IRR) (mode&8: slack<=0)
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned char acyc[1<<19], bp[1<<19], m_[1<<19], fS[1<<19], bS[1<<19], ntS[1<<19]; static unsigned E_[1<<19];
int comps(unsigned S,int&nt){int c=0; nt=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++; if(seen&(seen-1))nt++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}

// R1 nonbipartite-H2 agent: per-vertex deletion data. For each v prints dp=p(G-v)-p, db=b(G-v)-b, df=f-f(G-v), comps, nt, val = dp+db+nt+2df-1 (reduction valid iff val>=0)
int main(){ char line[256];
  while(fgets(line,256,stdin)){ if(line[0]=='>')continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; acyc[0]=1;bp[0]=1; fS[0]=0;bS[0]=0; m_[0]=0;E_[0]=0;
    for(unsigned S=1;S<=full;S++){
      int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; } else { acyc[S]=0; bp[S]=bipf(S); }
      int c=__builtin_popcount(S); int ff=acyc[S]?c:0, bb=bp[S]?c:0; int best=99; unsigned e=0;
      for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); if(fS[U]>ff)ff=fS[U]; if(bS[U]>bb)bb=bS[U];
        int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v; }
      m_[S]=best;E_[S]=e; fS[S]=ff; bS[S]=bb; }
    int f=fS[full], b=bS[full], p=m_[full]; line[strcspn(line,"\n")]=0; printf("%s n=%d f=%d b=%d p=%d slack=%d\n",line,n,f,b,p,2*f-b-p-1);
    for(int v=0;v<n;v++){ unsigned R=full^(1u<<v); int nt; int c=comps(R,nt); printf("  v=%2d deg=%d dp=%+d db=%+d df=%d comps=%d nt=%d val=%d\n",v,__builtin_popcount(adj[v]),m_[R]-p,bS[R]-b,f-fS[R],c,nt,m_[R]-p+bS[R]-b+nt+2*(f-fS[R])-1); } } }
