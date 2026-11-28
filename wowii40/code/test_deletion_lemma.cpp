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
int n; unsigned adj[16];
static unsigned char acyc[1<<13], bp[1<<13], m_[1<<13], fS[1<<13], bS[1<<13], ntS[1<<13]; static unsigned short E_[1<<13];
int comps(unsigned S,int&nt){int c=0; nt=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++; if(seen&(seen-1))nt++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}

// R1 nonbipartite-H2 agent: exhaustive sanity test of the inequalities used in lemmas/deletion_reduction.md
//  (T1) for every nonempty R: p(R)+b(R)+nt(R) <= 2 f(R)            [Lemma D, given the conjecture on components]
//  (T2) for every S: p(G-S) <= p(G)+|S|                            [splitting bound]
//  (T3) if p(G-S) = p(G)+|S| for a nonempty S then every s in S has p(G-s) = p(G)+1   [hub corollary]
//  (T4) p(G-v)>=p-1, b(G-v)>=b-1, f(G-v)>=f-1
//  (T5) every max induced bipartite B (|B|>=2 when G has an edge) induces at least one edge (nt>=1)
int main(){ char line[256]; long cnt=0,bad=0;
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
    int f=fS[full], b=bS[full], p=m_[full]; cnt++;
    for(unsigned R=1;R<=full;R++){ int nt; comps(R,nt); int k2=n-__builtin_popcount(R);
      if(m_[R]+bS[R]+nt>2*fS[R]) {bad++; printf("T1 fail %s",line);} 
      if(m_[R]>p+k2) {bad++; printf("T2 fail %s",line);} 
      if(k2>=1 && m_[R]==p+k2){ for(unsigned t=full^R;t;t&=t-1){int v=__builtin_ctz(t); if(m_[full^(1u<<v)]!=p+1){bad++; printf("T3 fail %s",line);} } }
      if(k2==1 && (m_[R]<p-1||bS[R]<b-1||fS[R]<f-1)) {bad++; printf("T4 fail %s",line);} 
      if(bp[R] && __builtin_popcount(R)==b && n>=2 && nt<1) {bad++; printf("T5 fail %s",line);} }
  }
  fprintf(stderr,"n=%d graphs=%ld failures=%ld\n",n,cnt,bad); }
