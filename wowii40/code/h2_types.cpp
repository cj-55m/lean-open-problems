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

// R1 nonbipartite-H2 agent: single-vertex-deletion reduction types.
// For connected G and a vertex v (R=V-v): reduction valid iff p(R)+b(R)+nt(R)+2(f-f(R)) >= p+b+1.
// flags: A: exists non-cut v with f(G-v)<f ; B1: exists non-cut v with b(G-v)=b and p(G-v)>=p ;
//        B2: exists non-cut v with b(G-v)=b-1, f(G-v)=f and p(G-v)>=p+1 ; C: exists cut vertex v satisfying the inequality.
int main(int argc,char**argv){
  int mode = argc>1? atoi(argv[1]):0;
  char line[256]; map<string,long> hist;
  while(fgets(line,256,stdin)){
    if(line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; acyc[0]=1;bp[0]=1; fS[0]=0;bS[0]=0; m_[0]=0;E_[0]=0;
    for(unsigned S=1;S<=full;S++){
      int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; }
      else { acyc[S]=0; bp[S]=bipf(S); }
      int c=__builtin_popcount(S); int ff=acyc[S]?c:0, bb=bp[S]?c:0;
      int best=99; unsigned e=0;
      for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v);
        if(fS[U]>ff)ff=fS[U]; if(bS[U]>bb)bb=bS[U];
        int d = (adj[v]&E_[U])? m_[U] : m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v; }
      m_[S]=best;E_[S]=e; fS[S]=ff; bS[S]=bb;
    }
    int f=fS[full], b=bS[full], p=m_[full]; int s=2*f-b-p-1;
    bool bip=bp[full]; bool tc=n>=3; bool A=0,B1=0,B2=0,C=0;
    for(int v=0;v<n;v++){ unsigned R=full^(1u<<v); int nt; int c=comps(R,nt);
      if(c!=1){ tc=false; if(m_[R]+bS[R]+nt+2*(f-fS[R])>=p+b+1) C=1; continue; }
      if(fS[R]<f) A=1; else if(bS[R]==b && m_[R]>=p) B1=1; else if(bS[R]==b-1 && m_[R]>=p+1) B2=1; }
    string key=string(bip?"bip ":"nonbip ")+(tc?"2c ":"cut ")+(A?"A":"-")+(B1?"B1":"--")+(B2?"B2":"--")+(C?"C":"-");
    hist[key]++;
    if( (mode&1) && !A&&!B1&&!B2&&!C ){ line[strcspn(line,"\n")]=0; printf("NONE %s n=%d f=%d b=%d p=%d slack=%d bip=%d tc=%d\n",line,n,f,b,p,s,bip,tc);} 
    if( (mode&2) && !bip && !A&&!B1 ){ line[strcspn(line,"\n")]=0; printf("noAB1 %s n=%d f=%d b=%d p=%d slack=%d tc=%d B2=%d C=%d\n",line,n,f,b,p,s,tc,B2,C);} 
  }
  for(auto&kv:hist) fprintf(stderr,"%s %ld\n",kv.first.c_str(),kv.second);
}
