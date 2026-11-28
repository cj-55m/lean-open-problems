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
int main(int argc,char**argv){
  int mode = argc>1? atoi(argv[1]):1;
  char line[256]; long cAL=0,cIRR1=0; long cnt=0,cH2=0,cH2ns=0,cIRR=0,c2cnb=0; map<int,long> hH2,hH2ns,hIRR;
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
    int f=fS[full], b=bS[full], p=m_[full]; int s=2*f-b-p-1; cnt++;
    bool bip=bp[full]; bool tc=n>=3; int scat=-99;
    for(unsigned S=1;S<=full;S++){int nt; int c=comps(S,nt); ntS[S]=nt; if(S!=full||true){ int v=c-(n-__builtin_popcount(S)); if(v>scat)scat=v;} if(__builtin_popcount(S)==n-1 && c!=1) tc=false; }
    bool allless=true; for(unsigned S=1;S<=full;S++) if(bp[S] && __builtin_popcount(S)==b && m_[S]>=p){allless=false;break;}
    bool H2ns = tc && !bip && allless; bool H2 = H2ns && scat<p;
    bool irr=true; for(unsigned R=1;R<full;R++){ if(m_[R]+bS[R]+ntS[R]+2*(f-fS[R]) >= p+b+1){irr=false;break;} }
    if(tc&&!bip)c2cnb++; if(!bip&&allless)cAL++; bool irr1=true; for(int v=0;v<n;v++){unsigned R=full^(1u<<v); if(m_[R]+bS[R]+ntS[R]+2*(f-fS[R]) >= p+b+1){irr1=false;break;}} if(irr1)cIRR1++; if((mode&16)&&irr1){ printf("IRR1 %s",line);} if((mode&32)&&!bip&&allless){ printf("AL %s",line);}
    if(H2){cH2++;hH2[s]++;} if(H2ns){cH2ns++;hH2ns[s]++;} if(irr){cIRR++;hIRR[s]++;}
    if(((mode&1)&&H2)||((mode&2)&&H2ns)||((mode&4)&&irr)||((mode&8)&&s<=0)){ line[strcspn(line,"\n")]=0; printf("%s n=%d f=%d b=%d p=%d slack=%d bip=%d tc=%d scat=%d H2=%d H2ns=%d IRR=%d\n",line,n,f,b,p,s,bip,tc,scat,H2,H2ns,irr); }
  }
  fprintf(stderr,"nonbip-allless(any conn)=%ld IRR1=%ld ",cAL,cIRR1); fprintf(stderr,"n=%d graphs=%ld 2conn-nonbip=%ld H2=%ld H2ns=%ld IRR=%ld\n",n,cnt,c2cnb,cH2,cH2ns,cIRR);
  fprintf(stderr," slack hist H2:"); for(auto&kv:hH2)fprintf(stderr," %d:%ld",kv.first,kv.second);
  fprintf(stderr,"\n slack hist H2ns:"); for(auto&kv:hH2ns)fprintf(stderr," %d:%ld",kv.first,kv.second);
  fprintf(stderr,"\n slack hist IRR:"); for(auto&kv:hIRR)fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr,"\n");
}
