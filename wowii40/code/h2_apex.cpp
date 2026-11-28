// R1 nonbipartite-H2 agent: search for H2-graphs of the form G = H + w, H bipartite connected (graph6 on stdin),
// w a new vertex whose neighbourhood N is a subset of Z = {vertices of H that are an endpoint in NO minimum path cover of H}.
// Reports G with: 2-connected, p(G)=p(H)+1, G-v non-bipartite for all v!=w (so H is the unique max induced bipartite subgraph),
// and prints scat(G) vs p(G).  H2 holds iff additionally scat(G) < p(G).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char m_[1<<15]; static unsigned short E_[1<<15];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
void pc(unsigned from,unsigned full){ // fill m_,E_ for S in [from..full]
  for(unsigned S=from;S<=full;S++){ if(!S){m_[0]=0;E_[0]=0;continue;}
    int best=99; unsigned e=0;
    for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v;}
    m_[S]=best;E_[S]=e; } }
int main(int argc,char**argv){
  int all = argc>1? atoi(argv[1]):0; // 1: print also scat==p ones
  char line[256]; long cnt=0, cand=0, near=0, hit=0;
  while(fgets(line,256,stdin)){
    if(line[0]=='>') continue;
    int h=line[0]-63; n=h; for(int i=0;i<16;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<h;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    cnt++; unsigned fh=(1u<<h)-1; pc(0,fh); int pH=m_[fh]; unsigned Z=fh&~E_[fh];
    if(__builtin_popcount(Z)<2) continue;
    // leaves of H must be nbrs of w but leaves are endpoints -> need min deg>=2 (caller uses -d2)
    int w=h; n=h+1; unsigned full=(1u<<n)-1;
    for(unsigned N=Z;N;N=(N-1)&Z){ if(__builtin_popcount(N)<2) continue;
      adj[w]=N; for(int v=0;v<h;v++){ if((N>>v)&1) adj[v]|=1u<<w; else adj[v]&=~(1u<<w);} 
      // non-bipartite after deleting any v!=w
      bool ok=true; for(int v=0;v<h&&ok;v++) if(bipf(full^(1u<<v))) ok=false; if(!ok) continue;
      for(int v=0;v<n&&ok;v++) if(comps(full^(1u<<v))!=1) ok=false; if(!ok) continue;
      pc(1u<<h,full); if(m_[full]!=pH+1) continue; cand++;
      int scat=-99; for(unsigned S=0;S<full;S++){int c=comps(full^S)-__builtin_popcount(S); if(c>scat)scat=c;}
      if(scat<pH+1){hit++; line[strcspn(line,"\n")]=0; printf("H2HIT H=%s N=%x p=%d scat=%d\n",line,N,pH+1,scat); fflush(stdout);} 
      else if(all){ line[strcspn(line,"\n")]=0; printf("tight H=%s N=%x p=%d scat=%d\n",line,N,pH+1,scat);} 
    }
    for(int v=0;v<h;v++)adj[v]&=~(1u<<w);
  }
  fprintf(stderr,"H graphs=%ld candidates(p(G)=p(H)+1, unique OCT w, 2conn)=%ld H2 hits=%ld\n",cnt,cand,hit);
}
