// Residual-class finder. graph6 on stdin (connected graphs).
// p = path cover number; for S subset V: pS = p(G-S), cnt(S) = # components of G-S with >=2 vertices, c(S) = #components.
// REDUCIBLE-A (existing scattering lemma): exists S with p <= c(S)-|S|.
// REDUCIBLE-B (new deletion lemma):       exists nonempty S with p <= p(G-S) - |S| + cnt(S) - 1.
// p==1 is trivially fine (2f>=b+2). Prints g6 of graphs with p>=2 that are neither A- nor B-reducible ("ROBUST"),
// tagged with slack; summary counts by class. arg1=1: also print graphs that are B-reducible but not A-reducible.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char hp[1<<14][14]; static bool ham[1<<14]; static int cov[1<<14]; static unsigned char cc[1<<14], cnt_[1<<14]; static bool isb[1<<14], isf[1<<14];
void compinfo(unsigned S,int&c,int&cn){c=0;cn=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++; if(seen&(seen-1)) cn++;} }
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){ int pr=argc>1?atoi(argv[1]):0; string line; long cnt=0,p1=0,ra=0,rb=0,robust=0; map<int,long> hs;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++;
    for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
    if(ham[full]){p1++; continue;}
    cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    int p=cov[full]; bool A=false,B=false;
    for(unsigned S=0;S<full;S++){ int c,cn; compinfo(full^S,c,cn); int s=__builtin_popcount(S); if(p<=c-s) A=true; if(S && p<=cov[full^S]-s+cn-1) B=true; if(A&&B) break; }
    if(A) ra++; if(!A&&B) rb++;
    if(!A){ int f=0,b=0; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>f){int cc2,cn; compinfo(S,cc2,cn); if(edges(S)==c-cc2) f=c;} if(c>b&&bip(S)) b=c;}
      int sl=2*f-(p+b+1); if(!B){ robust++; hs[sl]++; printf("ROBUST n=%d p=%d f=%d b=%d slack=%d %s\n",n,p,f,b,sl,line.c_str()); } else if(pr) printf("BRED n=%d p=%d f=%d b=%d slack=%d %s\n",n,p,f,b,sl,line.c_str()); }
  }
  printf("SUMMARY graphs=%ld traceable=%ld A-reducible(p>=2)=%ld B-only-reducible=%ld ROBUST=%ld robust-slack-hist:",cnt,p1,ra,rb,robust); for(auto&kv:hs)printf(" %d:%ld",kv.first,kv.second); printf("\n");
}
