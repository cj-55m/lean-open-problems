// UNIVERSAL good forest test. graph6 on stdin (bipartite connected intended).
// Is there ONE induced forest F such that for EVERY minimum path cover P and every path P_i in it,
// |F cap P_i| >= floor(|P_i|/2)+1 ?  (and variant: also |F| >= ceil((n+p+1)/2))
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; unsigned full;
static unsigned char hp[1<<14][14]; static bool ham[1<<14]; static int cov[1<<14]; static bool isf[1<<14]; static bool usedPart[1<<14];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
int main(){ string line; long cnt=0,bad=0,badT=0; int shown=0;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    full=(1u<<n)-1;
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); isf[S]=(edges(S)==c-comps(S)); usedPart[S]=false;}
    for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
    cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    int p=cov[full];
    // a traceable set T is a part of some min cover iff cov[full^T]==p-1
    vector<unsigned> partsv; for(unsigned T=1;T<=full;T++) if(ham[T] && cov[full^T]==p-1) partsv.push_back(T);
    bool ok=false, okT=false; int target=(n+p+2)/2;
    for(unsigned F=1;F<=full && !okT;F++){ if(!isf[F]) continue; bool g=true; for(unsigned T:partsv) if(2*__builtin_popcount(F&T) < (int)__builtin_popcount(T)+1){g=false;break;} if(g){ ok=true; if(__builtin_popcount(F)>=target) okT=true; } }
    cnt++; if(!ok) bad++; if(!okT) badT++;
    if(!okT && shown<6){ shown++; printf("FAIL(%s) n=%d p=%d #parts=%zu g6=%s\n", ok?"total only":"per-path", n,p,partsv.size(),line.c_str()); }
  }
  printf("graphs=%ld no_universal_forest=%ld no_universal_forest_with_total=%ld\n",cnt,bad,badT);
}
