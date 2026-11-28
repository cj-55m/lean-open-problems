// Gallai-Milgram-style test. graph6 on stdin. For each graph: enumerate ALL minimum path covers (as set partitions
// into traceable sets) and test: exists induced forest F with |F cap P_i| >= need(|P_i|) for all i,
// need(s)=ceil((s+1)/2), and (variant PLUS) additionally |F| >= ceil((b+p+1)/2) [only meaningful for bipartite: b=n].
// Reports #graphs where it fails for SOME min cover (ALLfail) and for EVERY min cover (EXfail).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; unsigned full;
static unsigned char hp[1<<14][14]; static bool ham[1<<14]; static int cov[1<<14]; static bool isf[1<<14];
vector<unsigned> forests; // maximal-ish: all forests
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
vector<unsigned> cur; long ncov, okA, okB; int p, target;
bool test(bool plus){ for(unsigned F: forests){ if(plus && __builtin_popcount(F)<target) continue; bool ok=true; for(unsigned P:cur){ int s=__builtin_popcount(P); if(__builtin_popcount(F&P)*2 < s+1){ok=false;break;} } if(ok) return true;} return false; }
void rec(unsigned S){ if(!S){ ncov++; if(test(false)) okA++; if(test(true)) okB++; return; }
  unsigned low=S&-S, rest=S^low; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low] && cov[rest^T]==cov[S]-1){ cur.push_back(T|low); rec(rest^T); cur.pop_back(); } if(!T)break; } }
int main(int argc,char**argv){ string line; long cnt=0, allfailA=0, exfailA=0, allfailB=0, exfailB=0; int shown=0;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    full=(1u<<n)-1; forests.clear();
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); isf[S]=(edges(S)==c-comps(S));}
    for(unsigned S=1;S<=full;S++) if(isf[S]){ bool mx=true; for(unsigned t=full&~S;t&&mx;t&=t-1) if(isf[S|(t&-t)]) mx=false; if(mx) forests.push_back(S);} // maximal forests suffice
    for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
    cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    p=cov[full]; target=(n+p+2)/2; ncov=okA=okB=0; cur.clear(); rec(full); cnt++;
    if(okA<ncov) allfailA++; if(okA==0) exfailA++; if(okB<ncov) allfailB++; if(okB==0) exfailB++;
    if((okA==0||okB==0) && shown<8){ shown++; printf("EXFAIL n=%d p=%d covers=%ld okA=%ld okB=%ld g6=%s\n",n,p,ncov,okA,okB,line.c_str()); }
    else if(okB<ncov && shown<4 && p>=2){ shown++; printf("somefail n=%d p=%d covers=%ld okA=%ld okB=%ld g6=%s\n",n,p,ncov,okA,okB,line.c_str()); }
  }
  printf("graphs=%ld  A(per-path only): somecoverfails=%ld everycoverfails=%ld |  B(per-path & total): some=%ld every=%ld\n",cnt,allfailA,exfailA,allfailB,exfailB);
}
