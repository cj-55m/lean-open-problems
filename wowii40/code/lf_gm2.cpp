// GM-style test for MINIMUM path covers, general graphs. graph6 on stdin.
// For each graph, each minimum path cover P (as set partition), each maximum induced bipartite set B:
//   good(P,B): exists induced forest F with |F cap P_i| >= ceil((|P_i cap B|+1)/2) for all i
//   goodT(P,B): additionally |F| >= ceil((b+p+1)/2)   (=> Conjecture 40 for this graph)
// Counts graphs where: some (P,B) fails ; some P fails for every B ; every (P,B) fails. Same for goodT.
// arg1=1: one-sided (only for connected bipartite input): F must contain a whole colour class.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; unsigned full;
static unsigned char hp[1<<14][14]; static bool ham[1<<14]; static int cov[1<<14]; static bool isf[1<<14], isb[1<<14];
vector<unsigned> forests, Bs;
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
vector<unsigned> cur; int p, target; long ncov; 
long cSomeFail[2], cPallB[2], cAll[2]; bool gSome[2], gPallB[2], gAllFail[2];
bool test(unsigned B, bool plus){ for(unsigned F: forests){ if(plus && __builtin_popcount(F)<target) continue; bool ok=true; for(unsigned P:cur){ int s=__builtin_popcount(P&B); if(__builtin_popcount(F&P)*2 < s+1){ok=false;break;} } if(ok) return true;} return false; }
void rec(unsigned S){ if(!S){ ncov++; for(int t=0;t<2;t++){ bool any=false, all=true; for(unsigned B:Bs){ bool r=test(B,t); any|=r; all&=r; } if(!all) gSome[t]=true; if(!any) gPallB[t]=true; if(any) gAllFail[t]=false; } return; }
  unsigned low=S&-S, rest=S^low; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low] && cov[rest^T]==cov[S]-1){ cur.push_back(T|low); rec(rest^T); cur.pop_back(); } if(!T)break; } }
int main(int argc,char**argv){ int onesided= argc>1?atoi(argv[1]):0; string line; long cnt=0; int shown=0;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    full=(1u<<n)-1; forests.clear(); Bs.clear(); int b=0;
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); isf[S]=(edges(S)==c-comps(S)); isb[S]=bip(S); if(isb[S]&&c>b)b=c;}
    for(unsigned S=1;S<=full;S++) if(isb[S]&&__builtin_popcount(S)==b) Bs.push_back(S);
    for(unsigned S=1;S<=full;S++) if(isf[S]){ bool mx=true; for(unsigned t=full&~S;t&&mx;t&=t-1) if(isf[S|(t&-t)]) mx=false; if(mx) forests.push_back(S);}
    if(onesided){ unsigned A=1,B=0,fr=1,seen=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&~seen; if((A>>v)&1) B|=nw; else A|=nw; seen|=nw; fr|=nw;}
      vector<unsigned> f2; for(unsigned F:forests) if((F&A)==A||(F&B)==B) f2.push_back(F); forests=f2; }
    for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
    cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    p=cov[full]; target=(b+p+2)/2; ncov=0; cur.clear(); for(int t=0;t<2;t++){gSome[t]=gPallB[t]=false; gAllFail[t]=true;} rec(full); cnt++;
    for(int t=0;t<2;t++){ cSomeFail[t]+=gSome[t]; cPallB[t]+=gPallB[t]; cAll[t]+=gAllFail[t]; }
    if((gPallB[1]) && shown<6){ shown++; printf("ex: n=%d p=%d b=%d covers=%ld #B=%zu someFail=%d/%d PallB=%d/%d allFail=%d/%d g6=%s\n",n,p,b,ncov,Bs.size(),gSome[0],gSome[1],gPallB[0],gPallB[1],gAllFail[0],gAllFail[1],line.c_str()); }
  }
  printf("graphs=%ld | per-path: some(P,B)fails=%ld someP_failsAllB=%ld all(P,B)fail=%ld | per-path+total: %ld %ld %ld\n",cnt,cSomeFail[0],cPallB[0],cAll[0],cSomeFail[1],cPallB[1],cAll[1]);
}
