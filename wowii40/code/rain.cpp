// rain: connected bipartite graph6 from stdin (n<=16). Computes
//  nuB = max |X|, X subset of A, such that every nonempty X' subset of X has |N(X')| >= |X'|+1
//        (= max "rainbow forest" on B with distinct A-labels, by Lovasz 1970), nuA symmetric,
//  st  = max induced star forest (induced forest with no induced P4), f, p.
// Tests (R): n-p >= 2*min(nuA,nuB)+1 ; (ST): 2*st >= n+p+1 ; and tau<=min(nuA,nuB).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned reach[1<<16]; static signed char cov[1<<16]; static bool good[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
int nu(unsigned A){ // subsets X of A with strong Hall hereditary
  int best=0; good[0]=true; // enumerate submasks of A in increasing order
  vector<unsigned> subs; for(unsigned X=A;;X=(X-1)&A){subs.push_back(X); if(!X)break;} reverse(subs.begin(),subs.end());
  for(unsigned X:subs){ if(!X){good[0]=true;continue;} unsigned N=0; bool g=true; for(unsigned t=X;t;t&=t-1){int v=__builtin_ctz(t); N|=adj[v]; if(!good[X^(1u<<v)]) g=false;} int c=__builtin_popcount(X); if(__builtin_popcount(N)<c+1) g=false; good[X]=g; if(g&&c>best)best=c; }
  return best; }
int main(int argc,char**argv){ char line[128]; long cnt=0,failR=0,failST=0,failT=0; map<int,long> hR,hST;
  while(fgets(line,128,stdin)){
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++;
    unsigned A=1,seen=1,fr=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&~seen; seen|=nb; fr|=nb; if(!((A>>v)&1)) A|=nb;}
    unsigned B=full^A;
    reach[0]=0; for(unsigned S=1;S<=full;S++){ if(!(S&(S-1))){reach[S]=S;continue;} unsigned r=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; }
    int p=1; if(!reach[full]){ cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(reach[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;} p=cov[full]; }
    int f=0,st=0; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c<=st) continue; if(edges(S)!=c-comps(S)) continue; if(c>f)f=c; 
      bool star=true; for(unsigned t=S;t&&star;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(__builtin_popcount(nb)>=2){ for(unsigned q=nb;q;q&=q-1){int u=__builtin_ctz(q); if(__builtin_popcount(adj[u]&S)>=2){star=false;break;}}}} if(star) st=c; }
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>f&&edges(S)==c-comps(S))f=c;}
    int nuB=nu(A), nuA=nu(B); int mn=min(nuA,nuB); int tau=n-f;
    int sR=(n-p)-(2*mn+1), sST=2*st-(n+p+1); hR[sR]++; hST[sST]++;
    if(tau>mn){failT++; printf("TAUFAIL %s",line);} 
    if(sR<0){ if(failR<5||argc>1) printf("RFAIL n=%d p=%d f=%d st=%d nuA=%d nuB=%d a=%d %s",n,p,f,st,nuA,nuB,__builtin_popcount(A),line); failR++; }
    if(sST<0){ if(failST<5||argc>1) printf("STFAIL n=%d p=%d f=%d st=%d nuA=%d nuB=%d a=%d %s",n,p,f,st,nuA,nuB,__builtin_popcount(A),line); failST++; }
  }
  printf("COUNT %ld failR %ld failST %ld failTau %ld\nR:",cnt,failR,failST,failT); for(auto&kv:hR)printf(" %d:%ld",kv.first,kv.second); printf("\nST:"); for(auto&kv:hST)printf(" %d:%ld",kv.first,kv.second); printf("\n");
}
