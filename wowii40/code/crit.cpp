// crit: reads graph6 (n<=16), prints graphs that are "f-edge-critical": f(G-e)=f(G)+1 for EVERY edge e
// (in a minimal counterexample to WOWII-40 every non-bridge edge has this property), with n,m,f,b,p,slack,
// and flag vflat = [f(G-v)=f(G) for all v].  usage: geng -C [-b] n | ./crit
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned reach[1<<16]; static signed char cov[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(){ char line[128]; long cnt=0,cc=0;
  while(fgets(line,128,stdin)){
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++;
    // forest sets list: all S with G[S] forest-or-unicyclic? simpler: f, and for each edge uv: exists S containing u,v with |S|=f+1 and edges(S)-1 == |S|-comps(S-e)
    int f=0; vector<unsigned> cand; // sets of size with edges(S)==c-comps(S)+1 (exactly one independent cycle)
    static signed char cyc[1<<16];
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); cyc[S]=edges(S)-c+comps(S); if(cyc[S]==0&&c>f)f=c;}
    // edge e=uv critical iff exists S, |S|=f+1, cyc[S]==1, and S-e is forest i.e. e on the unique cycle: cyc of S with e removed = 0 <=> e is not a bridge of G[S]
    // e is on the cycle iff removing e keeps comps the same.
    bool allcrit=true; bool vflat=true;
    for(int v=0;v<n&&vflat;v++){ bool ok=false; for(unsigned S=1;S<=full;S++) if(!((S>>v)&1) && cyc[S]==0 && __builtin_popcount(S)==f){ok=true;break;} if(!ok)vflat=false; }
    for(int u=0;u<n&&allcrit;u++)for(unsigned t=adj[u]>>(u+1)<<(u+1);t&&allcrit;t&=t-1){int v=__builtin_ctz(t); bool ok=false;
      for(unsigned S=1;S<=full&&!ok;S++){ if(cyc[S]!=1||__builtin_popcount(S)!=f+1||!((S>>u)&1)||!((S>>v)&1)) continue;
        int c0=comps(S); adj[u]^=1u<<v; adj[v]^=1u<<u; int c1=comps(S); adj[u]^=1u<<v; adj[v]^=1u<<u; if(c1==c0) ok=true; }
      if(!ok) allcrit=false; }
    if(!allcrit) continue;
    reach[0]=0; for(unsigned S=1;S<=full;S++){ if(!(S&(S-1))){reach[S]=S;continue;} unsigned r=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; }
    int p=1; if(!reach[full]){ cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(reach[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;} p=cov[full]; }
    int b=0; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>b&&bip(S))b=c;}
    cc++; printf("CRIT n=%d m=%d f=%d b=%d p=%d slack=%d vflat=%d %s",n,edges(full),f,b,p,2*f-p-b-1,(int)vflat,line);
  }
  printf("COUNT %ld %ld\n",cnt,cc);
}
