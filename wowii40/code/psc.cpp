// psc: reads graph6 (n<=20; general graphs) from stdin; prints the graphs with p(G) > sc(G)
// where sc = max over S (S may be empty, G-S nonempty) of c(G-S)-|S|   (the "scattering-strict" class of H1/H2),
// with n, p, sc, f (max induced forest), b (max induced bipartite), slack = 2f-(p+b+1), and 2-connectivity flag.
// usage: geng -C -b n | ./psc      (final line: COUNT total inclass minslack)
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned reach[1<<20]; static signed char cov[1<<20];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){
  char line[128]; long cnt=0,cin_=0; int ms=99;
  while(fgets(line,128,stdin)){
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++;
    reach[0]=0; for(unsigned S=1;S<=full;S++){ if(!(S&(S-1))){reach[S]=S;continue;} unsigned r=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; }
    if(reach[full]) continue; // p=1 <= sc
    int sc=-99; bool twoconn=true;
    for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int cc=comps(S); int v=cc-(n-c); if(v>sc) sc=v; if(c==n-1&&cc>1) twoconn=false; }
    cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(reach[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    int p=cov[full]; if(p<=sc) continue;
    int f=0,b=0; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>f && edges(S)==c-comps(S)) f=c; if(c>b && bip(S)) b=c;}
    int s=2*f-(p+b+1); cin_++; if(s<ms)ms=s;
    printf("INCLASS n=%d p=%d sc=%d f=%d b=%d slack=%d twoconn=%d %s",n,p,sc,f,b,s,(int)twoconn,line);
    if(s<0) printf("COUNTEREXAMPLE %s",line);
  }
  printf("COUNT %ld %ld %d\n",cnt,cin_,ms);
}
