// hamlayer_pnu [verbose]: stdin bipartite graphs graph6 (n<=16). Tests (**): p(G) + nu(G) <= f(G)   (nu = matching number).
// prints histogram of f - p - nu and, for bipartite conj 40 comparison, of 2f - n - p - 1.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; static unsigned char acyc[1<<16],mm[1<<16],nuS[1<<16]; static unsigned short EE[1<<16];
int main(int argc,char**argv){ int verbose=argc>1?atoi(argv[1]):0; char buf[512]; long G=0,fail=0,printed=0; map<int,long> h;
  while(fgets(buf,512,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned N=1u<<n; acyc[0]=1; mm[0]=0; EE[0]=0; nuS[0]=0; int f=0;
    for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0; if(acyc[S]){int c=__builtin_popcount(S); if(c>f)f=c;}
      int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&EE[U])? mm[U]:mm[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;} mm[S]=best;EE[S]=e;
      int v=__builtin_ctz(S); unsigned U=S^(1u<<v); int b2=nuS[U]; for(unsigned t=adj[v]&U;t;t&=t-1){int w=__builtin_ctz(t); int c=1+nuS[U^(1u<<w)]; if(c>b2)b2=c;} nuS[S]=b2; }
    int pc=mm[N-1], nu=nuS[N-1]; G++; h[f-pc-nu]++; if(pc+nu>f){fail++; if(verbose&&printed<verbose){printed++; buf[strcspn(buf,"\n")]=0; printf("FAIL %s p=%d nu=%d f=%d\n",buf,pc,nu,f);} } }
  printf("graphs=%ld fail(p+nu>f)=%ld | f-p-nu hist:",G,fail); for(auto&x:h)printf(" %d:%ld",x.first,x.second); printf("\n"); }
