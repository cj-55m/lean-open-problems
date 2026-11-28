// hamlayer_pnured [verbose]: deletion-reducibility for (**) p+nu<=f.  g(H)=p(H)+nu(H) for induced subgraphs H (all subsets via DP).
// base(G): p <= n-2nu+1 (then p+nu <= alpha+1 <= f).  Otherwise look for the smallest nonempty S with g(G-S) >= g(G) (then f(G)>=f(G-S)>=g(G-S)>=g(G) by induction).
// reports histogram of min |S| ("B"=base, "X"=no such S).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; static unsigned char mm[1<<16],nuS[1<<16]; static unsigned short EE[1<<16];
int main(int argc,char**argv){ int verbose=argc>1?atoi(argv[1]):0; char buf[512]; long G=0,printed=0; map<int,long> h;
  while(fgets(buf,512,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned N=1u<<n; mm[0]=0; EE[0]=0; nuS[0]=0;
    for(unsigned S=1;S<N;S++){ int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&EE[U])? mm[U]:mm[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;} mm[S]=best;EE[S]=e;
      int v=__builtin_ctz(S); unsigned U=S^(1u<<v); int b2=nuS[U]; for(unsigned t=adj[v]&U;t;t&=t-1){int w=__builtin_ctz(t); int c=1+nuS[U^(1u<<w)]; if(c>b2)b2=c;} nuS[S]=b2; }
    int pc=mm[N-1], nu=nuS[N-1], g=pc+nu; G++; if(pc<=n-2*nu+1){h[-1]++;continue;}
    int best=99; for(unsigned S=1;S<N-1;S++){ if(mm[S]+nuS[S]>=g){ int d=n-__builtin_popcount(S); if(d<best)best=d; } }
    h[best]++; if(verbose&&best>=verbose&&printed<5){printed++; buf[strcspn(buf,"\n")]=0; printf("HARD %s p=%d nu=%d minS=%d\n",buf,pc,nu,best);} }
  printf("graphs=%ld | min|S| hist (-1=base, 99=none):",G); for(auto&x:h)printf(" %d:%ld",x.first,x.second); printf("\n"); }
