// hamlayer_pairs: for graphs in class C_m (g6 first token, X=0..m-1,Y=m..2m-1) compute "bad" cross pairs (x,y):
// some induced forest on m+1 vertices avoids both  <=> G-x-y not in C_{m-1}.
// Reports per graph: #bad pairs, #bad adjacent pairs, #pairs (x,y) not closed by the 1-step induction:
//   closed(x,y) :<=> good(x,y) or exists y1 in N(x)-y good(x,y1) or exists x1 in N(y)-x good(x1,y)
// also: same-class forests only? prints the multiset of |F cap X| over max forests.
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16]; static unsigned char acyc[1<<16];
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; int verbose=argc>2?atoi(argv[2]):0; char buf[512]; long G=0,Gbad=0,Gunclosed=0,Gadjbad=0, GnoGoodAdj=0; map<int,long> hist;
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned N=1u<<n, XM=(1u<<m)-1; bool bad[16][16]; memset(bad,0,sizeof bad); acyc[0]=1; int mixed=0;
    for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0;
      if(acyc[S]&&__builtin_popcount(S)==m+1){ unsigned T=(N-1)^S; int a=__builtin_popcount(S&XM); if(a!=1&&a!=m)mixed++; hist[min(a,m+1-a)]++;
        for(unsigned t=T&XM;t;t&=t-1)for(unsigned u=T&~XM;u;u&=u-1)bad[__builtin_ctz(t)][__builtin_ctz(u)]=1; } }
    int nb=0,nab=0,unc=0,goodadj=0;
    for(int x=0;x<m;x++)for(int y=m;y<n;y++){ bool a=(adj[x]>>y)&1; if(bad[x][y]){nb++; if(a)nab++;} else if(a)goodadj++;
      bool cl=!bad[x][y]; for(unsigned t=adj[x];t&&!cl;t&=t-1){int y1=__builtin_ctz(t); if(y1!=y&&!bad[x][y1])cl=1;}
      for(unsigned t=adj[y];t&&!cl;t&=t-1){int x1=__builtin_ctz(t); if(x1!=x&&!bad[x1][y])cl=1;}
      if(!cl)unc++; }
    G++; if(nb)Gbad++; if(nab)Gadjbad++; if(unc)Gunclosed++; if(!goodadj)GnoGoodAdj++;
    if(verbose&&(unc||!goodadj)){buf[strcspn(buf," \n")]=0; printf("%s bad=%d adjbad=%d unclosed=%d goodadj=%d mixedF=%d\n",buf,nb,nab,unc,goodadj,mixed);} }
  printf("m=%d graphs=%ld withBadPair=%ld withBadAdjPair=%ld withUnclosedPair=%ld noGoodAdjPair=%ld  forest-shape hist(min side size):",m,G,Gbad,Gadjbad,Gunclosed,GnoGoodAdj);
  for(auto&h:hist)printf(" %d:%ld",h.first,h.second); printf("\n"); }
