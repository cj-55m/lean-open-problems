// hamlayer_enum: read bicoloured graph6 (genbg m m: vertices 0..m-1 = X, m..2m-1 = Y) from stdin.
// keep graphs with f = m+1 (no induced forest on m+2 vertices). For each print:
// g6 E min=<edge-minimal 0/1> hc=<hamiltonian cycle> lac=<ham path between EVERY x in X,y in Y> nlac=<#non-laceable pairs> degs
// usage: hamlayer_enum m [onlymin]
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16];
static unsigned char acyc[1<<16]; static unsigned short dp[1<<16];
bool hasForest(int target){ unsigned N=1u<<n; acyc[0]=1;
  for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0;
    if(acyc[S] && __builtin_popcount(S)>=target) return true; }
  return false; }
// ends[s] = bitmask of v such that Ham path s..v exists
unsigned endsFrom(int s){ unsigned N=1u<<n; // dp[S]= set of ends of paths from s covering exactly S (S contains s)
  for(unsigned S=0;S<N;S++)dp[S]=0; dp[1u<<s]=1u<<s;
  for(unsigned S=1;S<N;S++){ unsigned e=dp[S]; if(!e)continue; for(unsigned t=e;t;t&=t-1){int v=__builtin_ctz(t); for(unsigned u=adj[v]&~S;u;u&=u-1){int w=__builtin_ctz(u); dp[S|(1u<<w)]|=1u<<w;}}}
  return dp[N-1]; }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; int onlymin=argc>2?atoi(argv[2]):0; char buf[256];
  unsigned XM=(1u<<m)-1, YM=((1u<<n)-1)^XM;
  while(fgets(buf,256,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    bool ok=true; for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++) if(((i<m)==(j<m)) && __builtin_popcount(adj[i]&adj[j])<2) ok=false;
    if(!ok)continue; if(hasForest(m+2))continue;
    int mn=1; int E=0; for(int i=0;i<m;i++)E+=__builtin_popcount(adj[i]);
    for(int i=0;i<m&&mn;i++)for(unsigned t=adj[i];t&&mn;t&=t-1){int j=__builtin_ctz(t); adj[i]^=1u<<j;adj[j]^=1u<<i; if(!hasForest(m+2))mn=0; adj[i]^=1u<<j;adj[j]^=1u<<i;}
    if(onlymin&&!mn)continue;
    int nl=0,hc=0; for(int s=0;s<m;s++){ unsigned e=endsFrom(s); nl+=__builtin_popcount(YM&~e); if(e&adj[s])hc=1; }
    buf[strcspn(buf,"\n")]=0; printf("%s E=%d min=%d hc=%d nlac=%d degs=",buf,E,mn,hc,nl);
    vector<int>dx,dy; for(int i=0;i<m;i++)dx.push_back(__builtin_popcount(adj[i])); for(int i=m;i<n;i++)dy.push_back(__builtin_popcount(adj[i])); sort(dx.begin(),dx.end());sort(dy.begin(),dy.end());
    for(int d:dx)printf("%d",d); printf("|"); for(int d:dy)printf("%d",d); printf("\n"); }
}
