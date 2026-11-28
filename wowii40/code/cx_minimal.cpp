// cx_minimal: hunt for a p=2 bipartite counterexample.
// FACT (see BOARD R1 counterexample): a bipartite counterexample with p=2 is exactly a balanced bipartite graph on m+m vertices
// with NO induced forest on m+2 vertices (f=m+1) and NO Hamiltonian path.  Both "f<=m+1" and "traceable" are monotone
// under adding X-Y edges, so it suffices to look at EDGE-MINIMAL graphs with f<=m+1.
// This program starts from K_{m,m} (optionally with a random set of edges pre-deleted with bias), deletes edges in random
// order whenever f stays <= m+1 (one pass suffices by monotonicity), then computes p of the edge-minimal graph.
// usage: cx_minimal m runs seed [mode]   mode 0: uniform random order; mode 1: order biased to strip a few vertices first
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[26];
static vector<unsigned char> acyc, mm; static vector<unsigned> EE;
bool hasForest(int target){ // exists induced forest with >= target vertices ?
  size_t N=(size_t)1<<n; acyc[0]=1;
  for(unsigned S=1;S<N;S++){
    int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0;
    if(acyc[S] && __builtin_popcount(S)>=target) return true;
  }
  return false;
}
int pathcover(){ size_t N=(size_t)1<<n; mm[0]=0;EE[0]=0;
  for(unsigned S=1;S<N;S++){ int best=99; unsigned e=0;
    for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&EE[U])? mm[U]:mm[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;}
    mm[S]=best;EE[S]=e; }
  return mm[N-1]; }
int main(int argc,char**argv){
  m=atoi(argv[1]); n=2*m; int runs=atoi(argv[2]); mt19937_64 rng(atoll(argv[3])); int mode=argc>4?atoi(argv[4]):0;
  acyc.assign((size_t)1<<n,0); mm.assign((size_t)1<<n,0); EE.assign((size_t)1<<n,0);
  for(int r=0;r<runs;r++){
    for(int i=0;i<n;i++)adj[i]=0; for(int i=0;i<m;i++)for(int j=m;j<n;j++){adj[i]|=1u<<j;adj[j]|=1u<<i;}
    vector<pair<int,int>> ed; for(int i=0;i<m;i++)for(int j=m;j<n;j++)ed.push_back({i,j});
    shuffle(ed.begin(),ed.end(),rng);
    if(mode==1){ vector<double> w(n); for(auto&x:w)x=(rng()%1000)/1000.0; // edges at "light" vertices first
      stable_sort(ed.begin(),ed.end(),[&](auto&a,auto&b){return min(w[a.first],w[a.second])<min(w[b.first],w[b.second]);}); }
    int E=m*m;
    for(auto&e:ed){ int i=e.first,j=e.second; adj[i]^=1u<<j;adj[j]^=1u<<i;
      if(hasForest(m+2)){adj[i]^=1u<<j;adj[j]^=1u<<i;} else E--; }
    int p=pathcover(); int mn=99,mx=0; for(int i=0;i<n;i++){int d=__builtin_popcount(adj[i]); mn=min(mn,d);mx=max(mx,d);}
    string s; s+=(char)(n+63); int k=0,v=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ v=v*2+((adj[i]>>j)&1); if(++k%6==0){s+=(char)(v+63);v=0;} } if(k%6){ v<<=(6-k%6); s+=(char)(v+63);}
    printf("%s m=%d edges=%d mindeg=%d maxdeg=%d p=%d%s\n",s.c_str(),m,E,mn,mx,p,p>=2?"  <<<<< COUNTEREXAMPLE CANDIDATE (verify!)":""); fflush(stdout);
  }
}
