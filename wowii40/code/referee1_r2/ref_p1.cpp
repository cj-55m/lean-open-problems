// Referee 1 independent re-implementation of the P1 enumeration for |T| = k (Theorem S of konig_pure_form.md).
// Families: multiplicity vector over nonempty types (subsets of T); 2 <= |A_t| <= k+1; singleton types multiplicity <= 1.
// HP by Lemma H with brute-force packing; path systems by endpoint-array search (no component ids).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
static int K, NT;
struct St {
  int mu[32]; int sz[5];
  int typ[32], nB; int deg[32], cap[32], other[32];
  long long total=0, nhp=0, fail=0, searches=0;
  vector<int> tr;
  int pack(int idx, int used){ // max number of pairwise disjoint traces from tr[idx..]
    int best=0; for(int i=idx;i<(int)tr.size();i++) if(!(tr[i]&used)){ int v=1+pack(i+1,used|tr[i]); if(v>best)best=v; } return best; }
  bool hp(){
    for(int Tp=1;Tp<=NT;Tp++){ int A=0; bool seen[32]={0}; tr.clear();
      for(int ty=1;ty<=NT;ty++) if(mu[ty] && (ty&Tp)){ A+=mu[ty]; int x=ty&Tp; if(!seen[x]){seen[x]=1;tr.push_back(x);} }
      if(A - pack(0,0) < __builtin_popcount(Tp)) return false; }
    return true; }
  bool dfs(int t){
    if(t==K) return true;
    for(int a=0;a<nB;a++){ if(!((typ[a]>>t)&1) || deg[a]>=cap[a]) continue;
      for(int b=a+1;b<nB;b++){ if(!((typ[b]>>t)&1) || deg[b]>=cap[b]) continue;
        // a,b are path ends (deg<=1 since cap<=2). same path iff other[a]==b
        if(other[a]==b) continue;
        int ea=other[a], eb=other[b];
        other[ea]=eb; other[eb]=ea; deg[a]++; deg[b]++;
        if(dfs(t+1)) return true;
        deg[a]--; deg[b]--; other[ea]=a; other[a]=ea; other[eb]=b; other[b]=eb;
      } }
    return false; }
  bool solve(){ for(int i=0;i<nB;i++){deg[i]=0; other[i]=i;} searches++; return dfs(0); }
  void leaf(){
    for(int t=0;t<K;t++) if(sz[t]<2) return;
    total++;
    if(!hp()) return; nhp++;
    nB=0; for(int ty=NT;ty>=1;ty--) for(int j=0;j<mu[ty];j++) typ[nB++]=ty;
    for(int i=0;i<nB;i++) cap[i]=2;
    if(!solve()){ fail++; 
      #pragma omp critical
      { printf("P-FAIL:"); for(int ty=1;ty<=NT;ty++)printf(" %d",mu[ty]); printf("\n"); }
      return; }
    bool ok[32]={0}; for(int i=0;i<nB;i++) if(deg[i]<=1) ok[typ[i]]=1;
    for(int i=0;i<nB;i++){ if(i>0 && typ[i]==typ[i-1]) continue; if(ok[typ[i]]) continue;
      cap[i]=1; bool r=solve(); cap[i]=2;
      if(!r){ fail++;
        #pragma omp critical
        { printf("P1-FAIL type %d:",typ[i]); for(int ty=1;ty<=NT;ty++)printf(" %d",mu[ty]); printf("\n"); } } }
  }
  // enumerate types in DECREASING index order (different from the original program)
  void gen(int ty){
    if(ty==0){ leaf(); return; }
    int mx=K+1; for(int t=0;t<K;t++) if((ty>>t)&1) mx=min(mx, K+1-sz[t]);
    if(__builtin_popcount(ty)==1) mx=min(mx,1);
    for(int s=0;s<=mx;s++){ mu[ty]=s; for(int t=0;t<K;t++) if((ty>>t)&1) sz[t]+=s; gen(ty-1); for(int t=0;t<K;t++) if((ty>>t)&1) sz[t]-=s; }
    mu[ty]=0; }
};
int main(int argc,char**argv){ K=atoi(argv[1]); NT=(1<<K)-1; int depth = argc>2? atoi(argv[2]) : 0;
  // collect prefixes
  vector<array<int,32>> pre; { St s; memset(s.mu,0,sizeof s.mu); memset(s.sz,0,sizeof s.sz);
    function<void(int)> g=[&](int ty){ if(ty==NT-depth || ty==0){ array<int,32> a; for(int i=0;i<32;i++)a[i]=s.mu[i]; pre.push_back(a); return; }
      int mx=K+1; for(int t=0;t<K;t++) if((ty>>t)&1) mx=min(mx, K+1-s.sz[t]); if(__builtin_popcount(ty)==1) mx=min(mx,1);
      for(int x=0;x<=mx;x++){ s.mu[ty]=x; for(int t=0;t<K;t++) if((ty>>t)&1) s.sz[t]+=x; g(ty-1); for(int t=0;t<K;t++) if((ty>>t)&1) s.sz[t]-=x; } s.mu[ty]=0; };
    g(NT); }
  long long total=0,nhp=0,fail=0,searches=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:total,nhp,fail,searches)
  for(size_t i=0;i<pre.size();i++){ St s; memset(s.mu,0,sizeof s.mu); memset(s.sz,0,sizeof s.sz);
    for(int ty=1;ty<=NT;ty++){ s.mu[ty]=pre[i][ty]; for(int t=0;t<K;t++) if((ty>>t)&1) s.sz[t]+=s.mu[ty]; }
    s.gen(NT-depth);
    total+=s.total; nhp+=s.nhp; fail+=s.fail; searches+=s.searches; }
  printf("REF k=%d prefixes=%zu families=%lld HP=%lld searches=%lld failures=%lld\n",K,pre.size(),total,nhp,searches,fail); }
