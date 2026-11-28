// Referee 2 (R2): independent re-implementation of the finite check behind "Theorem S" (P1 for |T|<=k).
// Families = multiplicity vectors mu over nonempty types tau ⊆ T, with 2<=|A_t|<=k+1, mu(singleton)<=1.
// HP decided via: for all nonempty T', |A(T')| - nu(T') >= |T'| (nu = max packing of restricted types).
// For each HP family: for every present type, need path system with an element of that type of degree<=1.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;
int K, NT;
struct Stat{ unsigned long long fam=0,hp=0,srch=0,fail=0; };
struct Ctx{
  int mu[64]; int used[8]; Stat st;
  int etype[40]; int ne; int deg[40]; int comp[40]; int vElem; int choice[8][2];
  bool dfs(int t){
    if(t==K) return true;
    int cand[40], nc=0;
    for(int e=0;e<ne;e++){ if(!(etype[e]>>t&1)) continue; if(deg[e]>=2) continue; if(e==vElem && deg[e]>=1) continue;
      // symmetry: skip if previous element same type, both untouched, neither is v
      if(e>0 && etype[e-1]==etype[e] && deg[e]==0 && deg[e-1]==0 && e!=vElem && e-1!=vElem) { 
        // allow at most two untouched reps per type (need possibly two for the same t)
        if(e>1 && etype[e-2]==etype[e] && deg[e-2]==0 && e-2!=vElem) continue;
      }
      cand[nc++]=e; }
    for(int i=0;i<nc;i++) for(int j=i+1;j<nc;j++){
      int a=cand[i], b=cand[j]; if(comp[a]==comp[b]) continue;
      int ca=comp[a], cb=comp[b]; int saved[40]; memcpy(saved,comp,sizeof(int)*ne);
      for(int e=0;e<ne;e++) if(comp[e]==cb) comp[e]=ca;
      deg[a]++; deg[b]++; choice[t][0]=a; choice[t][1]=b;
      if(dfs(t+1)) return true;
      deg[a]--; deg[b]--; memcpy(comp,saved,sizeof(int)*ne);
    }
    return false;
  }
  bool search(int v){ vElem=v; for(int e=0;e<ne;e++){deg[e]=0;comp[e]=e;} st.srch++; return dfs(0); }
  bool hpcheck(){
    for(int Tp=1;Tp<=NT;Tp++){
      int A=0; unsigned avail=0;
      for(int ty=1;ty<=NT;ty++) if(mu[ty] && (ty&Tp)){ A+=mu[ty]; avail|=1u<<(ty&Tp); }
      int sz=__builtin_popcount(Tp);
      if(A>=2*sz) continue;
      // nu = max number of pairwise disjoint available restricted types inside Tp
      int best[32]; best[0]=0;
      for(int U=(Tp&-Tp); ; ){ // iterate submasks of Tp in increasing order
        int low=U&-U; int b=best[U^low]; int rest=U^low;
        for(int R=rest;;R=(R-1)&rest){ if(avail>>(R|low)&1){ int c=1+best[rest^R]; if(c>b)b=c; } if(R==0)break; }
        best[U]=b;
        if(U==Tp)break; U=((U|~Tp)+1)&Tp;
      }
      if(A-best[Tp]<sz) return false;
    }
    return true;
  }
  void leaf(){
    for(int t=0;t<K;t++) if(used[t]<2) return;
    st.fam++;
    if(!hpcheck()) return;
    st.hp++;
    ne=0; for(int ty=1;ty<=NT;ty++) for(int c=0;c<mu[ty];c++) etype[ne++]=ty;
    if(!search(-1)){ st.fail++; report("nosystem",-1); return; }
    if(!verify(-1)){ st.fail++; report("badwitness0",-1); return; }
    unsigned covered=0; for(int e=0;e<ne;e++) if(deg[e]<=1) covered|=1u<<etype[e];
    for(int ty=1;ty<=NT;ty++) if(mu[ty] && !(covered>>ty&1)){
      int v=-1; for(int e=0;e<ne;e++) if(etype[e]==ty) v=e; // last element of the type
      if(!search(v)){ st.fail++; report("noP1",ty); }
      else { // verify witness independently
        if(!verify(v)){ st.fail++; report("badwitness",ty);} }
    }
  }
  bool verify(int v){
    int d[40]={0}; int par[40]; for(int e=0;e<ne;e++)par[e]=e;
    function<int(int)> fd=[&](int x){return par[x]==x?x:par[x]=fd(par[x]);};
    for(int t=0;t<K;t++){ int a=choice[t][0],b=choice[t][1]; if(a==b) return false;
      if(!(etype[a]>>t&1)||!(etype[b]>>t&1)) return false; d[a]++;d[b]++; int ra=fd(a),rb=fd(b); if(ra==rb) return false; par[ra]=rb; }
    for(int e=0;e<ne;e++) if(d[e]>2) return false;
    if(v>=0 && d[v]>1) return false; return true;
  }
  void report(const char*what,int ty){ static mutex m; lock_guard<mutex> g(m); printf("FAIL %s type=%d mu:",what,ty); for(int t=1;t<=NT;t++) printf(" %d",mu[t]); printf("\n"); fflush(stdout);}  
  void rec(int ty){
    if(ty>NT){ leaf(); return; }
    int cap=K+1; for(int t=0;t<K;t++) if(ty>>t&1) cap=min(cap,K+1-used[t]);
    if(!(ty&(ty-1))) cap=min(cap,1);
    for(int m=0;m<=cap;m++){ mu[ty]=m; for(int t=0;t<K;t++) if(ty>>t&1) used[t]+=m; rec(ty+1); for(int t=0;t<K;t++) if(ty>>t&1) used[t]-=m; }
    mu[ty]=0;
  }
};
int main(int argc,char**argv){
  K=atoi(argv[1]); int nth=argc>2?atoi(argv[2]):1; NT=(1<<K)-1;
  // prefixes: multiplicities of the first PRE types
  int PRE=min(NT, K>=5?6:2);
  vector<vector<int>> pre; {
    vector<int> cur(PRE+1,0); function<void(int)> g=[&](int ty){ if(ty>PRE){pre.push_back(cur);return;} int cap=(ty&(ty-1))?K+1:1; for(int m=0;m<=cap;m++){cur[ty]=m; g(ty+1);} cur[ty]=0;}; g(1); }
  atomic<size_t> next(0); vector<Stat> res(nth); vector<thread> th;
  for(int i=0;i<nth;i++) th.emplace_back([&,i]{ Ctx c; memset(c.mu,0,sizeof c.mu);
    for(;;){ size_t j=next++; if(j>=pre.size())break; memset(c.used,0,sizeof c.used); bool ok=true;
      for(int ty=1;ty<=PRE;ty++){ c.mu[ty]=pre[j][ty]; for(int t=0;t<K;t++) if(ty>>t&1){ c.used[t]+=pre[j][ty]; if(c.used[t]>K+1) ok=false; } }
      if(ok) c.rec(PRE+1); }
    res[i]=c.st; });
  for(auto&t:th)t.join();
  Stat s; for(auto&r:res){s.fam+=r.fam;s.hp+=r.hp;s.srch+=r.srch;s.fail+=r.fail;}
  printf("K=%d families=%llu HP=%llu searches=%llu failures=%llu\n",K,s.fam,s.hp,s.srch,s.fail);
}
