// random HP families 7 sets on 8 elements (incidence-minimal by random deletion from the full family): check P1 at every v
#include <bits/stdc++.h>
using namespace std; int k=7,m=8; int pc(int x){return __builtin_popcount(x);}
bool HP(const vector<int>&A){ for(int S=0;S<(1<<m);S++){int c=0; for(int a:A) if(pc(a&~S)<=1) c++; if(c>pc(S)) return false;} return true;}
bool P1(const vector<int>&A,int v){ vector<int> deg(m,0),par(m); iota(par.begin(),par.end(),0);
  auto find=[&](int z){while(par[z]!=z) z=par[z]; return z;};
  function<bool(int)> rec=[&](int t)->bool{ if(t==k) return true; for(int x=0;x<m;x++) if(A[t]>>x&1) for(int y=x+1;y<m;y++) if(A[t]>>y&1){
     int cx=x==v?1:2, cy=y==v?1:2; if(deg[x]>=cx||deg[y]>=cy) continue; int rx=find(x),ry=find(y); if(rx==ry) continue;
     par[rx]=ry; deg[x]++;deg[y]++; bool r=rec(t+1); par[rx]=rx; deg[x]--;deg[y]--; if(r) return true;} return false;};
  return rec(0);}
int main(int argc,char**argv){ mt19937 rng(atoi(argv[1])); int N=atoi(argv[2]); long long fam=0,fail=0;
  for(int it=0;it<N;it++){ vector<int> A(k,(1<<m)-1); vector<pair<int,int>> inc; for(int t=0;t<k;t++) for(int b=0;b<m;b++) inc.push_back({t,b}); shuffle(inc.begin(),inc.end(),rng);
    for(auto [t,b]:inc){ A[t]&=~(1<<b); if(!HP(A)) A[t]|=1<<b; }
    fam++; for(int v=0;v<m;v++) if(!P1(A,v)) {fail++; for(int a:A) printf("%d ",a); printf("v=%d FAIL\n",v);} }
  printf("random incidence-minimal 7x8 HP families=%lld P1 failures=%lld\n",fam,fail);}
