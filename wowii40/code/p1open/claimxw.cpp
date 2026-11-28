// claimxw.cpp: Claim XW on all star-systems (n points, n-1 labels):
//  v in B, W nonempty subset of B-v. If there is no tight K (|K|>=2) with W subset K subset B-v, then some rainbow Ham path from v ends in W.
//  (W={w}: Claim X.  W=B-v: P1 at v unless B-v is tight.)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; bool tight[1<<10]; bool supt[1<<10];
long long cstar=0,hyp=0,fail=0,tot=0; int shown=0; u32 E[8];
void computeE(){ for(int a=0;a<n;a++){ E[a]=0; static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
    vector<array<int,3>> st; st.push_back({1<<a,a,0}); seen[1<<a][a][0]=1;
    while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1){E[a]|=1u<<e; continue;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } } } }
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); tight[J]=false; if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1) return; tight[J]=(c==s-1); }
  cstar++; computeE();
  for(int v=0;v<n;v++){ u32 R=full&~(1u<<v);
    // supt[W] = exists tight K with W subset K subset R
    for(u32 W=R;;W=(W-1)&R){ bool s=tight[W]; if(!s){ u32 rest=R&~W; while(rest&&!s){int b=__builtin_ctz(rest); rest&=rest-1; if(supt[W|(1u<<b)])s=true;} } supt[W]=s; if(W==0)break; }
    for(u32 W=R;W;W=(W-1)&R){ tot++; if(supt[W])continue; hyp++; if(!(E[v]&W)){fail++; if(shown++<15){printf("XWFAIL n=%d v=%d W=%x:",n,v,W); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}} } } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld (v,W) total=%lld with XW-hyp=%lld XW-fail=%lld\n",n,cstar,tot,hyp,fail); }
