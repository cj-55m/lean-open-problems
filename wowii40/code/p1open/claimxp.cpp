// claimxp.cpp: Claim X+ on ALL families (n points, n-1 labels of size>=2; star NOT assumed):
//  v != w.  Hyp+(v,w): f(K) >= |K| for every K with w in K, v notin K, |K|>=2;  f(K) >= |K|-1 for every K containing v and w.
//  (no condition on sets avoiding w).  Claim: rainbow Ham path from v to w.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; int f[1<<10];
long long fam=0,hyp=0,fail=0,nonstar_hyp=0; int shown=0;
bool path(int v,int w){ static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
    vector<array<int,3>> st; st.push_back({1<<v,v,0}); seen[1<<v][v][0]=1;
    while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1){ if(e==w) return true; continue;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1; if(b==w && (vis|(1<<b))!=(1<<n)-1) continue;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } } return false; }
void process(){ fam++; u32 full=(1u<<n)-1; bool star=true;
  for(u32 J=0;J<=full;J++){ int s=__builtin_popcount(J); int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; f[J]=c; if(s>=2&&c<s-1) star=false; }
  for(int v=0;v<n;v++)for(int w=0;w<n;w++) if(v!=w){ bool h=true;
    for(u32 K=1;K<=full&&h;K++){ int s=__builtin_popcount(K); if(s<2||!((K>>w)&1))continue; if((K>>v)&1){ if(f[K]<s-1)h=false; } else if(f[K]<s) h=false; }
    if(!h)continue; hyp++; if(!star)nonstar_hyp++;
    if(!path(v,w)){fail++; if(shown++<15){printf("X+FAIL n=%d v=%d w=%d star=%d:",n,v,w,(int)star); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}} } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d families=%lld Hyp+ instances=%lld (of which non-star: %lld) X+ failures=%lld\n",n,fam,hyp,nonstar_hyp,fail); }
