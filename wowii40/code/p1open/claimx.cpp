// claimx.cpp: test Claim X on all star-systems with n points, n-1 labels.
// X: v != w and no tight K (|K|>=2) with w in K, v not in K  ==>  rainbow Ham path from v to w.
// Also X2: v != w and no tight K (|K|>=2, K != B) containing w  ==> E(v,w)   (weaker claim)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; bool tight[1<<10];
long long cstar=0,hx=0,fx=0,hx2=0,fx2=0,pairs=0,epairs=0; int shown=0; u32 E[8];
void computeE(){ for(int a=0;a<n;a++){ E[a]=0; static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
    vector<array<int,3>> st; st.push_back({1<<a,a,0}); seen[1<<a][a][0]=1;
    while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1){E[a]|=1u<<e; continue;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } } } }
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); tight[J]=false; if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1) return; tight[J]=(c==s-1); }
  cstar++; computeE();
  for(int v=0;v<n;v++)for(int w=0;w<n;w++) if(v!=w){ pairs++; bool e=(E[v]>>w)&1; if(e)epairs++;
    bool h=true,h2=true; for(u32 K=1;K<full;K++) if(tight[K]&&((K>>w)&1)){ h2=false; if(!((K>>v)&1)) h=false; }
    if(h){hx++; if(!e){fx++; if(shown++<20){printf("XFAIL n=%d v=%d w=%d:",n,v,w); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}}}
    if(h2){hx2++; if(!e){fx2++;}} } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld ordered pairs=%lld E-pairs=%lld | X-hyp=%lld X-fail=%lld | X2-hyp=%lld X2-fail=%lld\n",n,cstar,pairs,epairs,hx,fx,hx2,fx2); }
