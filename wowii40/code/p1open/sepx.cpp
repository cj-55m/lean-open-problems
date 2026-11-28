// sepx.cpp: refine Claim X. For star-systems and unordered pairs {v,w}: predicates on separating tight sets
//  A: exist tight K (w in, v out) and tight K' (v in, w out);  B: A with K,K' disjoint;  C: A with K u K' = B;  D: A with both.
//  Table: predicate x [E(v,w) holds / fails].
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; bool tight[1<<10]; u32 E[8];
long long cnt[2][5]; long long cstar=0; int shown=0;
void computeE(){ for(int a=0;a<n;a++){ E[a]=0; static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
    vector<array<int,3>> st; st.push_back({1<<a,a,0}); seen[1<<a][a][0]=1;
    while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1){E[a]|=1u<<e; continue;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } } } }
void process(){ u32 full=(1u<<n)-1; vector<u32> T;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); tight[J]=false; if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1) return; tight[J]=(c==s-1); if(tight[J]&&J!=full)T.push_back(J);}
  cstar++; computeE();
  for(int v=0;v<n;v++)for(int w=v+1;w<n;w++){ bool e=(E[v]>>w)&1; bool a=false,b=false,c=false,d=false;
    for(u32 K:T) if(((K>>w)&1)&&!((K>>v)&1)) for(u32 K2:T) if(((K2>>v)&1)&&!((K2>>w)&1)){ a=true; bool dj=!(K&K2), un=((K|K2)==full); if(dj)b=true; if(un)c=true; if(dj&&un)d=true; }
    cnt[e][0]++; cnt[e][1]+=a; cnt[e][2]+=b; cnt[e][3]+=c; cnt[e][4]+=d;
    if(!e&&!b&&shown++<8){printf("nonE without disjoint separators n=%d v=%d w=%d:",n,v,w); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");} } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld\n  nonE pairs: total=%lld A=%lld B=%lld C=%lld D=%lld\n  E pairs:    total=%lld A=%lld B=%lld C=%lld D=%lld\n",n,cstar,cnt[0][0],cnt[0][1],cnt[0][2],cnt[0][3],cnt[0][4],cnt[1][0],cnt[1][1],cnt[1][2],cnt[1][3],cnt[1][4]); }
