// star_enum.cpp (R3 p1-cycle-opening). Ham form of P1.
// star-system: B=[n], labels A_1..A_{n-1} (subsets of size>=2), f(J)=#{t:|A_t&J|>=2} >= |J|-1 for all J.
// Enumerates all multisets of n-1 subsets; for each star-system: checks Ham path from every v (P1-Ham),
// computes G(v) = labels t containing v meeting no tight J subset of B-v twice; reports "bad" (system,v) with G(v) empty.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; int fJ[1<<10]; bool tight[1<<10];
long long cnt=0,cstar=0,cbad=0,cfail=0,cbadsys=0; int shown=0;
// E[a] = bitmask of b with rainbow Ham path a->b
bool reach[1<<8][8][1<<7];
u32 E[8];
void computeE(){ // DP over (visited, end, usedlabels) from each start
  for(int a=0;a<n;a++){ E[a]=0;
    // BFS
    static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
    vector<array<int,3>> st; st.push_back({1<<a,a,0}); seen[1<<a][a][0]=1;
    while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back();
      if(vis==(1<<n)-1){E[a]|=1u<<e; continue;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } }
    }
  }
}
void process(){
  cnt++; u32 full=(1u<<n)-1;
  for(u32 J=0;J<=full;J++){ int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; fJ[J]=c; int s=__builtin_popcount(J);
    if(c<s-1) return; tight[J]=(s>=2&&c==s-1); }
  cstar++;
  computeE();
  bool anybad=false;
  for(int v=0;v<n;v++){ if(!E[v]){cfail++; printf("P1FAIL n=%d v=%d:",n,v); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}
    bool good=false;
    for(int t=0;t<k&&!good;t++) if((A[t]>>v)&1){ bool ok=true; u32 R=full&~(1u<<v);
      for(u32 J=R;J;J=(J-1)&R) if(tight[J]&&__builtin_popcount(A[t]&J)>=2){ok=false;break;}
      if(ok)good=true; }
    if(!good){cbad++; anybad=true; if(shown<40){shown++; printf("BAD n=%d v=%d:",n,v); for(int t=0;t<k;t++)printf(" %x",A[t]); printf("  E[v]=%x\n",E[v]);}}
  }
  if(anybad)cbadsys++;
}
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=argc>2?atoi(argv[2]):n-1;
  for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0);
  printf("n=%d k=%d families=%lld star=%lld P1fail=%lld bad(sys,v)=%lld badsys=%lld\n",n,k,cnt,cstar,cfail,cbad,cbadsys);
}
