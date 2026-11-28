// claimy.cpp: surplus-1 star-systems: n points, n labels, f(J) >= |J|-1 for all J.
// Y : for every label W there is a rainbow Ham path that does not use W and starts at a vertex of W.
// Y2: ... and for every label W: number of u in W that work (report min fraction); YALL: every u in W works (expected false)
// P1+: for every v a rainbow Ham path from v (using any n-1 of the n labels).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16];
long long cstar=0,yinst=0,yfail=0,yallfail=0,p1fail=0,exactsub_fail=0; int shown=0;
static unsigned char seen[1<<7][7][1<<7];
// startmask[skip] = set of starts having rainbow Ham path avoiding label 'skip'
u32 starts(int skip){ u32 res=0; for(int a=0;a<n;a++){ memset(seen,0,sizeof(seen)); bool ok=false;
    vector<array<int,3>> st; st.push_back({1<<a,a,1<<skip}); seen[1<<a][a][1<<skip]=1;
    while(!st.empty()&&!ok){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1){ok=true;break;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } }
    if(ok)res|=1u<<a; } return res; }
bool starx(int skip){ u32 full=(1u<<n)-1; for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(t!=skip&&__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1) return false;} return true;}
void process(){ if(!starx(-1))return; cstar++; u32 all=0; bool ex=false;
  for(int W=0;W<k;W++){ if(W>0&&A[W]==A[W-1]){ continue; } u32 s=starts(W); all|=s; yinst++; if(starx(W))ex=true;
    if(!(s&A[W])){yfail++; if(shown++<20){printf("YFAIL n=%d W=%x:",n,A[W]); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}}
    if((s&A[W])!=A[W]) yallfail++; }
  if(all!=(1u<<n)-1){p1fail++; printf("P1+FAIL:"); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}
  if(!ex)exactsub_fail++; }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d k=%d star=%lld Y-instances=%lld Y-fail=%lld (not-all-starts=%lld) P1+fail=%lld no-exact-star-subfamily=%lld\n",n,k,cstar,yinst,yfail,yallfail,p1fail,exactsub_fail); }
