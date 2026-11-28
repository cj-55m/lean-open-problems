// randx.cpp: random star-systems (n points, n-1 labels) obtained from the all-universal system by random incidence deletions keeping star
// (stopping after a random number of successful deletions, or at criticality). Tests P1 and Claim X on each.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; u32 A[16]; bool tight[1<<12];
bool star(){ u32 full=(1u<<n)-1; for(u32 J=1;J<=full;J++){int s=__builtin_popcount(J); if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1)return false;} return true;}
static unsigned char seen[1<<10][10][1<<9]; u32 E[12];
void computeE(){ for(int a=0;a<n;a++){ E[a]=0; for(int i=0;i<(1<<n);i++)for(int j=0;j<n;j++)memset(seen[i][j],0,1<<k);
    vector<array<int,3>> st; st.push_back({1<<a,a,0}); seen[1<<a][a][0]=1;
    while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1){E[a]|=1u<<e; continue;}
      for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1;
          int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } } } }
int main(int argc,char**argv){ n=atoi(argv[1]); int N=atoi(argv[2]); mt19937 rng(atoi(argv[3])); k=n-1; u32 full=(1u<<n)-1;
  long long hx=0,fx=0,p1f=0,sys=0,crit=0,epairs=0,pairs=0;
  for(int it=0;it<N;it++){ for(int t=0;t<k;t++)A[t]=full; vector<pair<int,int>> inc; for(int t=0;t<k;t++)for(int b=0;b<n;b++)inc.push_back({t,b}); shuffle(inc.begin(),inc.end(),rng);
    int mode=rng()%4; int target= mode==0? 1000 : (int)(rng()%(n*k)); int done=0;
    for(auto [t,b]:inc){ if(done>=target)break; A[t]^=1u<<b; if(__builtin_popcount(A[t])<2||!star())A[t]^=1u<<b; else done++; }
    if(mode==0)crit++; sys++;
    for(u32 J=1;J<=full;J++){int s=__builtin_popcount(J); int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; tight[J]=(s>=2&&c==s-1);}
    computeE();
    for(int v=0;v<n;v++){ if(!E[v]){p1f++; printf("P1FAIL:"); for(int t=0;t<k;t++)printf(" %x",A[t]); printf(" v=%d\n",v);} 
      for(int w=0;w<n;w++) if(v!=w){ pairs++; bool e=(E[v]>>w)&1; epairs+=e; bool h=true; for(u32 K=1;K<full&&h;K++) if(tight[K]&&((K>>w)&1)&&!((K>>v)&1))h=false;
        if(h){hx++; if(!e){fx++; printf("XFAIL v=%d w=%d:",v,w); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}} } } }
  printf("n=%d systems=%lld (critical %lld) pairs=%lld E=%lld X-hyp=%lld X-fail=%lld P1-fail=%lld\n",n,sys,crit,pairs,epairs,hx,fx,p1f); }
