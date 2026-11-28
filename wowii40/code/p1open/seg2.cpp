// seg2.cpp: for star-systems and bad v (G(v) empty): exists proper tight K (2<=|K|<=n-1) such that some rainbow Ham path from v has K as a contiguous segment
// whose internal edges use exactly T_K?  flags: INIT (v in K), TERM (v notin K, K terminal), MID (v notin K, anywhere).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; bool tight[1<<10]; int TK[1<<10];
long long cstar=0,bad=0,nI=0,nT=0,nM=0,nIT=0,nAll=0; int shown=0;
// state: vis,end,used. constraint: edges inside K use TK labels, other edges use non-TK labels; K contiguous: once we leave K we never re-enter; 
bool pathSeg(int v,u32 K,bool termOnly){ u32 full=(1u<<n)-1; int tk=TK[K]; static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
  vector<array<int,3>> st; st.push_back({1<<v,v,0}); seen[1<<v][v][0]=1; u32 O=full&~K;
  while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(int)full) return true;
    bool inK=(K>>e)&1; bool Kstarted=(vis&K)!=0, Kdone=((vis&K)==K);
    for(int t=0;t<k;t++) if(!((us>>t)&1)&&((A[t]>>e)&1)){ bool tin=(tk>>t)&1;
      u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1; bool bK=(K>>b)&1;
        if(inK&&bK){ if(!tin)continue; }
        else { if(tin)continue; if(inK&&!bK&&!Kdone)continue; if(!inK&&bK&&Kstarted)continue; if(!inK&&bK&&termOnly&&((vis&O)!=O))continue; }
        int nv=vis|(1<<b),nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } }
  return false; }
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); tight[J]=false; TK[J]=0; if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2){c++;TK[J]|=1<<t;} if(c<s-1) return; tight[J]=(c==s-1); }
  cstar++;
  for(int v=0;v<n;v++){ u32 R=full&~(1u<<v); bool good=false;
    for(int t=0;t<k&&!good;t++) if((A[t]>>v)&1){ bool ok=true; for(u32 J=R;J;J=(J-1)&R) if(tight[J]&&__builtin_popcount(A[t]&J)>=2){ok=false;break;} if(ok)good=true; }
    if(good)continue; bad++; bool I=false,T=false,M=false;
    for(u32 K=1;K<full;K++) if(tight[K]){ if((K>>v)&1){ if(!I&&pathSeg(v,K,false))I=true; } else { if(!T&&pathSeg(v,K,true))T=true; if(!M&&pathSeg(v,K,false))M=true; } }
    if(!I)nI++; if(!T)nT++; if(!M)nM++; if(!I&&!T)nIT++; if(!I&&!M){nAll++; if(shown++<12){printf("NOSEG n=%d v=%d:",n,v); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}} } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld bad=%lld | no INIT=%lld no TERM=%lld no MID=%lld | neither INIT nor TERM=%lld | no contiguous tight segment at all=%lld\n",n,cstar,bad,nI,nT,nM,nIT,nAll); }
