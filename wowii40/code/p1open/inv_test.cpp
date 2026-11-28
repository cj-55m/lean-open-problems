// inv_test.cpp: for every star-system (n points, n-1 labels) and every reachable prefix state (visited D, end u, used labels),
// INV(state): for all K subset of R-u (R = B-D incl. u), |K|>=2: #unused labels meeting K twice >= |K|-1.
// MODE bit0: also require every unused label to meet R twice.
// Reports: INV-valid states that are not completable; INV-valid states (|R|>=2) with no INV-valid successor.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k,MODE; vector<u32> sub; u32 A[16];
long long cstar=0,nvalid=0,nvalid_nc=0,nvalid_nosucc=0,nstates=0; int shown=0;
static signed char comp[1<<8][8][1<<7], seenst[1<<8][8][1<<7];
bool completable(int vis,int e,int us){ signed char&c=comp[vis][e][us]; if(c>=0)return c; if(vis==(1<<n)-1)return c=1;
  for(int t=0;t<k;t++) if(!((us>>t)&1)&&((A[t]>>e)&1)){u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m);m&=m-1; if(completable(vis|(1<<b),b,us|(1<<t)))return c=1;}}
  return c=0;}
bool inv(int vis,int e,int us){ u32 R=((1u<<n)-1)&~vis; // R excludes visited; includes nothing of D; e is in vis -> treat R+e
  u32 Rm=R; // R-u
  if(MODE&1){ for(int t=0;t<k;t++) if(!((us>>t)&1) && __builtin_popcount(A[t]&(R|(1u<<e)))<2) return false; }
  for(u32 K=Rm;K;K=(K-1)&Rm){int s=__builtin_popcount(K); if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(!((us>>t)&1)&&__builtin_popcount(A[t]&K)>=2)c++; if(c<s-1)return false;}
  return true;}
void show(const char*tag,int vis,int e,int us){ if(shown++<25){printf("%s n=%d vis=%x end=%d used=%x :",tag,n,vis,e,us); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}}
void dfs(int vis,int e,int us){ if(seenst[vis][e][us])return; seenst[vis][e][us]=1; nstates++;
  bool v=inv(vis,e,us);
  if(v){ nvalid++; if(!completable(vis,e,us)){nvalid_nc++; show("VALID-NOT-COMPLETABLE",vis,e,us);} }
  bool anysucc=false;
  for(int t=0;t<k;t++) if(!((us>>t)&1)&&((A[t]>>e)&1)){u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m);m&=m-1; int nv=vis|(1<<b),nu=us|(1<<t);
      if(v && inv(nv,b,nu)) anysucc=true; if(v) dfs(nv,b,nu); }}   // explore only through valid states
  if(v && vis!=(1<<n)-1 && !anysucc){nvalid_nosucc++; show("VALID-NO-VALID-SUCC",vis,e,us);} }
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1) return; }
  cstar++; memset(comp,-1,sizeof(comp)); memset(seenst,0,sizeof(seenst));
  for(int v=0;v<n;v++) dfs(1<<v,v,0); }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); MODE=argc>2?atoi(argv[2]):0; k=n-1;
  for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0);
  printf("n=%d mode=%d star=%lld states(explored through valid)=%lld valid=%lld valid-not-completable=%lld valid-without-valid-successor=%lld\n",n,MODE,cstar,nstates,nvalid,nvalid_nc,nvalid_nosucc);
}
