// Referee 2: scan connected bipartite graphs (g6 stdin): for non-traceable ones compute p,f,scat,2conn; check conj; print H1-domain graphs.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
#define PC __builtin_popcount
int n; u32 adj[20],FULL;
u32 compOf(u32 mask,int v){ u32 c=1u<<v,fr=c; while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nb=adj[x]&mask&~c;c|=nb;fr|=nb;} return c;}
int ncomp(u32 m){int c=0; while(m){u32 cm=compOf(m,__builtin_ctz(m)); m&=~cm;c++;} return c;}
int main(){ string s; vector<u32> ham; vector<unsigned char> P,isF; long long tot=0,nontr=0,dom=0,viol=0; map<int,long long> slackh;
 while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=s[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
  FULL=(1u<<n)-1; u32 N=1u<<n; ham.assign(N,0); tot++;
  for(u32 x=1;x<N;x++){ u32 h=0; if(!(x&(x-1))) h=x; else for(u32 t=x;t;t&=t-1){int v=__builtin_ctz(t); if(adj[v]&ham[x^(1u<<v)]) h|=1u<<v;} ham[x]=h; }
  if(ham[FULL]) continue; nontr++;
  P.assign(N,0); for(u32 x=1;x<N;x++){ u32 lo=x&-x,rest=x^lo; int best=100; if(ham[x])best=1; else for(u32 sub=rest;;sub=(sub-1)&rest){ if(ham[sub|lo]){int c=1+P[rest^sub]; if(c<best){best=c; if(best==2)break;}} if(!sub)break;} P[x]=best; }
  int p=P[FULL];
  isF.assign(N,0); isF[0]=1; int f=0; for(u32 x=1;x<N;x++){ bool ok=false; for(u32 t=x;t;t&=t-1){int v=__builtin_ctz(t); if(PC(adj[v]&x)<=1){ ok=isF[x^(1u<<v)]; break; } } isF[x]=ok; if(ok&&PC(x)>f)f=PC(x);} 
  int slack=2*f-n-p-1; slackh[slack]++; if(slack<0){viol++; printf("VIOLATION %s\n",s.c_str());}
  bool tc=true; for(int v=0;v<n&&tc;v++) if(ncomp(FULL^(1u<<v))!=1) tc=false; if(!tc)continue;
  bool hyp=true; for(u32 S=1;S<FULL&&hyp;S++){ if(PC(S)>n/2) continue; if(ncomp(FULL^S)-PC(S)>=p) hyp=false; }
  if(hyp){dom++; printf("DOM %s p=%d f=%d slack=%d\n",s.c_str(),p,f,slack);} }
 printf("TOTAL %lld nontraceable %lld dom %lld viol %lld slack:",tot,nontr,dom,viol); for(auto&kv:slackh)printf(" %d:%lld",kv.first,kv.second); printf("\n"); }
