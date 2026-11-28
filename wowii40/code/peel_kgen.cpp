// peel_kv.cpp -- R2 peel-critical: Claim K with a prescribed endpoint v.  (owner: peel-critical agent)
// Input: graph6 of connected BIPARTITE graphs (n<=16).  For every minimum FVS T:
//  K(T):    exists linear forest L, deg_L(t)=2 for all t in T, no L-edge inside T, |E(L)| >= 2|T|+1.
//  K_v(T) (v not in T): same and additionally deg_L(v) <= 1.
//  K'_v(T) (v in T): deg_L(t)=2 for t in T-v, deg_L(v)<=1, no L-edge inside T, |E(L)| >= 2|T|+1.
// Also Sv: plain S for bipartite: exists linear forest with deg(v)<=1 and >= 2tau+1 edges (no T).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
int n; u32 adj[20], full;
bool readg6(const string&s){ if(s.empty()||s[0]=='>') return false; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=1,bit=5; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int c=s[k]-63; if((c>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;k++;} } full=(1u<<n)-1; return true;}
vector<char> acy; vector<u32> A; vector<char> good; vector<signed char> cov;
// A-table: I = must-be-interior mask, T = no edge inside T, v = endpoint-constrained vertex or -1
void pathTable(u32 I,u32 T,int v,vector<char>&g){ u32 vb = v>=0 ? 1u<<v : 0;
  for(u32 S=1;S<=full;S++){ u32 a=0; if(!(S&(S-1))){ if(!(S&I)) a=S; }
    else for(u32 t=S;t;t&=t-1){ int x=__builtin_ctz(t); u32 P=S^(1u<<x); u32 c=A[P]&adj[x]; if((T>>x)&1) c&=~T; if(c&vb){ if(P!=vb) c&=~vb; } if(c) a|=1u<<x; }
    A[S]=a; g[S]=(a&~I)!=0; } }
int EX=0; map<int,array<long,3>> tab;
int main(int argc,char**argv){ if(argc>1) EX=atoi(argv[1]); string s; long cnt=0,nT=0,failK=0,pairsv=0,strongfail=0,weakfail=0,inTfail=0,inTpairs=0,svfail=0,TvPairs=0,TvFail=0; int printed=0;
  while(getline(cin,s)){ if(!readg6(s)) continue; size_t N=(size_t)1<<n; acy.assign(N,0); A.assign(N,0); good.assign(N,0); cov.assign(N,0); vector<char> gv(N);
    acy[0]=1; int F=0; for(u32 S=1;S<=full;S++){ char ok=0; for(u32 t=S;t;t&=t-1){int x=__builtin_ctz(t); if(__builtin_popcount(adj[x]&S)<=1){ ok=acy[S^(1u<<x)]; break; } } acy[S]=ok; if(ok) F=max(F,__builtin_popcount(S)); }
    int tau=n-F; if(tau==0) continue; cnt++;
    vector<int> okcnt(n,0), totcnt(n,0); vector<char> inTok(n,1);
    // plain Sv
    { pathTable(0,0,-1,good); cov[0]=0; for(u32 S=1;S<=full;S++){ u32 low=S&-S, rest=S^low; int best=99; for(u32 P=rest;;P=(P-1)&rest){ if(good[P|low]){int c=cov[rest^P]+1; if(c<best)best=c;} if(!P)break;} cov[S]=best; }
      for(int v=0;v<n;v++){ pathTable(0,0,v,gv); int best=99; u32 rest=full^(1u<<v); for(u32 P=rest;;P=(P-1)&rest){ if(gv[P|(1u<<v)]){int c=cov[rest^P]+1; if(c<best)best=c;} if(!P)break;} if(n-best<2*tau+1+EX){ svfail++; printf("SVFAIL v=%d %s\n",v,s.c_str()); } } }
    for(u32 Tm=1;Tm<full;Tm++){ if(!acy[full^Tm]) continue; int tz=__builtin_popcount(Tm); if(2*tz+1>n-1) continue;
      // Hall-type deficiency: min over nonempty T' of |N_F(T')|-|T'|
      u32 Fm=full^Tm; int def=99; for(u32 Q=Tm;Q;Q=(Q-1)&Tm){ u32 N=0; for(u32 t=Q;t;t&=t-1) N|=adj[__builtin_ctz(t)]; int d=__builtin_popcount(N&Fm)-__builtin_popcount(Q); if(d<def)def=d; }
      bool minimal=true; for(u32 t=Tm;t;t&=t-1) if(acy[Fm|(t&-t)]) minimal=false;
      bool indep=true; for(u32 t=Tm;t;t&=t-1) if(adj[__builtin_ctz(t)]&Tm) indep=false;
      pathTable(Tm,Tm,-1,good); cov[0]=0; for(u32 S=1;S<=full;S++){ u32 low=S&-S, rest=S^low; int best=99; for(u32 P=rest;;P=(P-1)&rest){ if(good[P|low]){int c=cov[rest^P]+1; if(c<best)best=c;} if(!P)break;} cov[S]=best; }
      bool okK = n-cov[full]>=2*tz+1; bool okV=true;
      for(int v=0;v<n&&okV;v++){ u32 vb=1u<<v; pathTable(Tm&~vb,Tm,v,gv); int best=99; u32 rest=full^vb; for(u32 P=rest;;P=(P-1)&rest){ if(gv[P|vb]){int c=cov[rest^P]+1; if(c<best)best=c;} if(!P)break;} if(n-best<2*tz+1) okV=false; }
      int key = (min(def,3)+5)*1000 + minimal*100 + (tz==tau)*10 + indep; tab[key][0]++; tab[key][1]+=okK; tab[key][2]+=okV;
      if(def>=1 && minimal && !okK && printed++<20) printf("EX def=%d minimal=%d T=%x tau=%d %s\n",def,(int)minimal,Tm,tau,s.c_str());
    }
    for(int v=0;v<n;v++){ if(totcnt[v]==0) continue; pairsv++; if(okcnt[v]<totcnt[v]) strongfail++; if(okcnt[v]==0){ weakfail++; printf("WEAKFAIL v=%d nT=%d %s\n",v,totcnt[v],s.c_str()); } }
    fflush(stdout);
  }
  for(auto&kv:tab) fprintf(stderr,"def=%d minimal=%d minimum=%d indep=%d : pairs %ld K-ok %ld KV-allv-ok %ld\n",kv.first/1000-5,(kv.first/100)%10,(kv.first/10)%10,kv.first%10,kv.second[0],kv.second[1],kv.second[2]);
  fprintf(stderr,"graphs(tau>=1) %ld (G,T) %ld K-fail %ld | Sv-fail %ld | (G,T,v notin T) %ld fail %ld | (G,v) with some T avoiding v: %ld, strong-fail(some T fails) %ld, weak-fail(no T works) %ld | (G,T,v in T) %ld fail %ld\n",cnt,nT,failK,svfail,TvPairs,TvFail,pairsv,strongfail,weakfail,inTpairs,inTfail);
}
