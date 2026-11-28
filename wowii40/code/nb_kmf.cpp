// nb_kmf.cpp -- R3b. KMF ("Claim K with a forced matching inside the forest"):
// connected bipartite G', minimum FVS T, F = G'-T, matching M of F (all of them, incl. empty) such that tau(G'/M) = tau(G')
// [equivalently T is still a MINIMUM FVS of G'/M].  Claim: a linear forest L of G' with M in L, deg_L(t)=2 for all t in T, |E(L)| >= 2tau+1.
// Output per failure: "F g6 T M lMT" (lMT=-1: degree condition infeasible). usage: geng -cb n | nb_kmf
#include "cx2_lib.h"
static vector<uint8_t> dp; static int mate[32];
// max edges of a linear forest containing M with every vertex of Tm interior (deg 2); returns -1 if infeasible
static int lMT(u32 Tm){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S&~Tm;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;}
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){ if(mate[u]==v) continue; e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    if(hs==255) continue;
    for(u32 q=full&~S&~Tm;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return res==255? -1 : n-res; }

static int tauG; static long nT,nM,nEq,fInf,fFew,fNeq; static u32 Tm,Fm;
static int tauContr(){ int id[32],k=0; for(int a=0;a<n;a++){ if(mate[a]>=0&&mate[a]<a) id[a]=id[mate[a]]; else id[a]=k++; }
  u32 ca[32]={0}; for(int a=0;a<n;a++) for(u32 q=adj[a];q;q&=q-1){int b=__builtin_ctz(q); if(id[a]!=id[b]) ca[id[a]]|=1u<<id[b]; }
  static vector<uint8_t> ac; size_t N=(size_t)1<<k; if(ac.size()<N)ac.resize(N); int f=0; ac[0]=1; u32 fu=(1u<<k)-1;
  for(u32 S=1;;S++){ int leaf=-1; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=ca[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} ac[S]=leaf>=0?ac[S^(1u<<leaf)]:0; int c=__builtin_popcount(S); if(ac[S]&&c>f)f=c; if(S==fu)break; }
  return k-f; }
static const char* G6;
static void evalM(){ nM++; if(tauContr()!=tauG){fNeq++; return;} nEq++; int v=lMT(Tm); if(v<2*tauG+1){ if(v<0)fInf++; else fFew++; u32 mm=0; for(int a=0;a<n;a++) if(mate[a]>a) mm|=1u<<a; printf("F %s T=%x Mlow=%x lMT=%d tau=%d\n",G6,Tm,mm,v,tauG);} }
static void rec(int v){ while(v<n&&(!(Fm>>v&1)||mate[v]!=-1)) v++; if(v==n){ evalM(); return; }
  mate[v]=-2; rec(v+1); mate[v]=-1;
  for(u32 q=adj[v]&Fm;q;q&=q-1){int u=__builtin_ctz(q); if(u>v&&mate[u]==-1){ mate[v]=u;mate[u]=v; rec(v+1); mate[v]=-1;mate[u]=-1; } } }
int main(){ static char line[1<<16]; long ng=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue; G6=gg;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(false); if(!BIP) continue; tauG=n-F; ng++;
    vector<u32> As; for(u32 A=0;;A++){ if(acyc_[A]&&__builtin_popcount(A)==F) As.push_back(A); if(A==full)break; }
    for(u32 A:As){ Fm=A; Tm=full^A; nT++; for(int i=0;i<n;i++)mate[i]=-1; rec(0); for(int i=0;i<n;i++)mate[i]=-1; } }
  printf("SUM graphs=%ld pairsGT=%ld matchings=%ld eq=%ld neq=%ld fail_infeasible=%ld fail_few=%ld\n",ng,nT,nM,nEq,fNeq,fInf,fFew); }
