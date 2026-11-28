// nb_glued.cpp (nb_glue + delta = tau(G)-tau(G-v) in the type; NOTE tau(G1 u_v G2) = tau1+tau2-[delta1=delta2=1])
// nb_glue.cpp -- R3 "nonbipartite-KB-bridge". Rooted types for cut-vertex gluing of BM.
// For connected bipartite G, vertex v, matching M:  A_i = max #edges of a linear forest L >= M with deg_L(v) <= i (i=0,1,2),
//   alpha_i = A_i - 2 tau(G)   (A_0 = -inf if v is M-saturated).  BM(G,M) <=> alpha_2 >= 1.
// Gluing (G1,M1,v) and (G2,M2,v) at v (v saturated in at most one): l_M = max(A2+B0, A1+B1, A0+B2), tau adds, so
//   BM fails on the glued graph  iff  alpha_2+beta_0 <= 0, alpha_1+beta_1 <= 0, alpha_0+beta_2 <= 0.
// Enumerates: v unsaturated, M maximal in G-v (types U a0 a1 a2); v saturated, M maximal (types S a1 a2).  Larger M only lowers all A_i.
// Output: histogram of types; an example (g6, v, Mverts) for each type with a1 <= 0.
#include "cx2_lib.h"
static vector<uint8_t> dp; static int mate[32]; static int PV=-1, tauG, DEL[32]; static const char*gcur;
static map<array<int,4>,long> cnt; static map<array<int,4>,string> ex;
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); if(PV>=0&&(u==PV||mate[u]==PV)) continue; u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); if(PV>=0&&mate[u]==PV) continue; u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }
static int V0; static int satmode;
static void rec(int v){ while(v<n&&mate[v]!=-1) v++;
  if(v==n){ for(int a=0;a<n;a++) if(mate[a]==-2&&(satmode||a!=V0)) for(u32 q=adj[a]>>(a+1)<<(a+1);q;q&=q-1){int b=__builtin_ctz(q); if(mate[b]==-2&&(satmode||b!=V0)) return;}
    if(satmode&&mate[V0]<0) return;
    for(int a=0;a<n;a++) if(mate[a]==-2) mate[a]=-1;
    PV=-1; int A2=lM(); PV=V0; int A1=lM(); PV=-1; int A0=-99+2*tauG;
    if(!satmode){ u32 sv[32]; memcpy(sv,adj,sizeof sv); for(int a=0;a<n;a++) adj[a]&=~(1u<<V0); adj[V0]=0; A0=lM(); memcpy(adj,sv,sizeof sv); }
    array<int,4> ty={satmode+2*DEL[V0],A0-2*tauG,A1-2*tauG,A2-2*tauG}; cnt[ty]++; if(A1-2*tauG<=0&&!ex.count(ty)){ u32 Mm=0; for(int a=0;a<n;a++) if(mate[a]>=0) Mm|=1u<<a; char buf[200]; sprintf(buf,"%s v=%d Mverts=%x tau=%d",gcur,V0,Mm,tauG); ex[ty]=buf; }
    for(int a=0;a<n;a++) if(mate[a]==-1) mate[a]=-2; return; }
  mate[v]=-2; rec(v+1); mate[v]=-1; if(!satmode&&v==V0) return;
  for(u32 q=adj[v];q;q&=q-1){int u=__builtin_ctz(q); if(mate[u]==-1&&u>v&&(satmode||u!=V0)){ mate[v]=u;mate[u]=v; rec(v+1); mate[v]=-1;mate[u]=-1; } } }
int main(){ static char line[1<<16]; long ng=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(false); if(!BIP) continue; tauG=n-F; ng++; gcur=gg; { u32 fu=(1u<<n)-1; for(int v=0;v<n;v++){ int best=0; for(u32 S=0;S<=fu;S++){ if(!(S>>v&1)&&acyc_[S]){int c=__builtin_popcount(S); if(c>best)best=c;} if(S==fu)break;} DEL[v]=tauG-(n-1-best); } }
    for(V0=0;V0<n;V0++) for(satmode=0;satmode<2;satmode++){ for(int i=0;i<n;i++)mate[i]=-1; rec(0); } }
  printf("graphs=%ld\n",ng); for(auto&kv:cnt){ printf("TYPE %c delta=%d a0=%d a1=%d a2=%d count=%ld %s\n",(kv.first[0]&1)?'S':'U',kv.first[0]>>1,kv.first[1],kv.first[2],kv.first[3],kv.second, ex.count(kv.first)?ex[kv.first].c_str():""); } }
