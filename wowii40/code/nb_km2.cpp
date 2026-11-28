// nb_km2.cpp: nb_km with matchings restricted by argv[1]: 1 = M inside E(T,F) only; 2 = M has no edge inside T; 3 = M inside E(F) only (maximal within the allowed edges)
// nb_km.cpp -- R3 "nonbipartite-KB-bridge". T-structured form of BM ("Claim KM"):
//  connected bipartite G, EVERY minimum FVS T, EVERY (maximal) matching M:
//   KMa: exists linear forest L >= M (as edge sets), deg_L(t)=2 for all t in T, |E(L)| >= 2tau+1.
//   KMb: same and every L-edge inside T belongs to M.
// output "A ..."/"Bf ..." lines for failing triples (first few per graph), SUM line.
#include "cx2_lib.h"
static vector<uint8_t> g, h; static int mate[32]; static u32 Tg; static int tauG; static long nTr, fa, fb, infe; static int prn; static int MODE=1; static inline bool okE(int a,int b){ bool ta=Tg>>a&1, tb=Tg>>b&1; if(MODE==1) return ta!=tb; if(MODE==2) return !(ta&&tb); return !ta&&!tb; }
static const char* gcur;
static int Lmax(u32 T,bool allowTT){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(g.size()<N*n){g.resize(N*n);h.resize(N);} memset(g.data(),255,N*n);
  for(u32 S=0;;S++){ uint8_t*gs=&g[(size_t)S*n]; int hs=(S==0)?0:255;
    if(S){ for(u32 t=S&~T;t;t&=t-1){int v=__builtin_ctz(t); if(gs[v]<hs)hs=gs[v];} }
    if(S==full) return hs==255?-1:n-hs;
    for(u32 t=S;t;t&=t-1){ int v=__builtin_ctz(t); int c=gs[v]; if(c==255) continue; u32 ext=adj[v]&~S; if(!allowTT&&((T>>v)&1)) ext&=~T;
      for(u32 q=ext;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=g[(size_t)S2*n+e]; if(c<x)x=c;} }
    if(hs<255){ for(u32 q=full&~S&~T;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=g[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  } }
static void rec(int v){ while(v<n&&mate[v]!=-1) v++;
  if(v==n){ for(int a=0;a<n;a++) if(mate[a]==-2) for(u32 q=adj[a]>>(a+1)<<(a+1);q;q&=q-1){int b=__builtin_ctz(q); if(mate[b]==-2&&okE(a,b)) return;}
    for(int a=0;a<n;a++) if(mate[a]==-2) mate[a]=-1;
    int la=Lmax(Tg,true), lb=Lmax(Tg,false); nTr++; u32 Mm=0; for(int a=0;a<n;a++) if(mate[a]>a) Mm|=(1u<<a)|(1u<<mate[a]);
    if(la<0)infe++; if(la<2*tauG+1){fa++; if(prn<3){prn++; printf("A n=%d tau=%d T=%x Mverts=%x la=%d lb=%d %s\n",n,tauG,Tg,Mm,la,lb,gcur);} }
    if(lb<2*tauG+1){fb++; if(la>=2*tauG+1&&prn<3){prn++; printf("Bf n=%d tau=%d T=%x Mverts=%x la=%d lb=%d %s\n",n,tauG,Tg,Mm,la,lb,gcur);} }
    for(int a=0;a<n;a++) if(mate[a]==-1) mate[a]=-2; return; }
  mate[v]=-2; rec(v+1); mate[v]=-1;
  for(u32 q=adj[v];q;q&=q-1){int u=__builtin_ctz(q); if(mate[u]==-1&&u>v&&okE(v,u)){ mate[v]=u;mate[u]=v; rec(v+1); mate[v]=-1;mate[u]=-1; } } }
int main(int argc,char**argv){ if(argc>1) MODE=atoi(argv[1]); static char line[1<<16]; long ng=0,tT=0,tfa=0,tfb=0,ti=0,gfa=0,gfb=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(false); if(!BIP) continue; tauG=n-F; if(tauG==0) continue; ng++; gcur=gg; prn=0; nTr=fa=fb=infe=0;
    u32 T=(1u<<tauG)-1; while(T<=full){ if(acyc_[full^T]){ Tg=T; for(int i=0;i<n;i++)mate[i]=-1; rec(0); } u32 c=T&-T, r=T+c; T=(((r^T)>>2)/c)|r; }
    tT+=nTr; tfa+=fa; tfb+=fb; ti+=infe; if(fa)gfa++; if(fb)gfb++; }
  printf("SUM graphs=%ld triples=%ld failA=%ld failB=%ld infeasible=%ld graphs_failA=%ld graphs_failB=%ld\n",ng,tT,tfa,tfb,ti,gfa,gfb); }
