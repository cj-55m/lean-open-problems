// cx2_konig: Claim K checker (STATE.md section 3C) for EVERY minimum feedback vertex set T of each input graph (graph6 last token).
//   L(T; noTT) = max #edges of a linear forest L (subgraph of G, components paths) with deg_L(t)=2 for all t in T and no L-edge inside T
//   L(T; TT)   = same without the "no edge inside T" condition.
// Claim K (bipartite):     L(T; noTT) >= 2 tau + 1.
// Variants for general G:  KA: L(T; noTT) >= 2 tau - oct + 1;   KB: L(T; TT) >= 2 tau - oct + 1.     (tau = n - f, oct = n - b)
// DP: g[S][v] = min #paths of a partial cover of S whose paths are all closed (both ends outside T) except the last one, which
//     currently ends in v; h[S] = min over v not in T.  L = n - h[V].
// usage: cx2_konig [maxT=100000]  ; prints one line per graph with tau>=1:
//   "K n tau oct l need nT failA failB firstBadT_A firstBadT_B g6"   and a final "SUM graphs pairs failA_pairs failB_pairs graphsAllA graphsNoA graphsAllB graphsNoB"
#include "cx2_lib.h"
static vector<uint8_t> g, h;
static int Lmax(u32 T,bool allowTT){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(g.size()<N*n){g.resize(N*n);h.resize(N);} memset(g.data(),255,N*n); memset(h.data(),255,N); h[0]=0;
  for(u32 S=0;;S++){ uint8_t*gs=&g[(size_t)S*n]; int hs = (S==0)?0:255;
    if(S){ for(u32 t=S&~T;t;t&=t-1){int v=__builtin_ctz(t); if(gs[v]<hs)hs=gs[v];} h[S]=hs; }
    if(S==full) break;
    for(u32 t=S;t;t&=t-1){ int v=__builtin_ctz(t); int c=gs[v]; if(c==255) continue; u32 ext=adj[v]&~S; if(!allowTT&&((T>>v)&1)) ext&=~T;
      for(u32 q=ext;q;q&=q-1){int u=__builtin_ctz(q); uint8_t&x=g[(size_t)(S|(1u<<u))*n+u]; if(c<x)x=c;} }
    if(hs<255){ for(u32 q=full&~S&~T;q;q&=q-1){int u=__builtin_ctz(q); uint8_t&x=g[(size_t)(S|(1u<<u))*n+u]; if(hs+1<x)x=hs+1;} }
  }
  return h[full]==255? -1 : n-h[full]; }
int main(int argc,char**argv){ long maxT=argc>1?atol(argv[1]):100000; static char line[1<<16]; long ng=0,np=0,fa=0,fb=0,allA=0,noA=0,allB=0,noB=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    evalFB(true); evalP(); int tau=n-F, oct=n-B; if(tau==0) continue; int need=2*tau-oct+1; u32 full=(1u<<n)-1; ng++;
    long nT=0,failA=0,failB=0; u32 badA=0,badB=0;
    u32 T=(1u<<tau)-1; while(T<=full){ if(acyc_[full^T]){ nT++; if(nT<=maxT){ int la=Lmax(T,false); if(la<need){failA++; if(!badA)badA=T;} if(!BIP){ int lb=Lmax(T,true); if(lb<need){failB++; if(!badB)badB=T;} } } }
      u32 c=T&-T, r=T+c; T=(((r^T)>>2)/c)|r; if(tau==n) break; }
    long tested=min(nT,maxT); np+=tested; fa+=failA; fb+=failB; if(failA==0)allA++; if(failA==tested)noA++; if(!BIP){ if(failB==0)allB++; if(failB==tested)noB++; }
    printf("K n=%d tau=%d oct=%d l=%d need=%d nT=%ld failA=%ld failB=%ld badA=%x badB=%x %s\n",n,tau,oct,n-P,need,nT,failA,failB,badA,badB,gg); fflush(stdout); }
  printf("SUM graphs=%ld pairs=%ld failA_pairs=%ld failB_pairs=%ld allT_ok_A=%ld noT_ok_A=%ld allT_ok_B(nonbip)=%ld noT_ok_B(nonbip)=%ld\n",ng,np,fa,fb,allA,noA,allB,noB); }
