// nb_bmu.cpp -- BMU: prescribed vertex v must be M-UNSATURATED (matchings maximal in G-v). Derived from nb_bmv.cpp.
// (orig header:) BMV: as BM but additionally for EVERY vertex v: deg_L(v) <= 1 (l = min over v). Derived from nb_bm.cpp by sed.
//   l_M(G) := max #edges of a linear forest containing M;   BM:  l_M(G) >= 2 tau(G) + 1.
// (l_M is monotone decreasing in M, so only MAXIMAL matchings are enumerated.)
// Also records ZM: l_M >= tau + |M|.   Input graph6 (connected bipartite expected; non-bipartite skipped unless argv[1]=1).
// output: "B ..." line for each failing (G,M) (first per graph), SUM line, histogram of min_M l_M - (2tau+1).
#include "cx2_lib.h"
static vector<uint8_t> dp; static int mate[32]; static long nM, failBM, failZ; static int minmar, tauG; static u32 badM; 
static int PV=-1; static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n);
  int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); if(PV>=0&&(u==PV||mate[u]==PV)) continue; u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); if(PV>=0&&mate[u]==PV) continue; u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }
static void rec(int v,int sz){ while(v<n&&mate[v]!=-1) v++;
  if(v==n){ // maximality
    for(int a=0;a<n;a++) if(mate[a]==-2&&a!=PV) for(u32 q=adj[a]>>(a+1)<<(a+1);q;q&=q-1){int b=__builtin_ctz(q); if(mate[b]==-2&&b!=PV) return;}
    for(int a=0;a<n;a++) if(mate[a]==-2) mate[a]=-1; 
    int l=lM(); nM++; int mar=l-(2*tauG+1); if(mar<minmar){minmar=mar; badM=0; for(int a=0;a<n;a++) if(mate[a]>a) badM|=(1u<<a)|(1u<<mate[a]);} if(mar<0)failBM++; if(l<tauG+sz)failZ++;
    for(int a=0;a<n;a++) if(mate[a]==-1) mate[a]=-2; return; }
  // v unprocessed (mate -1): option unmatched (mark -2), or match with a later free neighbour
  mate[v]=-2; rec(v+1,sz); mate[v]=-1; if(v==PV) return;
  for(u32 q=adj[v];q;q&=q-1){int u=__builtin_ctz(q); if(mate[u]==-1&&u>v&&u!=PV){ mate[v]=u;mate[u]=v; rec(v+1,sz+1); mate[v]=-1;mate[u]=-1; } } }
int main(int argc,char**argv){ int allowNB=argc>1?atoi(argv[1]):0; static char line[1<<16]; long ng=0,gfail=0,tM=0,tF=0,tZ=0; long hist[64]={0};
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(false); if(!BIP&&!allowNB) continue; tauG=n-F; ng++;
    for(int i=0;i<n;i++)mate[i]=-1; nM=failBM=failZ=0; minmar=99; badM=0; for(PV=0;PV<n;PV++) rec(0,0); PV=-1; tM+=nM; tF+=failBM; tZ+=failZ; hist[min(63,max(0,minmar+20))]++;
    if(failBM||failZ){ gfail++; printf("B n=%d tau=%d nM=%ld failBM=%ld failZ=%ld minmar=%d badM=%x %s\n",n,tauG,nM,failBM,failZ,minmar,badM,gg); } }
  printf("SUM graphs=%ld maxmatchings=%ld failBM_pairs=%ld failZ_pairs=%ld graphs_failing=%ld\n",ng,tM,tF,tZ,gfail);
  printf("HIST min_M l_M-(2tau+1):"); for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%ld",i-20,hist[i]); printf("\n"); }
