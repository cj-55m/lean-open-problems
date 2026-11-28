// nb_bmred.cpp -- R3b. (arg 1 = also apply reduction (e): a vertex of H in no minimum FVS; default on) Irreducible pairs for BM- (Lemma nb_BMred): connected bipartite G', matching M, H = G'/M.
// (G',M) is REDUCIBLE if (a) G' has a cut vertex, or (b) some non-M edge e has tau((G'-e)/M) = tau(H) [G'-e connected],
// or (c) some M-edge e has tau(G'/(M-e)) >= tau(H)+1.  Counts irreducible pairs, splits by |M|, margin l_M - 2tau(H) - 1.
// Also checks sub-claims: SB1a monotonicity tau(G'/(M-e)) >= tau(G'/M)  (FAILMONO).
#include "cx2_lib.h"
static vector<uint8_t> dp, ac; static int mate[32];
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }

static int tauC(u32 skipE_a,u32 skipE_b){ // tau of G'/M with optional edge (a,b) removed (a=b=32: none)
  int id[32],k=0; for(int a=0;a<n;a++){ if(mate[a]>=0&&mate[a]<a) id[a]=id[mate[a]]; else id[a]=k++; }
  u32 ca[32]={0}; for(int a=0;a<n;a++) for(u32 q=adj[a];q;q&=q-1){int b=__builtin_ctz(q); if((a==(int)skipE_a&&b==(int)skipE_b)||(b==(int)skipE_a&&a==(int)skipE_b)) continue; if(id[a]!=id[b]) ca[id[a]]|=1u<<id[b]; }
  size_t N=(size_t)1<<k; if(ac.size()<N)ac.resize(N); int f=0; ac[0]=1; u32 fu=(1u<<k)-1;
  for(u32 S=1;;S++){ int leaf=-1; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=ca[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} ac[S]=leaf>=0?ac[S^(1u<<leaf)]:0; int c=__builtin_popcount(S); if(ac[S]&&c>f)f=c; if(S==fu)break; }
  return k-f; }
static int EOPT=1; static bool cutv; static long nP,nIrr,fMono,irrByM[16],hist[64],nIrrNonEmpty; static const char*G6; static int minIrrMar=99;
static void evalM(int sz){ nP++; if(cutv) return; int t=tauC(32,32);
  // (c)
  for(int a=0;a<n;a++) if(mate[a]>a){ int b=mate[a]; mate[a]=mate[b]=-1; int t2=tauC(32,32); mate[a]=b; mate[b]=a; if(t2<t){fMono++; printf("FAILMONO %s\n",G6);} if(t2>=t+1) return; }
  // (e) every vertex of H in some minimum FVS: delete u (and its mate) from G'
  if(EOPT) for(int a=0;a<n;a++){ if(mate[a]>=0&&mate[a]<a) continue; u32 D=1u<<a; if(mate[a]>=0) D|=1u<<mate[a]; u32 sv[32]; memcpy(sv,adj,sizeof sv);
    for(int i=0;i<n;i++){ if(D>>i&1) adj[i]=0; else adj[i]&=~D; } int t2=tauC(32,32); memcpy(adj,sv,sizeof sv); if(t2==t) return; }
  // (b)
  for(int a=0;a<n;a++) for(u32 q=adj[a];q;q&=q-1){int b=__builtin_ctz(q); if(b<a||mate[a]==b) continue; adj[a]^=1u<<b; adj[b]^=1u<<a; bool con=comps((1u<<n)-1)==1; int t2=con?tauC(32,32):-1; adj[a]^=1u<<b; adj[b]^=1u<<a; if(con&&t2==t) return; }
  nIrr++; irrByM[min(sz,15)]++; if(sz>0) nIrrNonEmpty++; int mar=lM()-(2*t+1); hist[min(63,max(0,mar+20))]++; if(mar<minIrrMar) minIrrMar=mar;
  if(sz>0){ u32 mm=0; for(int a=0;a<n;a++) if(mate[a]>a) mm|=1u<<a; printf("IRR %s |M|=%d Mlow=%x tau=%d margin=%d\n",G6,sz,mm,t,mar);} }
static void rec(int v,int sz){ while(v<n&&mate[v]!=-1) v++;
  if(v==n){ for(int a=0;a<n;a++) if(mate[a]==-2) mate[a]=-1; evalM(sz); for(int a=0;a<n;a++) if(mate[a]==-1) mate[a]=-2; return; }
  mate[v]=-2; rec(v+1,sz); mate[v]=-1;
  for(u32 q=adj[v];q;q&=q-1){int u=__builtin_ctz(q); if(mate[u]==-1&&u>v){ mate[v]=u;mate[u]=v; rec(v+1,sz+1); mate[v]=-1;mate[u]=-1; } } }
int main(int argc,char**argv){ EOPT=argc>1?atoi(argv[1]):1; static char line[1<<16]; long ng=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue; G6=gg;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(false); if(!BIP) continue; ng++; cutv=!twoconn();
    for(int i=0;i<n;i++)mate[i]=-1; rec(0,0); }
  printf("SUM graphs=%ld pairs=%ld irreducible=%ld irreducible_with_M_nonempty=%ld failMono=%ld minIrrMargin=%d\nIRRBYM:",ng,nP,nIrr,nIrrNonEmpty,fMono,minIrrMar);
  for(int i=0;i<16;i++) if(irrByM[i]) printf(" %d:%ld",i,irrByM[i]); printf("\nHISTMAR:"); for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%ld",i-20,hist[i]); printf("\n"); }
