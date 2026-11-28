// nb_kbt.cpp -- T-structured BM- ("KBT"): bipartite G, every matching M, EVERY minimum FVS Tc of H=G/M, T' = preimage of Tc in G:
//   exists linear forest L >= M in G with deg_L(x)=2 for all x in T' and |E(L)| >= 2tau(H)+1.  argv[2]=1: additionally no L-edge inside T' except M-edges (KBTs).
//   counts: triples, fail, infeasible (no L with the degree condition at all).  Derived from nb_bmm.cpp
// nb_bmm.cpp -- R3 "nonbipartite-KB-bridge".  Statement BM- (BM-minus), the corrected bridge statement:
//   connected bipartite G (n>=2), EVERY matching M (all matchings, not only maximal):  l_M(G) >= 2 tau(G/M) + 1,
//   where G/M = simple graph obtained by contracting the edges of M, l_M = max #edges of a linear forest containing M.
// Also counts BM (l_M >= 2tau(G)+1, FALSE at n=12) and the mixed need  BMo: l_M >= 2tau(G/M) - oct(G/M) + 1 + |M|  (what Conj40(G/M) needs via Lemma SB)
// output: "F ..." per graph with a BM- failure; SUM; histogram of min_M [l_M - 2tau(G/M) - 1].
#include "cx2_lib.h"
static vector<uint8_t> dp, ac; static int mate[32]; static long nM, fBM, fBMm, fBMo; static int minmar, tauG; static u32 badM; static int WANTO=0, STRICT=0; static long nTr,fK,inf_; static vector<uint8_t> g2;
static int LmaxT(u32 T){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(g2.size()<N*n)g2.resize(N*n); memset(g2.data(),255,N*n);
  for(u32 S=0;;S++){ uint8_t*gs=&g2[(size_t)S*n]; int hs=(S==0)?0:255; if(S){ for(u32 t=S&~T;t;t&=t-1){int v=__builtin_ctz(t); if(gs[v]<hs)hs=gs[v];} }
    if(S==full) return hs==255?-1:n-hs;
    for(u32 t=S;t;t&=t-1){ int v=__builtin_ctz(t); int c=gs[v]; if(c==255) continue; u32 ext=adj[v]&~S; if(STRICT&&((T>>v)&1)) ext&=~T; for(u32 q=ext;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=g2[(size_t)S2*n+e]; if(c<x)x=c;} }
    if(hs<255){ for(u32 q=full&~S&~T;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=g2[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} } } }
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }
static bool bipc(const u32*ca,int k,u32 S){ int col[32]; for(int i=0;i<k;i++)col[i]=-1; for(int s=0;s<k;s++) if((S>>s&1)&&col[s]<0){ col[s]=0; int st[32],sp=0; st[sp++]=s; while(sp){int v=st[--sp]; for(u32 q=ca[v]&S;q;q&=q-1){int u=__builtin_ctz(q); if(col[u]<0){col[u]=1-col[v];st[sp++]=u;} else if(col[u]==col[v]) return false;} } } return true; }
static void evalM(int sz){ // contracted graph
  int id[32],k=0; for(int a=0;a<n;a++){ if(mate[a]>=0&&mate[a]<a) id[a]=id[mate[a]]; else id[a]=k++; }
  u32 ca[32]={0}; for(int a=0;a<n;a++) for(u32 q=adj[a];q;q&=q-1){int b=__builtin_ctz(q); if(id[a]!=id[b]) ca[id[a]]|=1u<<id[b]; }
  size_t N=(size_t)1<<k; if(ac.size()<N)ac.resize(N); int f=0,b=0; ac[0]=1; u32 fu=(1u<<k)-1;
  for(u32 S=1;;S++){ int leaf=-1; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=ca[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} ac[S]=leaf>=0?ac[S^(1u<<leaf)]:0; int c=__builtin_popcount(S); if(ac[S]&&c>f)f=c; if(WANTO&&c>b&&bipc(ca,k,S))b=c; if(S==fu)break; }
  int tauC=k-f; int l=lM(); nM++; if(tauC>0){ u32 Tc=(1u<<tauC)-1; while(Tc<=fu){ if(ac[fu^Tc]){ u32 T=0; for(int a=0;a<n;a++) if(Tc>>id[a]&1) T|=1u<<a; int lt=LmaxT(T); nTr++; if(lt<0)inf_++; if(lt<2*tauC+1){ fK++; if(fK<=3) printf("KF n=%d T=%x M=%x lt=%d need=%d lM=%d\n",n,T,badM,lt,2*tauC+1,l); } } u32 c=Tc&-Tc, r=Tc+c; Tc=(((r^Tc)>>2)/c)|r; if(tauC==k)break; } } if(l<2*tauG+1) fBM++; int mar=l-(2*tauC+1); if(mar<0) fBMm++; if(WANTO){ int octC=k-b; if(l<2*tauC-octC+1+sz) fBMo++; }
  if(mar<minmar){minmar=mar; badM=0; for(int a=0;a<n;a++) if(mate[a]>=0) badM|=1u<<a;} }
static void rec(int v,int sz){ while(v<n&&mate[v]!=-1) v++;
  if(v==n){ for(int a=0;a<n;a++) if(mate[a]==-2) mate[a]=-1; evalM(sz); for(int a=0;a<n;a++) if(mate[a]==-1) mate[a]=-2; return; }
  mate[v]=-2; rec(v+1,sz); mate[v]=-1;
  for(u32 q=adj[v];q;q&=q-1){int u=__builtin_ctz(q); if(mate[u]==-1&&u>v){ mate[v]=u;mate[u]=v; rec(v+1,sz+1); mate[v]=-1;mate[u]=-1; } } }
int main(int argc,char**argv){ WANTO=argc>1?atoi(argv[1]):0; STRICT=argc>2?atoi(argv[2]):0; static char line[1<<16]; long ng=0,tM=0,t1=0,t2=0,t3=0; long hist[64]={0};
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(false); if(!BIP) continue; tauG=n-F; ng++;
    for(int i=0;i<n;i++)mate[i]=-1; nM=fBM=fBMm=fBMo=0; minmar=99; badM=0; rec(0,0); tM+=nM; t1+=fBM; t2+=fBMm; t3+=fBMo; hist[min(63,max(0,minmar+20))]++;
    if(fBMm) printf("F n=%d tau=%d nM=%ld failBM=%ld failBMminus=%ld minmar=%d badM=%x %s\n",n,tauG,nM,fBM,fBMm,minmar,badM,gg); }
  printf("SUM graphs=%ld matchings=%ld failBM=%ld failBMminus=%ld failBMo=%ld\n",ng,tM,t1,t2,t3);
  printf("KBT triples=%ld fail=%ld infeasible=%ld\n",nTr,fK,inf_); printf("HIST min_M l_M-(2tau(G/M)+1):"); for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%ld",i-20,hist[i]); printf("\n"); }
