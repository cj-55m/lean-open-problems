// nb_bmredchk.cpp -- R3b. Checks the general (BM- free) inequalities used in the proof of Lemma nb_BMred, for every connected bipartite
// G', every matching M, every cut vertex c (with the partition chosen as in the proof), and every M-edge e:
//  (E)  l_M(G') >= l_{M-e}(G') - 2                                    [M-edge step]
//  (T1) tau(H) <= tau(H1)+tau(H2), and <= tau1+tau2-1 when w in a min FVS of both (i.e. tau(Hi-w)=tau_i-1 for i=1,2)
//  (A)  l_M(G') >= l(G1,M1) + sum_j l(C_j)             C_j = comps of G2-c          (always valid construction)
//  (B1) l_M(G') >= l(G1,M1) + l(G2,M2) - 2
//  (B2) c matched to c' in G1: l_M(G') >= l(G2,M2) - 1 + sum_j l(D_j, M1-cc') - [D_1 nontrivial] + 1, D_j comps of G1-c, c' in D_1
//       c unmatched: l_M(G') >= l(G2,M2) + sum_j l(D_j)
//  (DEC) the case analysis: in the case selected by the tau values, the bound >= 2tau(H)+1 whenever all pieces satisfy BM-.
#include "cx2_lib.h"
static vector<uint8_t> dp, ac; static int mate[32];
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }

static int tauC(){ int id[32],k=0; for(int a=0;a<n;a++){ if(mate[a]>=0&&mate[a]<a) id[a]=id[mate[a]]; else id[a]=k++; }
  u32 ca[32]={0}; for(int a=0;a<n;a++) for(u32 q=adj[a];q;q&=q-1){int b=__builtin_ctz(q); if(id[a]!=id[b]) ca[id[a]]|=1u<<id[b]; }
  if(k==0) return 0; size_t N=(size_t)1<<k; if(ac.size()<N)ac.resize(N); int f=0; ac[0]=1; u32 fu=(1u<<k)-1;
  for(u32 S=1;;S++){ int leaf=-1; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=ca[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} ac[S]=leaf>=0?ac[S^(1u<<leaf)]:0; int c=__builtin_popcount(S); if(ac[S]&&c>f)f=c; if(S==fu)break; }
  return k-f; }
// evaluate on induced subgraph W with matching restricted (edges with both ends in W; 'drop' = vertex whose M-edge is ignored, or -1)
static int N0; static u32 A0[32]; static int MATE0[32];
static void sub(u32 W,int drop,int &tau,int &l){ int id[32],k=0; for(int a=0;a<N0;a++) if(W>>a&1) id[a]=k++;
  n=k; for(int a=0;a<N0;a++) if(W>>a&1){ int x=id[a]; adj[x]=0; for(u32 q=A0[a]&W;q;q&=q-1) adj[x]|=1u<<id[__builtin_ctz(q)]; int m=MATE0[a]; mate[x]=(m>=0&&(W>>m&1)&&a!=drop&&m!=drop)?id[m]:-1; }
  tau=tauC(); l=lM(); n=N0; memcpy(adj,A0,sizeof A0); memcpy(mate,MATE0,sizeof MATE0); }
static vector<u32> compsOf(u32 S){ vector<u32> r; u32 rem=S; while(rem){u32 seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} r.push_back(seen); rem&=~seen;} return r; }
static long nP,nCut,fE,fT1,fA,fB1,fB2,fDEC,cA,cB1,cB2; static const char*G6;
static void evalM(){ nP++; memcpy(A0,adj,sizeof A0); memcpy(MATE0,mate,sizeof mate); N0=n; u32 full=(1u<<n)-1; int tau,l; sub(full,-1,tau,l);
  for(int a=0;a<n;a++) if(MATE0[a]>a){ int t2,l2; sub(full,a,t2,l2); if(l<l2-2){fE++; printf("FAILE %s\n",G6);} }
  for(int c=0;c<n;c++){ u32 R=full^(1u<<c); vector<u32> D=compsOf(R); if(D.size()<2) continue; nCut++;
    int cp=MATE0[c]; int j2=-1; for(int j=(int)D.size()-1;j>=0;j--) if(cp<0||!(D[j]>>cp&1)){j2=j;break;}
    u32 G2=D[j2]|(1u<<c), G1=full^D[j2]; int t1,l1,t2,l2,t2w,l2w,t1w,l1w; sub(G1,-1,t1,l1); sub(G2,-1,t2,l2);
    // tau(H2-w): G2-c (c unmatched in G2). tau(H1-w): G1-c-c' (or G1-c)
    sub(G2^(1u<<c),-1,t2w,l2w); u32 G1w=G1^(1u<<c); if(cp>=0) G1w^=1u<<cp; sub(G1w,-1,t1w,l1w);
    bool both=(t2w==t2-1)&&(t1w==t1-1); if(tau>t1+t2||(both&&tau>t1+t2-1)){fT1++; printf("FAILT1 %s c=%d\n",G6,c);}
    int sumC=0, sumCbm=0; for(u32 C:compsOf(G2^(1u<<c))){ int tc,lc; sub(C,-1,tc,lc); sumC+=lc; } int bA=l1+sumC; if(l<bA){fA++; printf("FAILA %s c=%d\n",G6,c);}
    int bB1=l1+l2-2; if(l<bB1){fB1++; printf("FAILB1 %s c=%d\n",G6,c);}
    int sumD=0, tauK=0, nontrivBM=0; bool d1nt=false; for(u32 C:compsOf(G1^(1u<<c))){ int tc,lc; sub(C,c,tc,lc); sumD+=lc; tauK+=tc; if(__builtin_popcount(C)>=2) nontrivBM++; if(cp>=0&&(C>>cp&1)&&__builtin_popcount(C)>=2) d1nt=true; }
    int bB2 = cp>=0 ? l2-1+sumD-(d1nt?1:0)+1 : l2+sumD; if(l<bB2){fB2++; printf("FAILB2 %s c=%d\n",G6,c);}
    // decision: bound in selected case, using BM- lower bounds for the pieces in place of actual values
    int need=2*tau+1, ok=1;
    if(t2w==t2){ cA++; int sc=0; for(u32 C:compsOf(G2^(1u<<c))){int tc,lc; sub(C,-1,tc,lc); if(__builtin_popcount(C)>=2) sc+=2*tc+1;} if(2*t1+1+sc<need) ok=0; }
    else if(t1w==t1-1){ cB1++; if(2*t1+1+2*t2+1-2<need) ok=0; }
    else { cB2++; int sc=0; for(u32 C:compsOf(G1^(1u<<c))){int tc,lc; sub(C,c,tc,lc); if(__builtin_popcount(C)>=2) sc+=2*tc+1;} int bb= cp>=0 ? 2*t2+1-1+sc-(d1nt?1:0)+1 : 2*t2+1+sc; if(bb<need) ok=0; }
    if(!ok){fDEC++; printf("FAILDEC %s c=%d\n",G6,c);} }
}
static void rec(int v){ while(v<n&&mate[v]!=-1) v++;
  if(v==n){ for(int a=0;a<n;a++) if(mate[a]==-2) mate[a]=-1; evalM(); for(int a=0;a<n;a++) if(mate[a]==-1) mate[a]=-2; return; }
  mate[v]=-2; rec(v+1); mate[v]=-1;
  for(u32 q=adj[v];q;q&=q-1){int u=__builtin_ctz(q); if(mate[u]==-1&&u>v){ mate[v]=u;mate[u]=v; rec(v+1); mate[v]=-1;mate[u]=-1; } } }
int main(){ static char line[1<<16]; long ng=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue; G6=gg;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; if(!bipf(full)) continue; ng++; for(int i=0;i<n;i++)mate[i]=-1; rec(0); }
  printf("SUM graphs=%ld pairs=%ld cutinstances=%ld caseA=%ld caseB1=%ld caseB2=%ld | fail E=%ld T1=%ld A=%ld B1=%ld B2=%ld DEC=%ld\n",ng,nP,nCut,cA,cB1,cB2,fE,fT1,fA,fB1,fB2,fDEC); }
