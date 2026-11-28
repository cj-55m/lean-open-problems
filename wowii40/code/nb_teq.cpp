// nb_teq.cpp -- R3b "nonbipartite-KB-bridge" (second pass).
// For connected non-bipartite G, minimum OCT O, colouring chi, split graph G' = Sp(G,O,chi) (one-edge variant for O-O edges, both=0,
// or both variant both=1), M = split matching.  Measures:
//  Q1  d = tau(G') - tau(G) >= 0 (Lemma SB1). Does SOME (O,chi) have d = 0 ?  (then BM- on that pair is the plain BM, tau(G'))
//  Q2  KS (Claim K with forced split matching): for a minimum FVS T' of G': a linear forest L of G' with M subset L,
//      deg_L(t) = 2 for all t in T', |E(L)| >= 2 tau(G) + 1.   (=> Conj40(G) by Theorem SB, since l(G) >= |E(L)| - |O|)
//      reports per (O,chi): every T' ok / some T' ok / none;  per graph: exists (O,chi,T') ok ; exists (O,chi) with every T' ok.
//  Also the need: l_M(G') >= 2tau(G)+1 (SB inequality).
// usage: nb_teq [both=0] [maxcol=16]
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
int main(int argc,char**argv){ int both=argc>1?atoi(argv[1]):0; int maxcol=argc>2?atoi(argv[2]):16; static char line[1<<16];
  long ng=0,npairs=0,gQ1=0,gQ2some=0,gQ2every=0,pd0=0,pEvery=0,pSome=0,pNone=0,needfail=0,gNeed=0; long dh[16]={0};
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(n<2||comps(full)!=1) continue; evalFB(true); if(BIP) continue; int n0=n, tau=n-F, oct=n-B; u32 a0[32]; memcpy(a0,adj,sizeof a0); ng++;
    vector<u32> Os; for(u32 S=1;S<full;S++) if(bp_[S]&&__builtin_popcount(S)==B) Os.push_back(full^S);
    bool q1=false,q2s=false,q2e=false,needok=false; int mind=99;
    for(u32 O:Os){ u32 S=full^O; int k=__builtin_popcount(O); if(n0+k>24) continue;
      int col[32], comp[32], nc=0; for(int i=0;i<n0;i++){col[i]=-1;comp[i]=-1;}
      for(int s=0;s<n0;s++) if((S>>s&1)&&col[s]<0){ col[s]=0; comp[s]=nc; vector<int> st={s}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 q=a0[v]&S;q;q&=q-1){int u=__builtin_ctz(q); if(col[u]<0){col[u]=1-col[v];comp[u]=nc;st.push_back(u);} } } nc++; }
      int ol[32], idx=0; for(int i=0;i<n0;i++) if(O>>i&1) ol[idx++]=i;
      long ncol=1L<<(nc-1); if(ncol>maxcol) ncol=maxcol;
      for(long fm=0;fm<ncol;fm++){
        auto colr=[&](int v){ int c=col[v]; if(comp[v]>0&&((fm>>(comp[v]-1))&1)) c=1-c; return c; };
        n=n0+k; for(int i=0;i<n;i++){adj[i]=0;mate[i]=-1;}
        auto ae=[&](int a,int b){adj[a]|=1u<<b;adj[b]|=1u<<a;};
        for(int i=0;i<n0;i++) if(S>>i&1) for(u32 q=a0[i]&S;q;q&=q-1){int u=__builtin_ctz(q); if(u>i) ae(i,u);}
        for(int j=0;j<k;j++){ int o=ol[j], oX=o, oY=n0+j; ae(oX,oY); mate[oX]=oY; mate[oY]=oX;
          for(u32 q=a0[o]&S;q;q&=q-1){int u=__builtin_ctz(q); if(colr(u)==1) ae(oX,u); else ae(oY,u);}
          for(int j2=j+1;j2<k;j2++) if(a0[o]>>ol[j2]&1){ ae(oX,n0+j2); if(both) ae(oY,ol[j2]); } }
        evalFB(false); int tau2=n-F; int d=tau2-tau; if(d<mind) mind=d; dh[min(d,15)]++; npairs++; if(d==0){pd0++; q1=true;}
        int lm=lMT(0); if(lm>=2*tau+1) needok=true; else needfail++;
        u32 fullp=(1u<<n)-1; int okc=0,tot=0;
        for(u32 A=0;;A++){ if(acyc_[A]&&__builtin_popcount(A)==F){ u32 Tm=fullp^A; tot++; int v=lMT(Tm); if(v>=2*tau+1) okc++; } if(A==fullp)break; }
        if(okc==tot){pEvery++; q2e=true;} if(okc>0){pSome++; q2s=true;} if(okc==0) pNone++;
        n=n0; memcpy(adj,a0,sizeof a0); } }
    if(q1)gQ1++; else printf("NOQ1 %s tau=%d oct=%d mind=%d\n",gg,tau,oct,mind);
    if(q2s)gQ2some++; else printf("NOQ2SOME %s\n",gg); if(q2e)gQ2every++; else printf("NOQ2EVERY %s\n",gg); if(needok) gNeed++; else printf("NONEED %s\n",gg);
  }
  printf("SUM nonbip=%ld pairs=%ld graphs_Q1(d=0 some)=%ld graphs_Q2some=%ld graphs_Q2every(some O,chi)=%ld graphs_need=%ld | pairs d0=%ld everyT=%ld someT=%ld noT=%ld needfail=%ld\n",ng,npairs,gQ1,gQ2some,gQ2every,gNeed,pd0,pEvery,pSome,pNone,needfail);
  printf("HIST d:"); for(int i=0;i<16;i++) if(dh[i]) printf(" %d:%ld",i,dh[i]); printf("\n"); }
