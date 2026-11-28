// nb_kbthru.cpp -- nb_split + "KB-through" (KBT-min): for G non-bipartite, MINIMUM O, colouring, EVERY minimum FVS T of G, T' = lift of T to Sp(G,O):
//   exists linear forest L' >= M_O in Sp(G,O) with deg 2 at every vertex of T' and >= 2tau(G)+1 edges   (=> in G: deg 2 on T, through at O, >= 2tau-oct+1 edges).
//   counts quadruples (G,O,col,T): fail / infeasible; per (G,T): no (O,col) works; per G,O,col: fails for some T.
// nb_split.cpp -- R3 "nonbipartite-KB-bridge". Tests the SPLIT BRIDGE lemma and BM on split graphs.
// G connected non-bipartite, O an odd cycle transversal, (X,Y) a proper 2-colouring of G-O.
// Split graph G' = Sp(G,O,X,Y): every o in O becomes an edge oX-oY (the matching M); u in N(o)-O: u in Y -> oX~u, u in X -> oY~u;
//   o~o' in O: mode both=1: oX~o'Y and oY~o'X ; both=0: only (lower index)X ~ (higher index)Y.
// Lemma SB (proved in lemmas/nb_split_bridge.md): G' bipartite connected, tau(G') >= tau(G), l(G) >= l_M(G') - |O|.
// Checks per (G, minimum O, colouring): (i) tau(G')>=tau(G) (ii) l(G) >= l_M(G')-|O| (iii) BM: l_M(G') >= 2tau(G')+1
//   (iv) need: l_M(G')-|O| >= 2tau(G)-oct+1.   usage: nb_split [both=1] [maxcol=16] [allO=0]
#include "cx2_lib.h"
static vector<uint8_t> dp; static int mate[32]; static vector<uint8_t> g2;
static int LmaxT(u32 T){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(g2.size()<N*n)g2.resize(N*n); memset(g2.data(),255,N*n);
  for(u32 S=0;;S++){ uint8_t*gs=&g2[(size_t)S*n]; int hs=(S==0)?0:255; if(S){ for(u32 t=S&~T;t;t&=t-1){int v=__builtin_ctz(t); if(gs[v]<hs)hs=gs[v];} }
    if(S==full) return hs==255?-1:n-hs;
    for(u32 t=S;t;t&=t-1){ int v=__builtin_ctz(t); int c=gs[v]; if(c==255) continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=g2[(size_t)S2*n+e]; if(c<x)x=c;} }
    if(hs<255){ for(u32 q=full&~S&~T;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=g2[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} } } }
static long q4=0,q4fail=0,q4inf=0,gtNo=0,gtAll=0;
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }
int main(int argc,char**argv){ int both=argc>1?atoi(argv[1]):1; int maxcol=argc>2?atoi(argv[2]):16; int allO=argc>3?atoi(argv[3]):0; static char line[1<<16];
  long ng=0,ntr=0,f1=0,f2=0,f3=0,f4=0,gNoGood=0,gEq=0; 
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(comps(full)!=1) continue; evalFB(true); if(BIP) continue; evalP(); int n0=n, tau=n-F, oct=n-B, l=n-P; u32 a0[32]; memcpy(a0,adj,sizeof a0); ng++;
    vector<u32> Ts; { u32 T=(1u<<tau)-1; while(T<=full){ if(acyc_[full^T]) Ts.push_back(T); u32 c=T&-T, r=T+c; T=(((r^T)>>2)/c)|r; } } vector<char> tOK(Ts.size(),0); vector<u32> Os; for(u32 S=1;S<full;S++) if(bp_[S]&&(allO? true : __builtin_popcount(S)==B)) Os.push_back(full^S);
    bool anyGood=false, anyEq=false;
    for(u32 O:Os){ u32 S=full^O; int k=__builtin_popcount(O); if(n0+k>22) continue;
      // components and base colouring of G-O
      int col[32], comp[32], nc=0; for(int i=0;i<n0;i++){col[i]=-1;comp[i]=-1;}
      for(int s=0;s<n0;s++) if((S>>s&1)&&col[s]<0){ col[s]=0; comp[s]=nc; vector<int> st={s}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 q=a0[v]&S;q;q&=q-1){int u=__builtin_ctz(q); if(col[u]<0){col[u]=1-col[v];comp[u]=nc;st.push_back(u);} } } nc++; }
      int ol[32], idx=0; for(int i=0;i<n0;i++) if(O>>i&1) ol[idx++]=i;   // oX keeps index o, oY gets index n0+j
      long ncol=1L<<(nc-1); if(ncol>maxcol) ncol=maxcol;
      for(long fm=0;fm<ncol;fm++){ // flip mask over components 1..nc-1
        auto colr=[&](int v){ int c=col[v]; if(comp[v]>0&&((fm>>(comp[v]-1))&1)) c=1-c; return c; };   // 0 = X, 1 = Y
        n=n0+k; for(int i=0;i<n;i++){adj[i]=0;mate[i]=-1;}
        auto ae=[&](int a,int b){adj[a]|=1u<<b;adj[b]|=1u<<a;};
        for(int i=0;i<n0;i++) if(S>>i&1) for(u32 q=a0[i]&S;q;q&=q-1){int u=__builtin_ctz(q); if(u>i) ae(i,u);}
        for(int j=0;j<k;j++){ int o=ol[j], oX=o, oY=n0+j; ae(oX,oY); mate[oX]=oY; mate[oY]=oX;
          for(u32 q=a0[o]&S;q;q&=q-1){int u=__builtin_ctz(q); if(colr(u)==1) ae(oX,u); else ae(oY,u);}
          for(int j2=j+1;j2<k;j2++) if(a0[o]>>ol[j2]&1){ ae(oX,n0+j2); if(both) ae(oY,ol[j2]); } }
        for(size_t ti=0;ti<Ts.size();ti++){ u32 T=Ts[ti], Tp=T; for(int j=0;j<k;j++) if(T>>ol[j]&1) Tp|=1u<<(n0+j); int lt=LmaxT(Tp); q4++; if(lt<0)q4inf++; if(lt<2*tau+1) q4fail++; else tOK[ti]=1; }
        evalFB(false); int tau2=n-F; bool conn=(comps((1u<<n)-1)==1); int l2=lM(); ntr++;
        if(!BIP||!conn||tau2<tau){f1++; printf("FAIL1 %s O=%x fm=%ld\n",gg,O,fm);} if(l<l2-k){f2++; printf("FAIL2 %s O=%x fm=%ld\n",gg,O,fm);} if(l2<2*tau2+1){f3++; printf("FAILBM %s O=%x fm=%ld l2=%d tau2=%d\n",gg,O,fm,l2,tau2);}
        if(l2-k<2*tau-oct+1) f4++; else anyGood=true; if(l2-k==l) anyEq=true;
        n=n0; memcpy(adj,a0,sizeof a0); } }
    if(!anyGood){gNoGood++; printf("NOGOOD %s\n",gg);} if(anyEq) gEq++; for(size_t ti=0;ti<Ts.size();ti++){ gtAll++; if(!tOK[ti]){ gtNo++; if(gtNo<=5) printf("NOKBT %s T=%x\n",gg,Ts[ti]); } } }
  printf("KBTHRU quadruples=%ld fail=%ld infeasible=%ld pairsGT=%ld pairsGT_without_good_split=%ld\n",q4,q4fail,q4inf,gtAll,gtNo); printf("SUM nonbip=%ld splits=%ld fail_tau_or_bip=%ld fail_contract=%ld fail_BM=%ld splits_below_need=%ld graphs_no_good_split=%ld graphs_with_l_attained=%ld\n",ng,ntr,f1,f2,f3,f4,gNoGood,gEq); }
