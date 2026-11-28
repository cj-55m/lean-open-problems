// nb_sbfast.cpp -- R3b. Theorem SB check, EXISTENTIAL form with early exit: for each connected non-bipartite G,
// is there a minimum OCT O and a colouring chi of G-O such that l_{M_O}(Sp(G,O,chi)) - |O| >= 2tau(G) - oct(G) + 1 ?
// (one-edge variant for O-O edges: oX(lower) ~ o'Y(higher); Lemma SB2 holds for it.)  Prints "NOGOOD g6" for a graph with no good split
// (that would refute the bridge for this graph, not the conjecture). Also counts graphs where the FIRST (O,chi) tried is already good.
#include "cx2_lib.h"
static vector<uint8_t> dp; static int mate[32];
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }

int main(int argc,char**argv){ int maxcol=argc>1?atoi(argv[1]):64; int ALL=argc>2?atoi(argv[2]):0; long below=0; static char line[1<<16]; long ng=0,nog=0,first=0,tried=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(comps(full)!=1) continue; evalFB(true); if(BIP) continue; int n0=n, tau=n-F, oct=n-B; u32 a0[32]; memcpy(a0,adj,sizeof a0); ng++;
    vector<u32> Os; for(u32 S=1;S<full;S++) if(bp_[S]&&__builtin_popcount(S)==B) Os.push_back(full^S);
    bool good=false; int cnt=0;
    for(u32 O:Os){ if(good&&!ALL) break; u32 S=full^O; int k=__builtin_popcount(O); if(n0+k>26) continue;
      int col[32], comp[32], nc=0; for(int i=0;i<n0;i++){col[i]=-1;comp[i]=-1;}
      for(int s=0;s<n0;s++) if((S>>s&1)&&col[s]<0){ col[s]=0; comp[s]=nc; vector<int> st={s}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 q=a0[v]&S;q;q&=q-1){int u=__builtin_ctz(q); if(col[u]<0){col[u]=1-col[v];comp[u]=nc;st.push_back(u);} } } nc++; }
      int ol[32], idx=0; for(int i=0;i<n0;i++) if(O>>i&1) ol[idx++]=i;
      long ncol=1L<<(nc-1); if(ncol>maxcol) ncol=maxcol;
      for(long fm=0;fm<ncol&&(ALL||!good);fm++){
        auto colr=[&](int v){ int c=col[v]; if(comp[v]>0&&((fm>>(comp[v]-1))&1)) c=1-c; return c; };
        n=n0+k; for(int i=0;i<n;i++){adj[i]=0;mate[i]=-1;}
        auto ae=[&](int a,int b){adj[a]|=1u<<b;adj[b]|=1u<<a;};
        for(int i=0;i<n0;i++) if(S>>i&1) for(u32 q=a0[i]&S;q;q&=q-1){int u=__builtin_ctz(q); if(u>i) ae(i,u);}
        for(int j=0;j<k;j++){ int o=ol[j], oX=o, oY=n0+j; ae(oX,oY); mate[oX]=oY; mate[oY]=oX;
          for(u32 q=a0[o]&S;q;q&=q-1){int u=__builtin_ctz(q); if(colr(u)==1) ae(oX,u); else ae(oY,u);}
          for(int j2=j+1;j2<k;j2++) if(a0[o]>>ol[j2]&1){ ae(oX,n0+j2); } }
        int l2=lM(); cnt++; tried++; if(l2-k>=2*tau-oct+1){ if(!good&&cnt==1) first++; good=true; } else { below++; if(ALL) printf("BELOW %s O=%x fm=%ld\n",gg,O,fm); }
        n=n0; memcpy(adj,a0,sizeof a0); } }
    if(!good){nog++; printf("NOGOOD %s tau=%d oct=%d\n",gg,tau,oct); fflush(stdout);} }
  printf("SUM nonbip=%ld nogood=%ld first_try_good=%ld splits_tried=%ld splits_below_need=%ld\n",ng,nog,first,tried,below); }
