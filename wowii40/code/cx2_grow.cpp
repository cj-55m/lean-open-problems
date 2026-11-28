// cx2_grow: grow bipartite H1-domain graphs (2-connected, bipartite, p > scat) and test the star-forest inequality (ST) 2*st >= n+p+1.
// usage: cx2_grow p K seed < seeds.g6   : for each seed (n<=22, graph6 last token) try K random "adjacent pair" extensions
//          (new x on side A, new y on side B, x~y, x gets 1..2 neighbours in B, y gets 1..2 neighbours in A)  -> n+2 vertices
//        cx2_grow e K seed < seeds.g6   : K random single cross-pair flips (same n)
// prints "G n p sc f st slack slackST g6" for every mutant in the domain; "STFAIL ..." additionally if 2*st < n+p+1;
// final line "SUM mutants twoconn nontraceable domain minslack minslackST".
#include "cx2_lib.h"
static long budget; static u32 fullm;
static bool dfs(int v,u32 vis){ if(vis==fullm) return true; if(--budget<0) return false; u32 cand=adj[v]&~vis;
  while(cand){ int best=-1,bd=99; for(u32 t=cand;t;t&=t-1){int u=__builtin_ctz(t); int d=__builtin_popcount(adj[u]&~vis); if(d<bd){bd=d;best=u;}} cand&=~(1u<<best); if(dfs(best,vis|(1u<<best))) return true; if(budget<0) return false; }
  return false; }
static bool isStar(u32 S){ for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=adj[v]&S; if(nb&(nb-1)){ for(u32 q=nb;q;q&=q-1){int u=__builtin_ctz(q); u32 nu=adj[u]&S; if(nu&(nu-1)) return false; } } } return true; }
long cm=0,c2=0,cnt_=0,cd=0; int minS=99,minST=99;
static void evalMut(){ cm++; fullm=(1u<<n)-1; if(!twoconn()) return; c2++;
  int s=0,sd=99; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<sd){sd=d;s=v;}} budget=2000; if(dfs(s,1u<<s)) return;
  evalP(); if(P==1) return; cnt_++; if(evalScat(P)>=P) return; cd++;
  evalFB(false); int st=0; for(u32 S=1;;S++){ int c=__builtin_popcount(S); if(c>st&&acyc_[S]&&isStar(S)) st=c; if(S==fullm)break; }
  int sl=2*F-n-P-1, sst=2*st-n-P-1; minS=min(minS,sl); minST=min(minST,sst);
  printf("G %d %d %d %d %d %d %d %s\n",n,P,SC,F,st,sl,sst,g6str().c_str()); if(sst<0) printf("STFAIL %d %d %d %d %d %d %d %s\n",n,P,SC,F,st,sl,sst,g6str().c_str()); fflush(stdout); }
int main(int argc,char**argv){ char mode=argv[1][0]; int K=atoi(argv[2]); mt19937_64 rng(atoll(argv[3])); static char line[4096];
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(!bipf(full)||comps(full)!=1) continue; u32 A=1,seen=1,fr=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nb=adj[v]&~seen; seen|=nb; fr|=nb; if(!((A>>v)&1)) A|=nb;} u32 Bs=full^A;
    // recompute A properly by BFS layers
    { int col[32]; for(int i=0;i<n;i++)col[i]=-1; col[0]=0; vector<int> st{0}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 t=adj[v];t;t&=t-1){int u=__builtin_ctz(t); if(col[u]<0){col[u]=1-col[v];st.push_back(u);} } } A=0; for(int i=0;i<n;i++) if(col[i]==0) A|=1u<<i; Bs=full^A; }
    vector<int> va,vb; for(int i=0;i<n;i++) ((A>>i)&1? va:vb).push_back(i);
    for(int k=0;k<K;k++){
      if(mode=='e'){ int u=va[rng()%va.size()], v=vb[rng()%vb.size()]; adj[u]^=1u<<v; adj[v]^=1u<<u; if(comps(full)==1) evalMut(); adj[u]^=1u<<v; adj[v]^=1u<<u; }
      else { if(n>=23) break; int nn=n,x=nn,y=nn+1; u32 T1=0,T2=0; int k1=1+rng()%2,k2=1+rng()%2; while(__builtin_popcount(T1)<k1) T1|=1u<<vb[rng()%vb.size()]; while(__builtin_popcount(T2)<k2) T2|=1u<<va[rng()%va.size()];
        n=nn+2; adj[x]=T1|(1u<<y); adj[y]=T2|(1u<<x); for(u32 t=T1;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<x; for(u32 t=T2;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<y; evalMut();
        for(u32 t=T1;t;t&=t-1)adj[__builtin_ctz(t)]&=~(1u<<x); for(u32 t=T2;t;t&=t-1)adj[__builtin_ctz(t)]&=~(1u<<y); adj[x]=adj[y]=0; n=nn; } } }
  printf("SUM mutants=%ld twoconn=%ld nontraceable=%ld domain=%ld minslack=%d minslackST=%d\n",cm,c2,cnt_,cd,minS,minST); }
