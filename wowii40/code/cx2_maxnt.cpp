// cx2_maxnt: hunt for a NON-TRACEABLE balanced bipartite graph (m+m) with f = m+1  (= a bipartite p=2 counterexample; Theorem H).
// Since f is non-increasing under edge addition, min f over non-traceable graphs is attained on EDGE-MAXIMAL non-traceable
// balanced bipartite graphs (adding any X-Y non-edge creates a Hamiltonian path).  We do local search over those:
//   state = edge-maximal non-traceable graph; move = delete k random edges, then re-saturate in random order;
//   objective = f + 0.08*log2(#maximum induced forests)   (lexicographic-ish), Metropolis.
// All states are CONNECTED (deletions that disconnect are rejected; disconnected graphs are outside the conjecture).
// usage: cx2_maxnt sa m iters seed [seedfile]     (X = 0..m-1, Y = m..2m-1; seedfile graphs must be balanced bipartite with 2m vertices,
//                                                  they are relabelled; without seedfile start from a random sparse non-traceable graph)
//        cx2_maxnt stat  < graph6    : histogram of gap = f-m-1 over the balanced bipartite NON-traceable connected input graphs
// output (sa): "NT m f gap nmax scat edges g6" for each new record of (gap, nmax).  gap = f - m - 1 (counterexample iff gap = 0).
#include "cx2_lib.h"
static vector<u32> reach; static long budget; static u32 fullm; static mt19937_64 rng;
static bool dfs(int v,u32 vis){ if(vis==fullm) return true; if(--budget<0) return false; u32 cand=adj[v]&~vis;
  while(cand){ int best=-1,bd=99; for(u32 t=cand;t;t&=t-1){int u=__builtin_ctz(t); int d=__builtin_popcount(adj[u]&~vis); if(d<bd){bd=d;best=u;}} cand&=~(1u<<best); if(dfs(best,vis|(1u<<best))) return true; if(budget<0) return false; }
  return false; }
static bool traceable(){ fullm=(1u<<n)-1; if(comps(fullm)!=1) return false;
  for(int tr=0;tr<6;tr++){ int s=rng()%n; if(tr==0){int sd=99; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<sd){sd=d;s=v;}}} budget=400; if(dfs(s,1u<<s)) return true; }
  size_t N=(size_t)1<<n; if(reach.size()<N) reach.resize(N); reach[0]=0;
  for(u32 S=1;;S++){ if(!(S&(S-1))) reach[S]=S; else { u32 r=0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; } if(S==fullm) break; }
  return reach[fullm]!=0; }
static long NMAX;
static void evalF(){ alloc_(); u32 full=(1u<<n)-1; int f=0; long cnt=0; acyc_[0]=1;
  for(u32 S=1;;S++){ int leaf=-1; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    acyc_[S]= leaf>=0 ? acyc_[S^(1u<<leaf)] : 0; if(acyc_[S]){ int c=__builtin_popcount(S); if(c>f){f=c;cnt=1;} else if(c==f) cnt++; } if(S==full)break; }
  F=f; NMAX=cnt; }
int main(int argc,char**argv){ string md=argv[1];
  if(md=="stat"){ static char line[4096]; map<pair<int,int>,long> hist; map<pair<int,int>,string> ex; long tot=0,bal=0,nt=0;
    while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue; tot++; u32 full=(1u<<n)-1;
      if(comps(full)!=1||!bipf(full)) continue; // sides
      int col[32]; for(int i=0;i<n;i++)col[i]=-1; col[0]=0; vector<int> st{0}; int c0=1; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 t=adj[v];t;t&=t-1){int u=__builtin_ctz(t); if(col[u]<0){col[u]=1-col[v]; c0+=col[u]==0; st.push_back(u);} } }
      if(2*c0!=n) continue; bal++; if(traceable()) continue; nt++; evalF(); int sc=evalScat(); hist[{F-n/2-1,sc}]++; if(!ex.count({F-n/2-1,sc})) ex[{F-n/2-1,sc}]=gg; }
    printf("STAT total=%ld balanced_bip_conn=%ld nontraceable=%ld\n",tot,bal,nt); for(auto&kv:hist) printf("  gap=%d scat=%d : %ld   e.g. %s\n",kv.first.first,kv.first.second,kv.second,ex[kv.first].c_str()); return 0; }
  int m=atoi(argv[2]); long iters=atol(argv[3]); rng.seed(atoll(argv[4])); n=2*m; u32 full=(1u<<n)-1; uniform_real_distribution<double> U(0,1);
  vector<string> seeds; if(argc>5){ ifstream in(argv[5]); string l; while(getline(in,l)){ if(l.empty()) continue; size_t q=l.rfind(' '); string g=(q==string::npos)?l:l.substr(q+1); if(g[0]-63==n) seeds.push_back(g);} }
  auto saturate=[&](){ vector<pair<int,int>> ne; for(int x=0;x<m;x++)for(int y=m;y<n;y++) if(!((adj[x]>>y)&1)) ne.push_back({x,y}); shuffle(ne.begin(),ne.end(),rng);
    for(auto&e:ne){ adj[e.first]|=1u<<e.second; adj[e.second]|=1u<<e.first; if(traceable()){ adj[e.first]&=~(1u<<e.second); adj[e.second]&=~(1u<<e.first);} } };
  double scpen=getenv("SCPEN")?atof(getenv("SCPEN")):0; // SCPEN>0: penalise scat>=2, i.e. search inside 'non-traceable AND scattering number 1'
  auto objf=[&](){ evalF(); double v=F+0.08*log2(1.0+NMAX); if(scpen>0&&evalScat(2)>=2) v+=scpen; return v; };
  int bestgap=99; long bestn=1L<<60;
  for(int restart=0;;restart++){
    for(int i=0;i<n;i++)adj[i]=0; bool ok=false;
    if(!seeds.empty()){ string g=seeds[rng()%seeds.size()]; readg6(g.c_str()); u32 a0[32]; for(int i=0;i<n;i++)a0[i]=adj[i]; int col[32]; for(int i=0;i<n;i++)col[i]=-1; bool good=true;
      for(int s=0;s<n;s++) if(col[s]<0){ col[s]=0; vector<int> st{s}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 t=a0[v];t;t&=t-1){int u=__builtin_ctz(t); if(col[u]<0){col[u]=1-col[v];st.push_back(u);} else if(col[u]==col[v]) good=false; } } }
      int id[32],cx=0,cy=m; for(int i=0;i<n;i++) id[i]= col[i]==0? cx++ : cy++; if(good&&cx==m){ for(int i=0;i<n;i++)adj[i]=0; for(int i=0;i<n;i++)for(u32 t=a0[i];t;t&=t-1){int u=__builtin_ctz(t); adj[id[i]]|=1u<<id[u];} ok=!traceable(); }
      if(!ok){ for(int i=0;i<n;i++)adj[i]=0; } }
    if(!ok){ // random connected sparse bipartite graph (random spanning tree + a few edges), retried until non-traceable
      do{ for(int i=0;i<n;i++)adj[i]=0; vector<int> in{0}; vector<int> outv; for(int i=1;i<n;i++)outv.push_back(i); shuffle(outv.begin(),outv.end(),rng);
        while(!outv.empty()){ bool placed=false; for(size_t qi=0;qi<outv.size()&&!placed;qi++){ int v=outv[qi]; vector<int> c; for(int u:in) if((u<m)!=(v<m)) c.push_back(u); if(c.empty()) continue; int u=c[rng()%c.size()]; adj[u]|=1u<<v; adj[v]|=1u<<u; in.push_back(v); outv.erase(outv.begin()+qi); placed=true; } }
        int extra=rng()%(m+1); for(int q=0;q<extra;q++){ int x=rng()%m,y=m+rng()%m; adj[x]|=1u<<y; adj[y]|=1u<<x; } }while(traceable()); }
    saturate(); double cur=objf(); double T=0.25;
    auto rep=[&](){ int gap=F-m-1; if(scpen>0&&evalScat(2)>=2) return; if(gap<bestgap||(gap==bestgap&&NMAX<bestn)){ bestgap=gap;bestn=NMAX; int e=0; for(int i=0;i<m;i++)e+=__builtin_popcount(adj[i]); int sc=evalScat(); printf("NT m=%d f=%d gap=%d nmax=%ld scat=%d edges=%d %s\n",m,F,gap,NMAX,sc,e,g6str().c_str()); fflush(stdout); } };
    rep();
    for(long it=0;it<iters;it++){ u32 sv[32]; for(int i=0;i<n;i++)sv[i]=adj[i];
      int k=1+rng()%4; for(int q=0;q<k;q++){ int x=rng()%m; u32 nb=adj[x]; if(!nb) continue; int c=rng()%__builtin_popcount(nb); u32 t=nb; while(c--)t&=t-1; int y=__builtin_ctz(t); adj[x]&=~(1u<<y); adj[y]&=~(1u<<x); }
      if(comps(full)!=1){ for(int i=0;i<n;i++)adj[i]=sv[i]; continue; }
      saturate(); double nw=objf();
      if(nw<=cur||U(rng)<exp((cur-nw)/T)){ cur=nw; rep(); } else { for(int i=0;i<n;i++)adj[i]=sv[i]; } }
    printf("END m=%d restart=%d cur=%.3f bestgap=%d\n",m,restart,cur,bestgap); fflush(stdout); (void)full;
  }
}
