// cx2_lib.h -- R2 agent "counterexample-domain". Exact f, b, p, scattering number, 2-connectivity, H2 extra hypothesis.
// Bitmask DP, n <= 24.  All globals; single-threaded.
//   f  = max order of an induced forest, b = max order of an induced bipartite subgraph,
//   p  = path cover number, scat = max_{S != V} c(G-S) - |S| (S empty allowed),
//   dom = 2-connected and p > scat  (the residual domain of H1/H2),
//   H2OK = every maximum induced bipartite B has p(G[B]) < p(G).
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u32;
static int n; static u32 adj[32];
static vector<uint8_t> acyc_, bp_, m_; static vector<u32> E_;
static int F, B, P, SC, TC, BIP, H2OK; static u32 ENDS;
static inline int comps(u32 S){int c=0; u32 rem=S; while(rem){u32 seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
static bool bipf(u32 S){ u32 rem=S; while(rem){ u32 A=rem&-rem,Bq=0,fr=A; u32 seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; u32 nb=adj[v]&S; if(inA){ if(nb&A) return false; u32 nw=nb&~seen; Bq|=nw; seen|=nw; fr|=nw;} else { if(nb&Bq) return false; u32 nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
static bool readg6(const char*line){ n=line[0]-63; if(n<1||n>24) return false; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return true; }
static string g6str(){ string s; s+=(char)(n+63); int k=0,cur=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ cur=(cur<<1)|((adj[i]>>j)&1); if(++k%6==0){s+=(char)(cur+63);cur=0;} } if(k%6){cur<<=(6-k%6); s+=(char)(cur+63);} return s; }
static void alloc_(){ size_t N=(size_t)1<<n; if(acyc_.size()<N){acyc_.resize(N);bp_.resize(N);m_.resize(N);E_.resize(N);} }
static bool twoconn(){ u32 full=(n==32?~0u:(1u<<n)-1); if(n<3||comps(full)!=1) return false; for(int v=0;v<n;v++) if(comps(full^(1u<<v))!=1) return false; return true; }
// path cover DP only: fills m_, E_, P, ENDS (ENDS = vertices that are an end of some path in some minimum cover)
static void evalP(){ alloc_(); u32 full=(1u<<n)-1; m_[0]=0;E_[0]=0;
  for(u32 S=1;;S++){ int best=99; u32 e=0;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;}
    m_[S]=best;E_[S]=e; if(S==full)break; }
  P=m_[full]; ENDS=E_[full]; }
// forest / bipartite DP: fills acyc_, bp_ (bp_ only if needb), F, B, BIP
static void evalFB(bool needbAll){ alloc_(); u32 full=(1u<<n)-1; BIP=bipf(full); bool doB = needbAll || !BIP; int f=0,b=0; acyc_[0]=1; bp_[0]=1;
  for(u32 S=1;;S++){
    int leaf=-1; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    if(leaf>=0){ u32 U=S^(1u<<leaf); acyc_[S]=acyc_[U]; if(doB) bp_[S]=bp_[U]; } else { acyc_[S]=0; if(doB) bp_[S]=bipf(S); }
    int c=__builtin_popcount(S); if(acyc_[S]&&c>f)f=c; if(doB&&bp_[S]&&c>b)b=c;
    if(S==full)break; }
  F=f; B=doB?b:n; }
// scattering number; if stopAt>-99, returns early as soon as a value >= stopAt is found
static int evalScat(int stopAt=-100){ u32 full=(1u<<n)-1; int sc=-99; for(u32 S=0;S<full;S++){ int c=comps(full^S)-__builtin_popcount(S); if(c>sc){sc=c; if(stopAt>-99&&sc>=stopAt) break;} } SC=sc; return sc; }
// requires evalP and evalFB(true) (bp_ for all subsets) -- for bipartite G the answer is trivially "false" (B=V, p(G[B])=p)
static int evalH2(){ if(BIP){H2OK=0; return 0;} u32 full=(1u<<n)-1; H2OK=1; for(u32 S=1;S<=full;S++){ if(bp_[S]&&__builtin_popcount(S)==B&&m_[S]>=P){H2OK=0;break;} if(S==full)break; } return H2OK; }
