// Referee 2 (R2) independent brute-force library. Graph on n<=16 vertices, adjacency bitmasks.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
struct G{ int n; u32 a[20]; };
static inline int pc(u32 x){return __builtin_popcount(x);}
static bool readg6(const string&s,G&g){ if(s.empty())return false; int n=s[0]-63; g.n=n; for(int i=0;i<n;i++)g.a[i]=0; int k=1,bit=0,cur=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){cur=s[k++]-63;bit=6;} bit--; if(cur>>bit&1){g.a[i]|=1u<<j;g.a[j]|=1u<<i;} } return true; }
static string tog6(const G&g){ string s; s+=(char)(g.n+63); int bit=0,cur=0; for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){ cur=cur<<1|((g.a[i]>>j)&1); if(++bit==6){s+=(char)(cur+63);bit=0;cur=0;} } if(bit){cur<<=(6-bit);s+=(char)(cur+63);} return s; }
static int ncomp(const G&g,u32 mask){ int c=0; u32 rem=mask; while(rem){ c++; u32 fr=rem&-rem, comp=0; while(fr){ comp|=fr; u32 nf=0; u32 x=fr; while(x){int v=__builtin_ctz(x);x&=x-1; nf|=g.a[v];} fr=nf&mask&~comp; } rem&=~comp; } return c; }
static int nedges(const G&g,u32 mask){ int e=0; u32 x=mask; while(x){int v=__builtin_ctz(x);x&=x-1; e+=pc(g.a[v]&mask);} return e/2; }
static bool acyclic(const G&g,u32 mask){ return nedges(g,mask)==pc(mask)-ncomp(g,mask); }
static bool bipartite(const G&g,u32 mask){ int col[20]; u32 seen=0; u32 rem=mask; while(rem){ int s=__builtin_ctz(rem); col[s]=0; seen|=1u<<s; vector<int> st{s}; while(!st.empty()){int v=st.back();st.pop_back(); u32 x=g.a[v]&mask; while(x){int w=__builtin_ctz(x);x&=x-1; if(seen>>w&1){ if(col[w]==col[v])return false;} else {seen|=1u<<w; col[w]=1-col[v]; st.push_back(w);} } } rem&=~seen; } return true; }
static int fnum(const G&g,u32 within){ int best=0; for(u32 m=within;;m=(m-1)&within){ if(pc(m)>best && acyclic(g,m)) best=pc(m); if(!m)break; } return best; }
static int fnum(const G&g){ return fnum(g,(1u<<g.n)-1); }
static int bnum(const G&g,u32 within){ int best=0; for(u32 m=within;;m=(m-1)&within){ if(pc(m)>best && bipartite(g,m)) best=pc(m); if(!m)break; } return best; }
static int bnum(const G&g){ return bnum(g,(1u<<g.n)-1); }
// path cover number of g[within]; hp[mask] = set of ends e s.t. a Hamiltonian path of mask ends at e
static int pnum(const G&g,u32 within,int vend=-1){ // vend>=0: vend must be an end of its path (p_v)
  int n=g.n; u32 N=1u<<n; static vector<u32> hp; static vector<unsigned char> cov, good; hp.assign(N,0); cov.assign(N,255); good.assign(N,0);
  // hp2[mask][start] too big; do per-start DP: reach[mask] = ends, for paths starting at lowest... need (start,end) info for vend. Use full pairs via per-start DP.
  for(u32 m=1;m<N;m++){ if(m&~within) continue; }
  vector<int> vs; for(int v=0;v<n;v++) if(within>>v&1) vs.push_back(v);
  for(int s: vs){ // paths starting at s
    static vector<u32> r; r.assign(N,0); r[1u<<s]=1u<<s;
    for(u32 m=1;m<N;m++){ if((m&~within)||!(m>>s&1)||!r[m]) continue; u32 e=r[m]; 
      if(vend<0 || !(m>>vend&1) || s==vend || (e>>vend&1)) good[m]=1;
      while(e){int v=__builtin_ctz(e);e&=e-1; u32 x=g.a[v]&within&~m; while(x){int w=__builtin_ctz(x);x&=x-1; r[m|1u<<w]|=1u<<w;} } }
  }
  cov[0]=0; for(u32 m=1;m<N;m++){ if(m&~within) continue; u32 low=m&-m, rest=m^low; int b=255; for(u32 s=rest;;s=(s-1)&rest){ if(good[s|low] && cov[rest^s]+1<b) b=cov[rest^s]+1; if(!s)break; } cov[m]=b; }
  return cov[within]; }
static int pnum(const G&g){ return pnum(g,(1u<<g.n)-1); }
static bool connected(const G&g,u32 mask){ return mask==0 || ncomp(g,mask)==1; }
static G delv(const G&g,u32 del){ // induced subgraph on complement, relabelled
  G h; int id[20],k=0; for(int v=0;v<g.n;v++) if(!(del>>v&1)) id[v]=k++; h.n=k; for(int i=0;i<k;i++)h.a[i]=0; for(int v=0;v<g.n;v++) if(!(del>>v&1)) for(int w=0;w<g.n;w++) if(!(del>>w&1)&&(g.a[v]>>w&1)) h.a[id[v]]|=1u<<id[w]; return h; }
static G dele(const G&g,int x,int y){ G h=g; h.a[x]&=~(1u<<y); h.a[y]&=~(1u<<x); return h; }
static int scat(const G&g){ int n=g.n; u32 all=(1u<<n)-1; int best=-100; for(u32 S=0;S<all;S++){ int v=ncomp(g,all&~S)-pc(S); if(v>best)best=v; } return best; }
