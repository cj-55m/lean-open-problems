// R2 lean-R2: edge-descent inside the R1.H1 class (2-connected bipartite, p > scattering number).
// From each input graph (assumed in the class), DFS over deletions of NON-f-critical edges e (f(G-e)=f(G))
// that keep the graph in the class. A node all of whose edges are f-critical is an (E)-survivor: print CAND
// together with whether (A) f(G-v)=f(G) for all v and (B) p(G-v)<=p(G) for all v hold (=> member of R2.H1).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
int n;
static int ncomp(const u32*adj,u32 mask){int c=0;u32 rem=mask;while(rem){c++;u32 fr=rem&-rem,vis=fr;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nw=adj[x]&mask&~vis;vis|=nw;fr|=nw;}rem&=~vis;}return c;}
static bool acyc(const u32*adj,u32 mask){int e=0;for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);e+=__builtin_popcount(adj[x]&mask);}e/=2;return e==__builtin_popcount(mask)-ncomp(adj,mask);}
static int pcov(const u32*adj,u32 mask){ if(!mask) return 0; static vector<unsigned char> dp; dp.assign((size_t)(1u<<n)*n,255); int best=255;
  for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);dp[((size_t)(1u<<x))*n+x]=1;}
  for(u32 s=1;s<=mask;s++){ if(s&~mask)continue; for(u32 r=s;r;r&=r-1){int x=__builtin_ctz(r);int d=dp[(size_t)s*n+x]; if(d==255)continue; if(s==mask){best=min(best,d);continue;}
      u32 rest=mask&~s; for(u32 q=rest;q;q&=q-1){int y=__builtin_ctz(q); int nd=d+(((adj[x]>>y)&1)?0:1); unsigned char&t=dp[(size_t)(s|(1u<<y))*n+y]; if(nd<t)t=nd;}
  }}
  return best;}
static int fmax(const u32*adj,u32 mask){int best=0;for(u32 s=mask;;s=(s-1)&mask){int c=__builtin_popcount(s);if(c>best&&acyc(adj,s))best=c;if(!s)break;}return best;}
// exists acyclic set of size k containing must, inside mask
static bool hasForest(const u32*adj,u32 mask,u32 must,int k){u32 freev=mask&~must;int need=k-__builtin_popcount(must);if(need<0)return false;int m=__builtin_popcount(freev);if(need>m)return false;
  vector<int> idx;for(u32 r=freev;r;r&=r-1)idx.push_back(__builtin_ctz(r));
  if(need==0)return acyc(adj,must);
  u32 comb=(1u<<need)-1;while(comb<(1u<<m)){u32 s=must;for(u32 r=comb;r;r&=r-1)s|=1u<<idx[__builtin_ctz(r)];if(acyc(adj,s))return true;u32 c=comb&-comb,r2=comb+c;comb=(((r2^comb)>>2)/c)|r2;}
  return false;}
static int scat(const u32*adj){u32 full=(1u<<n)-1;int best=-100;for(u32 S=0;S<full;S++){int v=ncomp(adj,full&~S)-__builtin_popcount(S);if(v>best)best=v;}return best;}
static bool twoconn(const u32*adj){u32 full=(1u<<n)-1;if(ncomp(adj,full)!=1)return false;for(int v=0;v<n;v++)if(ncomp(adj,full&~(1u<<v))!=1)return false;return true;}
struct G{u32 a[20];};
// R2 lean-R2 descent2: RANDOM descents that only preserve 2-connectivity (the class p > sc may be left and re-entered).
// From each input graph, repeat K times: delete uniformly random non-f-critical edges whose deletion keeps the graph
// 2-connected, until none is left. If the final graph is f-edge-critical (no non-critical edge at all), report p, sc.
int main(int argc,char**argv){int K=argc>1?atoi(argv[1]):5;unsigned seed=argc>2?atoi(argv[2]):1;mt19937 rng(seed);string line;
 long long starts=0,runs=0,ecrit=0,stuck=0,pgt=0,memb=0;
 while(getline(cin,line)){n=line[0]-63;G g0;memset(&g0,0,sizeof g0);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=line[1+k/6]-63;if((byte>>(5-k%6))&1){g0.a[i]|=1u<<j;g0.a[j]|=1u<<i;}k++;}
  u32 full=(1u<<n)-1;if(!twoconn(g0.a)){continue;}int f=fmax(g0.a,full);starts++;
  for(int it=0;it<K;it++){G g=g0;runs++;bool isE=false;
    while(true){vector<pair<int,int>> nc;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if((g.a[a]>>b)&1){G h=g;h.a[a]&=~(1u<<b);h.a[b]&=~(1u<<a);if(!hasForest(h.a,full,(1u<<a)|(1u<<b),f+1))nc.push_back({a,b});}
      if(nc.empty()){isE=true;break;}
      shuffle(nc.begin(),nc.end(),rng);bool moved=false;for(auto [a,b]:nc){G h=g;h.a[a]&=~(1u<<b);h.a[b]&=~(1u<<a);if(twoconn(h.a)){g=h;moved=true;break;}}
      if(!moved)break;}
    if(!isE){stuck++;continue;}
    ecrit++;int p=pcov(g.a,full),sc=scat(g.a);int m=0;for(int i=0;i<n;i++)m+=__builtin_popcount(g.a[i]);m/=2;
    if(p>sc){pgt++;bool B=true;for(int v=0;v<n&&B;v++)if(pcov(g.a,full&~(1u<<v))>p)B=false;if(B)memb++;
      printf("PGTSC src=%s m=%d p=%d sc=%d f=%d B1=%d adj=",line.c_str(),m,p,sc,f,(int)B);for(int i=0;i<n;i++)printf("%x%c",g.a[i],i+1<n?',':'\n');fflush(stdout);}
  }}
 printf("SUMMARY starts=%lld runs=%lld ended_Ecritical=%lld stuck_not_critical=%lld Ecritical_with_p_gt_sc=%lld R2H1_members=%lld\n",starts,runs,ecrit,stuck,pgt,memb);}
