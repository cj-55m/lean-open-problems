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
struct G{u32 a[20];bool operator<(const G&o)const{return memcmp(a,o.a,sizeof(u32)*n)<0;}};
long long nodes,cap,dead,cands,r2members;set<G> seen;
void dfs(G g,int p,int f,const string&src){ if(nodes>=cap)return; if(!seen.insert(g).second)return; nodes++; u32 full=(1u<<n)-1;
  vector<pair<int,int>> noncrit; int m=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if((g.a[a]>>b)&1){m++;G h=g;h.a[a]&=~(1u<<b);h.a[b]&=~(1u<<a); if(!hasForest(h.a,full,(1u<<a)|(1u<<b),f+1))noncrit.push_back({a,b});}
  if(noncrit.empty()){cands++; bool A=true,B=true; for(int v=0;v<n;v++){u32 mk=full&~(1u<<v); if(fmax(g.a,mk)!=f)A=false; if(pcov(g.a,mk)>p)B=false;}
     if(A&&B)r2members++; printf("CAND src=%s m=%d p=%d f=%d A=%d B=%d adj=",src.c_str(),m,p,f,(int)A,(int)B);for(int i=0;i<n;i++)printf("%x%c",g.a[i],i+1<n?',':'\n');fflush(stdout);return;}
  bool any=false; for(auto [a,b]:noncrit){G h=g;h.a[a]&=~(1u<<b);h.a[b]&=~(1u<<a); if(!twoconn(h.a))continue; int sc=scat(h.a); int p2=p; if(sc>=p){p2=pcov(h.a,full); if(!(p2>sc))continue;} else p2=pcov(h.a,full);
     any=true; dfs(h,p2,f,src); if(nodes>=cap)return;}
  if(!any)dead++; }
int main(int argc,char**argv){cap=argc>1?atoll(argv[1]):100;string line;long long starts=0,tn=0,td=0,tc=0,tm=0,capped=0;
 while(getline(cin,line)){n=line[0]-63;G g;memset(&g,0,sizeof g);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=line[1+k/6]-63;if((byte>>(5-k%6))&1){g.a[i]|=1u<<j;g.a[j]|=1u<<i;}k++;}
  u32 full=(1u<<n)-1;int p=pcov(g.a,full),f=fmax(g.a,full);if(!twoconn(g.a)||!(p>scat(g.a))){printf("NOTINCLASS %s\n",line.c_str());continue;}
  nodes=dead=cands=r2members=0;seen.clear();dfs(g,p,f,line);starts++;tn+=nodes;td+=dead;tc+=cands;tm+=r2members;if(nodes>=cap)capped++;}
 printf("SUMMARY starts=%lld nodes=%lld deadends=%lld E_survivors=%lld R2H1_members=%lld capped_starts=%lld\n",starts,tn,td,tc,tm,capped);}
