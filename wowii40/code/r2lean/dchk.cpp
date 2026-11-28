// R2 lean-R2: hypothesis (D) test. For each graph look for S (|S| <= maxS, G-S connected, >= 2 vertices) with
// slack(G-S) <= slack(G), slack = 2f-p-b-1. Such S means (D) FAILS, i.e. G is not in the R2 residual class.
// R2 lean-R2: test of Lemma S (series reduction). Configuration: adjacent vertices x,y of degree 2, other neighbours
// a of x and b of y, a != b, a not adjacent to b. G' = G - {x,y} + ab. Claims: G' connected, p(G) <= p(G')+1,
// b(G) <= b(G')+2, f(G) >= f(G')+2  (hence Conj(G') => p+b+1 <= 2f-1 for G). Input graph6 (connected graphs).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
static int ncomp(const u32*adj,u32 mask){int c=0;u32 rem=mask;while(rem){c++;u32 fr=rem&-rem,vis=fr;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nw=adj[x]&mask&~vis;vis|=nw;fr|=nw;}rem&=~vis;}return c;}
static bool acyc(const u32*adj,u32 mask){int e=0;for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);e+=__builtin_popcount(adj[x]&mask);}e/=2;return e==__builtin_popcount(mask)-ncomp(adj,mask);}
static bool bip(const u32*adj,u32 mask){u32 col0=0,col1=0,rem=mask;while(rem){u32 s=rem&-rem;col0|=s;u32 fr=s;rem&=~s;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;bool c0=(col0>>x)&1;u32 nb=adj[x]&mask;if(c0){if(nb&col0)return false;u32 nw=nb&~col1;col1|=nw;fr|=nw;rem&=~nw;}else{if(nb&col1)return false;u32 nw=nb&~col0;col0|=nw;fr|=nw;rem&=~nw;}}}return true;}
static int pcov(const u32*adj,int n,u32 mask){ if(!mask) return 0; static vector<unsigned char> dp; dp.assign((size_t)(1u<<n)*n,255); int best=255;
  for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);dp[((size_t)(1u<<x))*n+x]=1;}
  for(u32 s=1;s<=mask;s++){ if(s&~mask)continue; for(u32 r=s;r;r&=r-1){int x=__builtin_ctz(r);int d=dp[(size_t)s*n+x]; if(d==255)continue; if(s==mask){best=min(best,d);continue;}
      u32 rest=mask&~s; for(u32 q=rest;q;q&=q-1){int y=__builtin_ctz(q); int nd=d+(((adj[x]>>y)&1)?0:1); unsigned char&t=dp[(size_t)(s|(1u<<y))*n+y]; if(nd<t)t=nd;}
  }}
  return best;}
struct Inv{int p,b,f;};
static Inv inv(const u32*adj,int n,u32 mask){Inv r;r.p=pcov(adj,n,mask);r.b=0;r.f=0;bool allb=bip(adj,mask);if(allb)r.b=__builtin_popcount(mask);for(u32 s=mask;;s=(s-1)&mask){int c=__builtin_popcount(s);if(!allb&&c>r.b&&bip(adj,s))r.b=c;if(c>r.f&&acyc(adj,s))r.f=c;if(!s)break;}return r;}
int main(int argc,char**argv){int maxS=argc>1?atoi(argv[1]):2;string line;long long graphs=0,Dfails=0,Dholds=0;
 while(getline(cin,line)){int n=line[0]-63;u32 adj[32]={0};int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=line[1+k/6]-63;if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}
  u32 full=(1u<<n)-1;graphs++;Inv g=inv(adj,n,full);int sl=2*g.f-g.p-g.b-1;int best=1000;u32 bestS=0;
  for(u32 S=1;S<=full&&best>sl;S++){int c=__builtin_popcount(S);if(c>maxS||c>n-2)continue;u32 R=full&~S;if(ncomp(adj,R)!=1)continue;
    u32 ad2[32];for(int i=0;i<n;i++)ad2[i]=((R>>i)&1)?(adj[i]&R):0;Inv h=inv(ad2,n,R);int s2=2*h.f-h.p-h.b-1;if(s2<best){best=s2;bestS=S;}}
  bool viol=best<=sl; if(viol)Dfails++;else Dholds++;
  printf("%s n=%d slack=%d min_slack_of_G-S(|S|<=%d)=%d S=%x  D_%s\n",line.c_str(),n,sl,maxS,best,bestS,viol?"FAILS(reducible)":"HOLDS_for_these_S");fflush(stdout);}
 printf("SUMMARY graphs=%lld D_fails(reducible)=%lld D_holds_for_small_S=%lld\n",graphs,Dfails,Dholds);}
