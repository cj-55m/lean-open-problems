// R2 lean-R2: census of f-edge-critical graphs (f(G-e) = f(G)+1 for EVERY edge e) among graph6 input
// (intended input: geng -C [-b] n, i.e. 2-connected [bipartite] graphs). For each such graph prints
// n m p b f sc slack=2f-(p+b+1), inH (p > sc, i.e. R1 scattering hypothesis), A (f(G-v)=f all v), B (p(G-v)+b(G-v)<p+b all v), degree sequence.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
int n;
static int ncomp(const u32*adj,u32 mask){int c=0;u32 rem=mask;while(rem){c++;u32 fr=rem&-rem,vis=fr;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nw=adj[x]&mask&~vis;vis|=nw;fr|=nw;}rem&=~vis;}return c;}
static bool acyc(const u32*adj,u32 mask){int e=0;for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);e+=__builtin_popcount(adj[x]&mask);}e/=2;return e==__builtin_popcount(mask)-ncomp(adj,mask);}
static bool bip(const u32*adj,u32 mask){u32 col0=0,col1=0,rem=mask;while(rem){u32 s=rem&-rem;col0|=s;u32 fr=s;rem&=~s;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;bool c0=(col0>>x)&1;u32 nb=adj[x]&mask;if(c0){if(nb&col0)return false;u32 nw=nb&~col1;col1|=nw;fr|=nw;rem&=~nw;}else{if(nb&col1)return false;u32 nw=nb&~col0;col0|=nw;fr|=nw;rem&=~nw;}}}return true;}
static int pcov(const u32*adj,u32 mask){ if(!mask) return 0; static vector<unsigned char> dp; dp.assign((size_t)(1u<<n)*n,255); int best=255;
  for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);dp[((size_t)(1u<<x))*n+x]=1;}
  for(u32 s=1;s<=mask;s++){ if(s&~mask)continue; for(u32 r=s;r;r&=r-1){int x=__builtin_ctz(r);int d=dp[(size_t)s*n+x]; if(d==255)continue; if(s==mask){best=min(best,d);continue;}
      u32 rest=mask&~s; for(u32 q=rest;q;q&=q-1){int y=__builtin_ctz(q); int nd=d+(((adj[x]>>y)&1)?0:1); unsigned char&t=dp[(size_t)(s|(1u<<y))*n+y]; if(nd<t)t=nd;}
  }}
  return best;}
// max acyclic: try sizes downward using Gosper enumeration from n-1 (min FVS usually small)
static bool hasForest(const u32*adj,u32 mask,u32 must,int k){u32 freev=mask&~must;int need=k-__builtin_popcount(must);if(need<0)return false;int m=__builtin_popcount(freev);if(need>m)return false;
  int idx[32],c=0;for(u32 r=freev;r;r&=r-1)idx[c++]=__builtin_ctz(r);
  if(need==0)return acyc(adj,must);
  unsigned long long comb=(1ull<<need)-1,lim=1ull<<m;while(comb<lim){u32 s=must;for(unsigned long long r=comb;r;r&=r-1)s|=1u<<idx[__builtin_ctzll(r)];if(acyc(adj,s))return true;unsigned long long cc=comb&-comb,r2=comb+cc;comb=(((r2^comb)>>2)/cc)|r2;}
  return false;}
static int fmax(const u32*adj,u32 mask){for(int k=__builtin_popcount(mask);k>0;k--)if(hasForest(adj,mask,0,k))return k;return 0;}
static int bmax(const u32*adj,u32 mask){if(bip(adj,mask))return __builtin_popcount(mask);int best=0;for(u32 s=mask;;s=(s-1)&mask){int c=__builtin_popcount(s);if(c>best&&bip(adj,s))best=c;if(!s)break;}return best;}
int main(){string line;long long tot=0,crit=0;int minslack=1000;long long inH=0,r2=0;
 while(getline(cin,line)){n=line[0]-63;u32 adj[32]={0};int k=0,m=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=line[1+k/6]-63;if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;m++;}k++;}
  u32 full=(1u<<n)-1;tot++;int f=fmax(adj,full);bool E=true;
  for(int a=0;a<n&&E;a++)for(int b=a+1;b<n&&E;b++)if((adj[a]>>b)&1){u32 ad2[32];memcpy(ad2,adj,sizeof adj);ad2[a]&=~(1u<<b);ad2[b]&=~(1u<<a);if(!hasForest(ad2,full,(1u<<a)|(1u<<b),f+1))E=false;}
  if(!E)continue;crit++;int p=pcov(adj,full),b=bmax(adj,full);int sc=-100;for(u32 S=0;S<full;S++){int v=ncomp(adj,full&~S)-__builtin_popcount(S);if(v>sc)sc=v;}
  bool A=true,B=true;for(int v=0;v<n;v++){u32 mk=full&~(1u<<v);if(fmax(adj,mk)!=f)A=false;if(!(pcov(adj,mk)+bmax(adj,mk)<p+b))B=false;}
  int slack=2*f-(p+b+1);minslack=min(minslack,slack);bool h=p>sc;if(h)inH++;if(h&&A&&B)r2++;
  printf("ECRIT %s n=%d m=%d p=%d b=%d f=%d sc=%d slack=%d inH=%d A=%d B=%d deg=",line.c_str(),n,m,p,b,f,sc,slack,(int)h,(int)A,(int)B);
  int dg[32];for(int i=0;i<n;i++)dg[i]=__builtin_popcount(adj[i]);sort(dg,dg+n);for(int i=0;i<n;i++)printf("%d",dg[i]);printf("\n");}
 printf("SUMMARY graphs=%lld Ecritical=%lld minslack=%d p_gt_sc=%lld p_gt_sc_and_A_and_B=%lld\n",tot,crit,minslack,inH,r2);}
