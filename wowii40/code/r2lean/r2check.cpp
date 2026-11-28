// R2 lean-R2: checks the ingredients of the R2 Lean reduction on graph6 input (stdin).
// For each connected graph G (n>=3): monotonicity facts under vertex/edge deletion, soundness of the
// vertex reduction and edge reduction, bridgelessness of 2-connected graphs, and counts of graphs in the
// R1 residual classes (H1/H2) that survive the extra R2 hypotheses (A),(B),(C),(E).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
struct Inv{int p,b,f;};
static int ncomp(const u32*adj,u32 mask){int c=0;u32 rem=mask;while(rem){c++;u32 fr=rem&-rem,vis=fr;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nw=adj[x]&mask&~vis;vis|=nw;fr|=nw;}rem&=~vis;}return c;}
static bool acyc(const u32*adj,u32 mask){int e=0;for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);e+=__builtin_popcount(adj[x]&mask);}e/=2;return e==__builtin_popcount(mask)-ncomp(adj,mask);}
static bool bip(const u32*adj,u32 mask){u32 col0=0,col1=0,rem=mask;while(rem){u32 s=rem&-rem;col0|=s;u32 fr=s;rem&=~s;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;bool c0=(col0>>x)&1;u32 nb=adj[x]&mask;if(c0){if(nb&col0)return false;u32 nw=nb&~col1;col1|=nw;fr|=nw;rem&=~nw;}else{if(nb&col1)return false;u32 nw=nb&~col0;col0|=nw;fr|=nw;rem&=~nw;}}}return true;}
// path cover number of induced subgraph on mask
static int pcov(const u32*adj,int n,u32 mask){ if(!mask) return 0; static vector<unsigned char> dp; dp.assign((size_t)(1u<<n)*n,255); int best=255;
  // iterate submasks of mask in increasing order
  vector<u32> subs; for(u32 s=mask;;s=(s-1)&mask){subs.push_back(s); if(!s)break;} reverse(subs.begin(),subs.end());
  for(u32 r=mask;r;r&=r-1){int x=__builtin_ctz(r);dp[((size_t)(1u<<x))*n+x]=1;}
  for(u32 s:subs){ if(!s)continue; for(u32 r=s;r;r&=r-1){int x=__builtin_ctz(r);int d=dp[(size_t)s*n+x]; if(d==255)continue; if(s==mask){best=min(best,d);continue;}
      u32 rest=mask&~s; for(u32 q=rest;q;q&=q-1){int y=__builtin_ctz(q); int nd=d+(((adj[x]>>y)&1)?0:1); unsigned char&t=dp[(size_t)(s|(1u<<y))*n+y]; if(nd<t)t=nd;}
  }}
  return best;}
static Inv inv(const u32*adj,int n,u32 mask){Inv r;r.p=pcov(adj,n,mask);r.b=0;r.f=0;for(u32 s=mask;;s=(s-1)&mask){int c=__builtin_popcount(s);if(c>r.b&&bip(adj,s))r.b=c;if(c>r.f&&acyc(adj,s))r.f=c;if(!s)break;}return r;}
int main(){string line;long long tot=0,bad_mono=0,bad_vred=0,bad_ered=0,bad_bridge=0,vred_fire=0,ered_fire=0;
 long long h1=0,h2=0,h1s=0,h2s=0,h1A=0,h1B=0,h1C=0,h1E=0,h2A=0,h2B=0,h2C=0,h2E=0; long long twoc=0, conjfail=0;
 while(getline(cin,line)){int n=line[0]-63;u32 adj[32]={0};int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int byte=line[1+k/6]-63;if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}
  u32 full=(1u<<n)-1; if(n<3||ncomp(adj,full)!=1)continue; tot++;
  Inv g=inv(adj,n,full); bool conj=g.p+g.b+1<=2*g.f; if(!conj){conjfail++;cout<<"COUNTEREXAMPLE "<<line<<"\n";}
  bool two=true; bool A=true,B=true,C=true,E=true;
  for(int v=0;v<n;v++){u32 m=full&~(1u<<v);Inv h=inv(adj,n,m);bool kc=ncomp(adj,m)==1; if(!kc)two=false;
    if(!(h.f==g.f||h.f==g.f-1)||h.b<g.b-1||g.p>h.p+1){bad_mono++;cout<<"BADMONO-V "<<line<<"\n";}
    bool cK=h.p+h.b+1<=2*h.f; if(kc&&cK){ bool fire=(h.f<g.f)||(g.p+g.b<=h.p+h.b); if(fire){vred_fire++; if(!conj){bad_vred++;cout<<"BADVRED "<<line<<"\n";}}
       // derived inequality used in the Lean proof, independent of conj(G) being true:
       if(h.f<g.f && !(g.p+g.b+1<=h.p+h.b+3 && 2*h.f+2<=2*g.f)){bad_vred++;}
       if(g.p+g.b<=h.p+h.b && !(h.f<=g.f)){bad_vred++;} }
    if(h.f!=g.f)A=false; if(!(h.p+h.b<g.p+g.b))B=false; if(!(h.p+h.b+1<=2*g.f))C=false; }
  for(int a=0;a<n;a++)for(int b2=a+1;b2<n;b2++)if((adj[a]>>b2)&1){u32 ad2[32];memcpy(ad2,adj,sizeof(adj));ad2[a]&=~(1u<<b2);ad2[b2]&=~(1u<<a);Inv h=inv(ad2,n,full);bool kc=ncomp(ad2,full)==1;
    if(h.p<g.p||h.b<g.b||h.f<g.f||h.f>g.f+1){bad_mono++;cout<<"BADMONO-E "<<line<<"\n";}
    if(two&&!kc){/* two may still be updated? no: two is final after the vertex loop */ bad_bridge++;cout<<"BADBRIDGE "<<line<<"\n";}
    if(kc&&(h.p+h.b+1<=2*h.f)&&h.f<=g.f){ered_fire++; if(!conj){bad_ered++;cout<<"BADERED "<<line<<"\n";}}
    if(!(g.f<h.f))E=false; }
  if(!two)continue; twoc++;
  bool scat=true; for(u32 S=0;S<=full&&scat;S++){ if(S==full){ if(!(0<g.p+n))scat=false; break;} if(!(ncomp(adj,full&~S)<g.p+__builtin_popcount(S)))scat=false; }
  if(!scat)continue; bool isb=bip(adj,full);
  if(isb){ if(n<4)continue; h1++; if(A)h1A++; if(B)h1B++; if(C)h1C++; if(E)h1E++; if(A&&B&&C&&E){h1s++; cout<<"H1SURV "<<line<<" p="<<g.p<<" b="<<g.b<<" f="<<g.f<<"\n";} }
  else { bool ok=true; for(u32 s=full;ok;s=(s-1)&full){ if(__builtin_popcount(s)==g.b&&bip(adj,s)){ if(!(pcov(adj,n,s)<g.p))ok=false;} if(!s)break;}
    if(!ok)continue; h2++; if(A)h2A++; if(B)h2B++; if(C)h2C++; if(E)h2E++; if(A&&B&&C&&E){h2s++; cout<<"H2SURV "<<line<<" p="<<g.p<<" b="<<g.b<<" f="<<g.f<<"\n";} }
 }
 cout<<"SUMMARY connected="<<tot<<" conjfail="<<conjfail<<" bad_mono="<<bad_mono<<" bad_vred="<<bad_vred<<" bad_ered="<<bad_ered<<" bad_bridge="<<bad_bridge<<" vred_fire="<<vred_fire<<" ered_fire="<<ered_fire<<" twoconn="<<twoc
     <<" | R1.H1="<<h1<<" (A="<<h1A<<" B="<<h1B<<" C="<<h1C<<" E="<<h1E<<" all="<<h1s<<") R1.H2="<<h2<<" (A="<<h2A<<" B="<<h2B<<" C="<<h2C<<" E="<<h2E<<" all="<<h2s<<")\n";}
