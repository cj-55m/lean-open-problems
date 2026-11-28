// Referee 2: independent exact values for single graphs up to n=20.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef unsigned long long u64;
#define PC __builtin_popcount
int n; u32 adj[24]; u32 FULL;
vector<unsigned char> isF,isB,P; vector<u32> ham;
u32 compOf(u32 mask,int v){ u32 c=1u<<v,fr=c; while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nb=adj[x]&mask&~c;c|=nb;fr|=nb;} return c;}
int ncomp(u32 m){int c=0; while(m){u32 cm=compOf(m,__builtin_ctz(m)); m&=~cm;c++;} return c;}
bool bipm(u32 m){ u32 rem=m; while(rem){int v=__builtin_ctz(rem); u32 A=1u<<v,B=0,fr=A,seen=A; bool side=0; while(fr){u32 nx=0; for(u32 t=fr;t;t&=t-1) nx|=adj[__builtin_ctz(t)]&m; if(nx&fr) return false; if(side==0){ if(nx&A)return false; B|=nx;} else { if(nx&B) return false; A|=nx;} nx&=~seen; seen|=nx; fr=nx; side=!side;} rem&=~seen;} return true; }
int maxover(vector<unsigned char>&is,u32 within){int best=0; for(u32 s=within;;s=(s-1)&within){ if(is[s]&&PC(s)>best)best=PC(s); if(!s)break;} return best;}
int main(int argc,char**argv){ string s; while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0,m=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=s[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;m++;} k++; }
  FULL=(1u<<n)-1; u32 N=1u<<n; isF.assign(N,0);isB.assign(N,0);P.assign(N,0);ham.assign(N,0);
  isF[0]=1; for(u32 x=1;x<N;x++){ // forest iff has vertex deg<=1 and removing it leaves forest
    bool ok=false; for(u32 t=x;t;t&=t-1){int v=__builtin_ctz(t); if(PC(adj[v]&x)<=1){ ok=isF[x^(1u<<v)]; break; } } isF[x]=ok; isB[x]=bipm(x);
    u32 h=0; if(PC(x)==1) h=x; else for(u32 t=x;t;t&=t-1){int v=__builtin_ctz(t); if(adj[v]&ham[x^(1u<<v)]) h|=1u<<v;} ham[x]=h; }
  isB[0]=1;
  for(u32 x=1;x<N;x++){ u32 lo=x&-x,rest=x^lo; int best=100; if(ham[x])best=1; else for(u32 sub=rest;;sub=(sub-1)&rest){ if(ham[sub|lo]){int c=1+P[rest^sub]; if(c<best)best=c; if(best==2)break;} if(!sub)break;} P[x]=best; }
  int f=maxover(isF,FULL),b=maxover(isB,FULL),p=P[FULL]; int sc=-100; u32 scS=0; for(u32 S=0;S<FULL;S++){int c=ncomp(FULL^S)-PC(S); if(c>sc){sc=c;scS=S;}}
  bool tc=true; for(int v=0;v<n;v++) if(ncomp(FULL^(1u<<v))!=1) tc=false;
  printf("%s n=%d m=%d bip=%d conn=%d 2conn=%d f=%d b=%d p=%d scat=%d slack=%d\n",s.c_str(),n,m,(int)isB[FULL],ncomp(FULL)==1,tc,f,b,p,sc,2*f-b-p-1);
  int nfess=0,npup=0,nB1=0; printf("  per v (f,b,p of G-v):"); for(int v=0;v<n;v++){u32 R=FULL^(1u<<v); int fv=maxover(isF,R),bv=maxover(isB,R),pv=P[R]; printf(" %d:(%d,%d,%d)",v,fv,bv,pv); if(fv==f-1)nfess++; if(pv==p+1)npup++; if(bv==b&&pv>=p)nB1++;} printf("\n  #forest-essential=%d #p-increasing=%d #B1=%d  => single-vertex reduction %s\n",nfess,npup,nB1,(nfess+npup+nB1)?"EXISTS":"NONE");
  // H1 / H2 hypotheses
  bool scatHyp=true; for(u32 S=0;S<=FULL&&scatHyp;S++){ int c=(S==FULL)?0:ncomp(FULL^S); if(!(c<p+PC(S))) scatHyp=false; }
  int nmaxB=0,badB=0; for(u32 x=1;x<N;x++) if(isB[x]&&PC(x)==b){nmaxB++; if(!(P[x]<p))badB++;}
  printf("  scatterHyp(all S: c(G-S)<p+|S|)=%d  #maxB=%d  #maxB with p(G[B])>=p: %d\n",scatHyp,nmaxB,badB);
  printf("  H1-hyp=%d  H2-hyp=%d\n",(int)(n>=4&&ncomp(FULL)==1&&tc&&isB[FULL]&&scatHyp),(int)(n>=3&&ncomp(FULL)==1&&tc&&!isB[FULL]&&scatHyp&&badB==0));
  // two-vertex valid reduction (Lemma D with R=V-S, |S|=2): p(R)+b(R)+nt(R)+2(f-f(R)) >= p+b+1
  if(argc>1){ int cnt2=0; for(int u=0;u<n;u++)for(int w=u+1;w<n;w++){u32 R=FULL^(1u<<u)^(1u<<w); int nt=0; for(u32 r=R;r;){u32 c=compOf(R,__builtin_ctz(r)); r&=~c; if(PC(c)>=2)nt++;} if(P[R]+maxover(isB,R)+nt+2*(f-maxover(isF,R))>=p+b+1)cnt2++;} printf("  #valid 2-vertex reductions: %d\n",cnt2);
    // P4 + one-sided for bipartite
  }
 } }
