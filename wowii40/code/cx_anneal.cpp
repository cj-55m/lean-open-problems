// Simulated annealing minimising slack = 2f-b-p-1 over connected graphs on n vertices (n<=18).
// mode 0: objective slack + 10*[p==1]        (hunt p>=2 graphs with slack<=0)
// mode 1: objective slack + 6*[not 2-connected] + 6*max(0, scat-p+1) + 10*[p==1]   (hunt inside residual domain p>scat)
// mode 2: like 1 but graph kept bipartite with fixed sides a | n-a   (H1 domain)
// usage: cx_anneal mode n iters seed [a]
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned char acyc[1<<18], bp[1<<18], m_[1<<18]; static unsigned E_[1<<18];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int F,B,P,SC,TC;
int eval(int mode){
  unsigned full=(1u<<n)-1; int f=0,b=0; acyc[0]=1;bp[0]=1;m_[0]=0;E_[0]=0;
  for(unsigned S=1;S<=full;S++){
    int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; } else { acyc[S]=0; bp[S]=bipf(S); }
    int c=__builtin_popcount(S); if(acyc[S]&&c>f)f=c; if(bp[S]&&c>b)b=c;
    int best=99; unsigned e=0;
    for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;}
    m_[S]=best;E_[S]=e;
  }
  F=f;B=b;P=m_[full]; int s=2*f-b-P-1; int obj=s+(P==1?10:0); SC=-1;TC=-1;
  if(mode>=1){ TC=1; for(int v=0;v<n;v++) if(comps(full^(1u<<v))!=1){TC=0;break;}
    SC=-99; for(unsigned S=0;S<full;S++){int c=comps(full^S)-__builtin_popcount(S); if(c>SC)SC=c;}
    obj += (TC?0:6) + 6*max(0,SC-P+1); }
  return obj;
}
void pr(const char*tag,int obj){ printf("%s n=%d obj=%d f=%d b=%d p=%d slack=%d scat=%d 2c=%d g6=",tag,n,obj,F,B,P,2*F-B-P-1,SC,TC);
  string s; s+=(char)(n+63); int k=0,v=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ v=v*2+((adj[i]>>j)&1); if(++k%6==0){s+=(char)(v+63);v=0;} } if(k%6){ v<<=(6-k%6); s+=(char)(v+63);} printf("%s\n",s.c_str()); fflush(stdout);}
int main(int argc,char**argv){
  int mode=atoi(argv[1]); n=atoi(argv[2]); long iters=atol(argv[3]); mt19937_64 rng(atoi(argv[4])); int a= argc>5? atoi(argv[5]):n/2;
  unsigned full=(1u<<n)-1; uniform_real_distribution<double> U(0,1);
  auto okpair=[&](int i,int j){ return mode!=2 || ((i<a)!=(j<a)); };
  int best=99;
  for(int restart=0;;restart++){
    double dens=0.2+0.5*U(rng);
    do{ for(int i=0;i<n;i++)adj[i]=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(okpair(i,j)&&U(rng)<dens){adj[i]|=1u<<j;adj[j]|=1u<<i;} }while(comps(full)!=1);
    int cur=eval(mode); double T=1.5;
    for(long it=0;it<iters;it++,T=max(0.15,T*0.9995)){
      int i=rng()%n,j=rng()%n; if(i==j||!okpair(i,j)) continue;
      adj[i]^=1u<<j;adj[j]^=1u<<i;
      if(comps(full)!=1){adj[i]^=1u<<j;adj[j]^=1u<<i;continue;}
      int nw=eval(mode);
      if(nw<=cur || U(rng)<exp((cur-nw)/T)){ cur=nw; if(cur<best){best=cur; pr("BEST",cur);} if(2*F-B-P-1<0){pr("COUNTEREXAMPLE",cur); return 0;} }
      else {adj[i]^=1u<<j;adj[j]^=1u<<i;}
    }
    if(restart>=3) break;
  }
  printf("END mode=%d n=%d best=%d\n",mode,n,best);
}
