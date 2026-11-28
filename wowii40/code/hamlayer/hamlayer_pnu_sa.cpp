// hamlayer_pnu_sa a b steps seed [pmin]: local search (annealing) for a bipartite graph (parts a,b; connected) minimising slack = f - p - nu
// (conjecture (**): slack >= 0).  With pmin>0, penalise p < pmin (search among non-traceable graphs).  Prints best found; "VIOLATION" if slack<0.
#include <bits/stdc++.h>
using namespace std;
int n,a,b; unsigned adj[18]; static unsigned char acyc[1<<18],mm[1<<18],nuS[1<<18]; static unsigned EE[1<<18];
bool eval(int&f,int&pc,int&nu){ unsigned N=1u<<n; unsigned seen=1,fr=1; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; unsigned nw=adj[v]&~seen; seen|=nw;fr|=nw;} if(seen!=N-1)return false;
  acyc[0]=1; mm[0]=0; EE[0]=0; nuS[0]=0; f=0;
  for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0; if(acyc[S]){int c=__builtin_popcount(S); if(c>f)f=c;}
    int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&EE[U])? mm[U]:mm[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;} mm[S]=best;EE[S]=e;
    int v=__builtin_ctz(S); unsigned U=S^(1u<<v); int b2=nuS[U]; for(unsigned t=adj[v]&U;t;t&=t-1){int w=__builtin_ctz(t); int c=1+nuS[U^(1u<<w)]; if(c>b2)b2=c;} nuS[S]=b2; }
  pc=mm[N-1]; nu=nuS[N-1]; return true; }
string g6(){ string s; s+=(char)(n+63); int k=0,v=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ v=v*2+((adj[i]>>j)&1); if(++k%6==0){s+=(char)(v+63);v=0;} } if(k%6){ v<<=(6-k%6); s+=(char)(v+63);} return s; }
int main(int argc,char**argv){ a=atoi(argv[1]); b=atoi(argv[2]); n=a+b; long steps=atol(argv[3]); mt19937_64 rng(atoll(argv[4])); int pmin=argc>5?atoi(argv[5]):0;
  int f,pc,nu; do{ for(int i=0;i<n;i++)adj[i]=0; int d=20+rng()%50; for(int i=0;i<a;i++)for(int j=a;j<n;j++) if((int)(rng()%100)<d){adj[i]|=1u<<j;adj[j]|=1u<<i;} } while(!eval(f,pc,nu));
  auto cost=[&](int f,int pc,int nu){ return 10.0*(f-pc-nu) + (pc<pmin? 25.0*(pmin-pc):0.0); };
  double cur=cost(f,pc,nu), bestc=1e9; int bs=99; string bg; double Tm=6.0;
  for(long s=0;s<steps;s++){ Tm=6.0*(1.0-(double)s/steps)+0.3; int i=rng()%a, j=a+rng()%b; adj[i]^=1u<<j; adj[j]^=1u<<i; int f2,p2,n2; bool ok=eval(f2,p2,n2);
    if(ok){ double c=cost(f2,p2,n2); if(c<=cur || exp((cur-c)/Tm) > (rng()%1000000)/1e6){ cur=c; f=f2;pc=p2;nu=n2; if(pc>=pmin && f-pc-nu<bs){bs=f-pc-nu;bg=g6(); if(bs<0){printf("VIOLATION %s f=%d p=%d nu=%d\n",bg.c_str(),f,pc,nu); fflush(stdout);} } continue; } }
    adj[i]^=1u<<j; adj[j]^=1u<<i; }
  printf("a=%d b=%d pmin=%d best slack=%d graph=%s\n",a,b,pmin,bs,bg.c_str()); }
