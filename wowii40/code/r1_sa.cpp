// R1 nonbipartite-H2 agent: annealing search for a counterexample to Conjecture R' :
//   "every connected non-bipartite graph G has a vertex v with p(G-v)+b(G-v)+nt(G-v)+2(f(G)-f(G-v)) >= p(G)+b(G)+1".
// usage: r1_sa n seed iters [g6]   ; cost = 100*max_v val(v) + #{v: val(v)>=0}, val(v) = LHS - RHS ; counterexample iff max_v val(v) < 0.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned char acyc[1<<16], bp[1<<16], m_[1<<16], fS[1<<16], bS[1<<16]; static unsigned E_[1<<16];
int comps(unsigned S,int&nt){int c=0; nt=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++; if(seen&(seen-1))nt++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int MX,CNT,P,B,F;
double cost(){ unsigned full=(1u<<n)-1; int nt; if(comps(full,nt)!=1) return 1e6;
  acyc[0]=1;bp[0]=1; fS[0]=0;bS[0]=0; m_[0]=0;E_[0]=0;
  for(unsigned S=1;S<=full;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; } else { acyc[S]=0; bp[S]=bipf(S); }
    int c=__builtin_popcount(S); int ff=acyc[S]?c:0, bb=bp[S]?c:0; int best=99; unsigned e=0;
    for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); if(fS[U]>ff)ff=fS[U]; if(bS[U]>bb)bb=bS[U]; int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v;}
    m_[S]=best;E_[S]=e;fS[S]=ff;bS[S]=bb; }
  if(bp[full]) return 1e6; int f=fS[full],b=bS[full],p=m_[full]; P=p;B=b;F=f;
  int mx=-99,cnt=0; for(int v=0;v<n;v++){ unsigned R=full^(1u<<v); int nt2; comps(R,nt2); int val=m_[R]+bS[R]+nt2+2*(f-fS[R])-(p+b+1); if(val>mx)mx=val; if(val>=0)cnt++; }
  MX=mx;CNT=cnt; if(p<2) return 5000.0+100.0*mx+cnt; /* traceable graphs always reducible: steer to p>=2 */ return 100.0*mx+cnt; }
int main(int argc,char**argv){ n=atoi(argv[1]); mt19937_64 rng(atoll(argv[2])); long iters=atol(argv[3]);
  for(int i=0;i<n;i++)adj[i]=0;
  if(argc>4){ const char*line=argv[4]; int h=line[0]-63; int k=0; const char*q=line+1; for(int j=1;j<h;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    for(int v=h;v<n;v++){ int d=2+rng()%2; while(__builtin_popcount(adj[v])<d){int u=rng()%v; adj[v]|=1u<<u; adj[u]|=1u<<v;} } }
  else { for(int i=0;i<n;i++){int j=(i+1)%n; adj[i]|=1u<<j; adj[j]|=1u<<i;} for(int t=0;t<n;t++){int i=rng()%n,j=rng()%n; if(i!=j){adj[i]|=1u<<j;adj[j]|=1u<<i;}} }
  double cur=cost(), best=cur; double T=1.5;
  for(long it=0;it<iters;it++){ int i=rng()%n,j=rng()%n; if(i==j)continue; unsigned sv[20]; memcpy(sv,adj,sizeof sv);
    adj[i]^=1u<<j; adj[j]^=1u<<i; if(rng()%3==0){int a=rng()%n,c=rng()%n; if(a!=c){adj[a]^=1u<<c; adj[c]^=1u<<a;}}
    double s=cost();
    if(s<=cur || exp((cur-s)/T) > (rng()%1000000)/1e6){ cur=s; if(s<best){best=s; fprintf(stderr,"it=%ld best=%.0f maxval=%d cnt=%d p=%d b=%d f=%d edges:",it,best,MX,CNT,P,B,F); for(int a=0;a<n;a++)for(int c=a+1;c<n;c++) if(adj[a]>>c&1) fprintf(stderr," %d-%d",a,c); fprintf(stderr,"\n");}
      if(MX<0 && s<4000){ printf("RPRIME-CX n=%d p=%d b=%d f=%d edges:",n,P,B,F); for(int a=0;a<n;a++)for(int c=a+1;c<n;c++) if(adj[a]>>c&1) printf(" %d-%d",a,c); printf("\n"); fflush(stdout); return 0; } }
    else memcpy(adj,sv,sizeof sv); }
  fprintf(stderr,"final best=%.0f\n",best); }
