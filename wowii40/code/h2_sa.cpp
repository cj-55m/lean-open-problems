// R1 nonbipartite-H2 agent: simulated annealing search for an H2-graph (2-connected, non-bipartite, scat<p, every max induced bipartite B has p(G[B])<p(G)).
// usage: h2_sa n seed iters [start.g6-string]
// score = min(p-scat,1) + min( min_B (p - p(G[B])), 1 ) - 3*[not 2-connected] - 3*[bipartite];  H2 iff score==2.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned char bp[1<<16], m_[1<<16], bS[1<<16]; static unsigned E_[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int P,SC,BB,MINB; 
double score(){ unsigned full=(1u<<n)-1;
  for(int v=0;v<n;v++) if(comps(full^(1u<<v))!=1) return -3;
  if(comps(full)!=1) return -6;
  bp[0]=1;bS[0]=0;m_[0]=0;E_[0]=0;
  for(unsigned S=1;S<=full;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    if(leaf>=0) bp[S]=bp[S^(1u<<leaf)]; else bp[S]=bipf(S);
    int c=__builtin_popcount(S); int bb=bp[S]?c:0; int best=99; unsigned e=0;
    for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); if(bS[U]>bb)bb=bS[U]; int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v;}
    m_[S]=best;E_[S]=e;bS[S]=bb; }
  if(bp[full]) return -3;
  int p=m_[full], b=bS[full]; P=p;BB=b;
  if(p<2) return -1.5;
  int minb=99; double avg=0; int cb=0; for(unsigned S=1;S<=full;S++) if(bp[S]&&__builtin_popcount(S)==b){ int d=p-m_[S]; if(d<minb)minb=d; avg+= (d>=1); cb++; }
  MINB=minb; avg/=cb;
  int scat=-99; for(unsigned S=0;S<full;S++){int c=comps(full^S)-__builtin_popcount(S); if(c>scat)scat=c;} SC=scat;
  return min(p-scat,1)+min(minb,1)+0.5*avg; }
int main(int argc,char**argv){ n=atoi(argv[1]); mt19937_64 rng(atoll(argv[2])); long iters=atol(argv[3]);
  for(int i=0;i<n;i++)adj[i]=0;
  if(argc>4){ const char*line=argv[4]; int h=line[0]-63; int k=0; const char*q=line+1; for(int j=1;j<h;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    for(int v=h;v<n;v++){ int d=2+rng()%2; while(__builtin_popcount(adj[v])<d){int u=rng()%v; adj[v]|=1u<<u; adj[u]|=1u<<v;} } }
  else { for(int i=0;i<n;i++){int j=(i+1)%n; adj[i]|=1u<<j; adj[j]|=1u<<i;} for(int t=0;t<n;t++){int i=rng()%n,j=rng()%n; if(i!=j){adj[i]|=1u<<j;adj[j]|=1u<<i;}} }
  double cur=score(), best=cur; double T=0.3;
  for(long it=0;it<iters;it++){ int i=rng()%n,j=rng()%n; if(i==j)continue; unsigned sv[20]; memcpy(sv,adj,sizeof sv);
    adj[i]^=1u<<j; adj[j]^=1u<<i; if(rng()%3==0){int a=rng()%n,c=rng()%n; if(a!=c){adj[a]^=1u<<c; adj[c]^=1u<<a;}}
    double s=score(); 
    if(s>=cur || exp((s-cur)/T) > (rng()%1000000)/1e6){ cur=s; if(s>best){best=s; fprintf(stderr,"it=%ld best=%.3f p=%d scat=%d b=%d minB(p-pB)=%d\n",it,best,P,SC,BB,MINB);} 
      if(s>=2){ printf("H2HIT n=%d p=%d scat=%d b=%d edges:",n,P,SC,BB); for(int a=0;a<n;a++)for(int c=a+1;c<n;c++) if(adj[a]>>c&1) printf(" %d-%d",a,c); printf("\n"); fflush(stdout); return 0; } }
    else memcpy(adj,sv,sizeof sv); }
  fprintf(stderr,"final best=%.3f\n",best); }
