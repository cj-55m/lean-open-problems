// R1 nonbipartite-H2 agent: annealing search for a 2-connected "p-stable non-traceable" graph:
//   p(G) >= 2 and p(G-v) <= p(G) for every v.   usage: pstable_sa n seed iters [bip=0/1]
// cost = #{v : p(G-v) > p(G)} + 50*[p<2] + 100*[not 2-connected];  success iff cost==0 (graph printed as edge list + g6).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20]; int bipmode=0, A;
static unsigned char m_[1<<16]; static unsigned E_[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int P;
double cost(){ unsigned full=(1u<<n)-1; if(comps(full)!=1) return 200; for(int v=0;v<n;v++) if(comps(full^(1u<<v))!=1) return 100;
  m_[0]=0;E_[0]=0; for(unsigned S=1;S<=full;S++){ int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v;} m_[S]=best;E_[S]=e; }
  int p=m_[full]; P=p; if(p<2){ // steer: count of vertices that are NOT endpoints of a Hamiltonian path (more = closer to non-traceable)
    return 50 + n - __builtin_popcount(full&~E_[full])*0.5; }
  int c=0; for(int v=0;v<n;v++) if(m_[full^(1u<<v)]>p) c++; return c; }
void pr(){ printf("PSTABLE n=%d p=%d edges:",n,P); for(int a=0;a<n;a++)for(int c=a+1;c<n;c++) if(adj[a]>>c&1) printf(" %d-%d",a,c);
  printf("\n g6: %c",n+63); int k=0,v=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ v=v*2+((adj[i]>>j)&1); if(++k%6==0){putchar(v+63);v=0;} } if(k%6){ while(k%6){v*=2;k++;} putchar(v+63);} printf("\n"); fflush(stdout); }
int main(int argc,char**argv){ n=atoi(argv[1]); mt19937_64 rng(atoll(argv[2])); long iters=atol(argv[3]); bipmode=argc>4?atoi(argv[4]):0; A=n/2;
  auto okpair=[&](int i,int j){ return i!=j && (!bipmode || ((i<A)!=(j<A))); };
  for(int i=0;i<n;i++)adj[i]=0;
  for(int t=0;t<2*n;){int i=rng()%n,j=rng()%n; if(okpair(i,j)){adj[i]|=1u<<j;adj[j]|=1u<<i;t++;}}
  double cur=cost(), best=cur; double T=0.4; int found=0;
  for(long it=0;it<iters;it++){ int i=rng()%n,j=rng()%n; if(!okpair(i,j))continue; unsigned sv[20]; memcpy(sv,adj,sizeof sv);
    adj[i]^=1u<<j; adj[j]^=1u<<i; if(rng()%3==0){int a=rng()%n,c=rng()%n; if(okpair(a,c)){adj[a]^=1u<<c; adj[c]^=1u<<a;}}
    double s=cost();
    if(s<=cur || exp((cur-s)/T) > (rng()%1000000)/1e6){ cur=s; if(s<best){best=s; fprintf(stderr,"it=%ld best=%.1f p=%d\n",it,best,P);} if(s==0){ pr(); if(++found>=5) return 0; cur=1e3; /* restart-ish */ } }
    else memcpy(adj,sv,sizeof sv); }
  fprintf(stderr,"final best=%.1f\n",best); }
