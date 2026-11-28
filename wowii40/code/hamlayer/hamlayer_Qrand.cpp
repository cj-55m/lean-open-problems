// hamlayer_Qrand m trials seed dens% : random bipartite graphs containing the identity PM (x_i y_i) + random arcs with given density;
// tests Q*: pc(D_M) <= f(G) - m for M = identity and for up to 200 further PMs found by random permutation search. Also Q*-structured is not tested here.
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[20]; static unsigned char acyc[1<<18];
int fOf(){ unsigned N=1u<<n; acyc[0]=1; int best=0; for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0; if(acyc[S]){int c=__builtin_popcount(S); if(c>best)best=c;} } return best; }
int pcD(unsigned*out){ static int best[1<<9]; static unsigned ends[1<<9]; unsigned N=1u<<m; best[0]=0; ends[0]=0;
  for(unsigned S=1;S<N;S++){ int b=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); bool ext=false; for(unsigned q=ends[U];q;q&=q-1) if((out[__builtin_ctz(q)]>>v)&1){ext=true;break;} int d=best[U]+(ext?0:1); if(d<b){b=d;e=1u<<v;} else if(d==b)e|=1u<<v; } best[S]=b; ends[S]=e; } return best[N-1]; }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; long trials=atol(argv[2]); mt19937_64 rng(atoll(argv[3])); int dens=atoi(argv[4]); long tested=0,fail=0; map<int,long> hist;
  for(long t=0;t<trials;t++){ for(int i=0;i<n;i++)adj[i]=0; int d=dens>0?dens:(5+rng()%60);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++) if(i==j || (int)(rng()%100)<d){adj[i]|=1u<<(m+j);adj[m+j]|=1u<<i;}
    int f=fOf(); vector<int> perm(m); iota(perm.begin(),perm.end(),0);
    for(int r=0;r<60;r++){ if(r>0){ shuffle(perm.begin(),perm.end(),rng); bool ok=true; for(int i=0;i<m;i++) if(!((adj[i]>>(m+perm[i]))&1)){ok=false;break;} if(!ok){ // local repair attempts: skip
            continue;} }
      unsigned out[9]; for(int a=0;a<m;a++){out[a]=0; for(int b=0;b<m;b++) if(a!=b && ((adj[m+perm[a]]>>b)&1)) out[a]|=1u<<b;}
      int pc=pcD(out); tested++; hist[f-m-pc]++; if(pc>f-m){fail++; printf("FAIL m=%d f=%d pc=%d adjX:",m,f,pc); for(int i=0;i<m;i++)printf(" %x",adj[i]>>m); printf(" perm:"); for(int i=0;i<m;i++)printf(" %d",perm[i]); printf("\n");} } }
  printf("m=%d (G,M) tested=%ld fail=%ld | f-m-pc hist:",m,tested,fail); for(auto&h:hist)printf(" %d:%ld",h.first,h.second); printf("\n"); }
