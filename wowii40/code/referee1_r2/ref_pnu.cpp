// Referee 1: independent check of (**) p + nu <= f and of L32 (n-p >= ceil(3 tau/2)) and bipartite Conj 40, on graph6 input.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
int main(){ string s; long cnt=0,fail=0,eq=0,fl32=0,fc40=0;
  while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int c=s[k]-63; if((c>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;k++;} }
    unsigned N=1u<<n, full=N-1;
    // f: brute force, acyclic test by counting edges vs components (union-find)
    int f=0; for(unsigned S=1;S<N;S++){ int pc=__builtin_popcount(S); if(pc<=f)continue; int par[20]; for(int i=0;i<n;i++)par[i]=i; bool ok=true;
      function<int(int)> fd=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
      for(int a=0;a<n&&ok;a++) if((S>>a)&1) for(int b=a+1;b<n;b++) if(((S>>b)&1)&&((adj[a]>>b)&1)){ int ra=fd(a),rb=fd(b); if(ra==rb){ok=false;break;} par[ra]=rb; }
      if(ok) f=pc; }
    // nu: DP over subsets
    vector<signed char> mt(N,0); for(unsigned S=1;S<N;S++){ int x=__builtin_ctz(S); unsigned R=S&(S-1); int best=mt[R]; for(unsigned t=adj[x]&R;t;t&=t-1){ int y=__builtin_ctz(t); best=max(best,1+mt[R^(1u<<y)]); } mt[S]=best; }
    int nu=mt[full];
    // p: ends[S] = set of possible last vertices of a Hamiltonian path of G[S]
    vector<unsigned> en(N,0); for(int i=0;i<n;i++)en[1u<<i]=1u<<i;
    for(unsigned S=1;S<N;S++){ if(!en[S])continue; for(unsigned e=en[S];e;e&=e-1){ int x=__builtin_ctz(e); for(unsigned t=adj[x]&~S;t;t&=t-1){ int y=__builtin_ctz(t); en[S|(1u<<y)]|=1u<<y; } } }
    vector<signed char> cv(N,0); for(unsigned S=1;S<N;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned P=rest;;P=(P-1)&rest){ if(en[P|low]){ int c=cv[rest^P]+1; if(c<best)best=c; } if(!P)break; } cv[S]=best; }
    int p=cv[full]; cnt++; int tau=n-f;
    if(p+nu>f){fail++; printf("PNU-FAIL %s p=%d nu=%d f=%d\n",s.c_str(),p,nu,f);} if(p+nu==f)eq++;
    if(n-p < (3*tau+1)/2){fl32++; printf("L32-FAIL %s\n",s.c_str());}
    if(n>=2 && p+n+1>2*f){fc40++; printf("C40-FAIL %s\n",s.c_str());} }
  printf("REFPNU graphs=%ld pnu_fail=%ld equality=%ld L32_fail=%ld conj40_fail=%ld\n",cnt,fail,eq,fl32,fc40); }
