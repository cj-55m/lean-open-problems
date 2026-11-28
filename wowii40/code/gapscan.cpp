// R1 nonbipartite-H2 agent: reads graph6, prints graphs with p > max(scat,1) (path cover number exceeds scattering bound), with Z = never-endpoint set.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned char m_[1<<18]; static unsigned E_[1<<18];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int main(int argc,char**argv){ char line[256]; long cnt=0,gap=0; int pr=argc>1?atoi(argv[1]):1;
  while(fgets(line,256,stdin)){ if(line[0]=='>')continue; n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; m_[0]=0;E_[0]=0;
    for(unsigned S=1;S<=full;S++){ int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v;} m_[S]=best;E_[S]=e; }
    int p=m_[full]; cnt++; if(p<2) continue; int scat=-99; for(unsigned S=0;S<full;S++){int c=comps(full^S)-__builtin_popcount(S); if(c>scat)scat=c;}
    if(scat<p){gap++; if(pr){line[strcspn(line,"\n")]=0; printf("%s n=%d p=%d scat=%d Z=%x\n",line,n,p,scat,full&~E_[full]);} } }
  fprintf(stderr,"graphs=%ld gap=%ld\n",cnt,gap); }
