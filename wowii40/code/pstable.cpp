// R1 nonbipartite-H2 agent: reads graph6; counts graphs with p>=2 and p(G-v) <= p(G) for ALL v ("p-stable non-traceable").
// By the hub corollary (lemmas/deletion_reduction.md) a 2-connected minimal counterexample must be in this class.
// Prints them with f-essential info: nA = #{v : f(G-v) < f(G)} (if nA>0 reduction (A) applies).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char m_[1<<13], acyc[1<<13], fS[1<<13]; static unsigned short E_[1<<13];
int main(){ char line[256]; long cnt=0,p2=0,st=0,stnoA=0;
  while(fgets(line,256,stdin)){ if(line[0]=='>')continue; n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; m_[0]=0;E_[0]=0; cnt++;
    for(unsigned S=1;S<=full;S++){ int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best)e|=1u<<v;} m_[S]=best;E_[S]=e; }
    int p=m_[full]; if(p<2) continue; p2++; bool ok=true; for(int v=0;v<n&&ok;v++) if(m_[full^(1u<<v)]>p) ok=false; if(!ok) continue; st++;
    acyc[0]=1;fS[0]=0; for(unsigned S=1;S<=full;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} acyc[S]= leaf>=0? acyc[S^(1u<<leaf)]:0; int ff=acyc[S]?__builtin_popcount(S):0; for(unsigned t=S;t;t&=t-1){unsigned U=S&~(t&-t); if(fS[U]>ff)ff=fS[U];} fS[S]=ff; }
    int nA=0; for(int v=0;v<n;v++) if(fS[full^(1u<<v)]<fS[full]) nA++; if(!nA) stnoA++;
    line[strcspn(line,"\n")]=0; printf("%s n=%d p=%d f=%d nA=%d\n",line,n,p,fS[full],nA); }
  fprintf(stderr,"n=%d graphs=%ld p>=2:%ld pstable:%ld pstable_noA:%ld\n",n,cnt,p2,st,stnoA); }
