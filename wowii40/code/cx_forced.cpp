// cx_forced: for each graph6 on stdin (n<=16) compute f,b,p and, for every vertex v, f(G-v), b(G-v), p(G-v), connectivity of G-v.
// Checks Lemma "forced-forest-vertex": if f(G-v)=f(G)-1 then slack(G) >= slack(G-v)   (slack = 2f-b-p-1)  [any v; G-v may be disconnected]
// Prints per graph: g6 n f b p slack nforced(#v with f(G-v)<f(G)) nforced_noncut ; and VIOLATION lines if the lemma inequality fails.
// With argv[1]=1 prints only graphs with nforced_noncut==0 ("survivors").
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char acyc[1<<16], bp[1<<16], m_[1<<16]; static unsigned short E_[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){
  int only=argc>1?atoi(argv[1]):0; char line[256]; long cnt=0,viol=0,surv=0,withforced=0;
  while(fgets(line,256,stdin)){
    if(line[0]=='>') continue; line[strcspn(line," \n")]=0;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; int f=0,b=0; int fv[16]={0},bv[16]={0}; acyc[0]=1;bp[0]=1;m_[0]=0;E_[0]=0;
    for(unsigned S=1;S<=full;S++){
      int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; } else { acyc[S]=0; bp[S]=bipf(S); }
      int c=__builtin_popcount(S);
      if(acyc[S]){ if(c>f)f=c; for(unsigned t=full&~S;t;t&=t-1){int v=__builtin_ctz(t); if(c>fv[v])fv[v]=c;} }
      if(bp[S]){ if(c>b)b=c; for(unsigned t=full&~S;t;t&=t-1){int v=__builtin_ctz(t); if(c>bv[v])bv[v]=c;} }
      int best=99; unsigned e=0;
      for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;}
      m_[S]=best;E_[S]=e;
    }
    int p=m_[full], s=2*f-b-p-1; int nf=0,nfnc=0; cnt++;
    for(int v=0;v<n;v++){ unsigned R=full^(1u<<v); int pv=m_[R]; int sv=2*fv[v]-bv[v]-pv-1; bool cut=comps(R)!=1;
      if(fv[v]<f){ nf++; if(!cut)nfnc++; if(s<sv){viol++; printf("VIOLATION %s v=%d\n",line,v);} } }
    if(nfnc) withforced++; else surv++;
    if(!only || nfnc==0) printf("%s n=%d f=%d b=%d p=%d slack=%d nforced=%d nforced_noncut=%d\n",line,n,f,b,p,s,nf,nfnc);
  }
  fprintf(stderr,"graphs=%ld lemma_violations=%ld with_forced_noncut_vertex=%ld survivors=%ld\n",cnt,viol,withforced,surv);
}
