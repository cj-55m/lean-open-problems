// (shared eval code from cx_anneal)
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

// cx_extend: one-vertex extensions. For every input graph6 (n vertices) add a new vertex adjacent to every
// subset of size>=2, evaluate, and print children that are in the residual domain (2-connected, scat<p, p>=2)
// with slack<=T.   usage: cx_extend T < parents.g6
int main(int argc,char**argv){
  int T=atoi(argv[1]); char line[256];
  while(fgets(line,256,stdin)){
    int n0=line[0]-63; n=n0+1; if(n>18) continue; unsigned base[20];
    for(int i=0;i<n;i++)base[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n0;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){base[i]|=1u<<j;base[j]|=1u<<i;} }
    for(unsigned N=3;N<(1u<<n0);N++){ if(__builtin_popcount(N)<2) continue;
      for(int i=0;i<n0;i++) adj[i]=base[i]|(((N>>i)&1u)<<n0); adj[n0]=N;
      int obj=eval(1); int s=2*F-B-P-1;
      if(TC && SC<P && P>=2 && s<=T) pr("CH",obj);
    }
  }
}
