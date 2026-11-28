// Exhaustive checker for WOWII Conj 40. Reads graph6 on stdin (n<=16 fast path n<=13).
// For each graph: f (max induced forest), b (max induced bipartite), p (path cover number),
// p_v (min path cover with v an endpoint of its path).  slack = 2f - b - p - 1.
// Usage: cx_check [T]   prints graphs with slack<=T (default 0) as:
//   g6 n f b p slack bip twoconn scat maxpv
// and at EOF a histogram line to stderr.  scat = max over S of c(G-S)-|S| (S nonempty proper... all S with G-S nonempty)
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char acyc[1<<16], bp[1<<16], m_[1<<16]; static unsigned short E_[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){
  int T = argc>1? atoi(argv[1]):0; int wantS = argc>2? atoi(argv[2]):1;
  char line[256]; map<int,long> hist; long cnt=0, sviol=0; map<int,long> histS; map<array<int,3>,long> histD; int T2 = argc>3? atoi(argv[3]):1;
  while(fgets(line,256,stdin)){
    if(line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; int f=0,b=0; acyc[0]=1;bp[0]=1;
    for(unsigned S=1;S<=full;S++){
      int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; }
      else { acyc[S]=0; bp[S]=bipf(S); }
      int c=__builtin_popcount(S); if(acyc[S]&&c>f)f=c; if(bp[S]&&c>b)b=c;
    }
    // path cover dp
    m_[0]=0;E_[0]=0;
    for(unsigned S=1;S<=full;S++){
      int best=99; unsigned e=0;
      for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d = (adj[v]&E_[U])? m_[U] : m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v; }
      m_[S]=best;E_[S]=e;
    }
    int p=m_[full]; int maxpv = (E_[full]==full)? p : p+1;
    int s=2*f-b-p-1; hist[s]++; cnt++;
    int sS=2*f-b-maxpv-1; histS[sS]++; if(n>=2 && sS<0) sviol++;
    { int cls=0; bool tc2=n>=3; if(p>=2){ for(int v=0;v<n&&tc2;v++) if(comps(full^(1u<<v))!=1) tc2=false;
        if(tc2){ bool ok=true; for(unsigned S=1;S<full&&ok;S++){ if(comps(full^S) >= p+__builtin_popcount(S)) ok=false; }
          if(ok){ if(bp[full]) cls=1; else { bool h=true; for(unsigned S=1;S<=full&&h;S++) if(bp[S]&&__builtin_popcount(S)==b&&m_[S]>=p) h=false; cls= h?2:3; } } } }
      histD[{cls,p,s}]++; if(cls&&s<=T2){ line[strcspn(line,"\n")]=0; printf("DOM%d %s n=%d f=%d b=%d p=%d slack=%d\n",cls,line,n,f,b,p,s);} }
    if(s<=T || (wantS && n>=2 && sS<0)){
      bool bip=bp[full]; bool tc=true; for(int v=0;v<n;v++) if(comps(full^(1u<<v))!=1) tc=false; if(n<3) tc=false;
      int scat=-99; for(unsigned S=0;S<full;S++){int c=comps(full^S)-__builtin_popcount(S); if(c>scat)scat=c;}
      line[strcspn(line,"\n")]=0;
      printf("%s %d %d %d %d %d %d %d %d %d\n",line,n,f,b,p,s,(int)bip,(int)tc,scat,maxpv);
    }
  }
  fprintf(stderr,"n=%d count=%ld hist:",n,cnt); for(auto&kv:hist)fprintf(stderr," %d:%ld",kv.first,kv.second);
  fprintf(stderr," | S-hist:"); for(auto&kv:histS)fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr," | Sviol=%ld\n",sviol);
  for(auto&kv:histD)fprintf(stderr,"  cls=%d p=%d slack=%d : %ld\n",kv.first[0],kv.first[1],kv.first[2],kv.second);
}
