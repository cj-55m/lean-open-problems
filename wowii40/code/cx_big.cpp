// Exact f,b,p for n<=25 graphs (graph6 on stdin, optional trailing label after space).
// prints: label/g6 n f b p slack bip twoconn scat(max_S c(G-S)-|S|) dom(1 if 2-conn & scat<p)
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[32];
static vector<unsigned char> acyc, bp, m_; static vector<unsigned> E_;
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){
  int doscat = argc>1? atoi(argv[1]):1;
  static char line[4096];
  while(fgets(line,4096,stdin)){
    if(line[0]=='>'||line[0]=='\n') continue;
    char *lab=strchr(line,' '); if(lab){*lab=0;lab++; lab[strcspn(lab,"\n")]=0;} else line[strcspn(line,"\n")]=0;
    n=line[0]-63; if(n>25){fprintf(stderr,"n too big\n");continue;}
    for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    size_t N=(size_t)1<<n; unsigned full=N-1; acyc.assign(N,0);bp.assign(N,0);m_.assign(N,0);E_.assign(N,0);
    int f=0,b=0; acyc[0]=1;bp[0]=1;
    for(unsigned S=1;S<=full&&S;S++){
      int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; }
      else { acyc[S]=0; bp[S]=bipf(S); }
      int c=__builtin_popcount(S); if(acyc[S]&&c>f)f=c; if(bp[S]&&c>b)b=c;
      int best=99; unsigned e=0;
      for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d = (adj[v]&E_[U])? m_[U] : m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v; }
      m_[S]=best;E_[S]=e;
      if(S==full)break;
    }
    int p=m_[full]; int s=2*f-b-p-1;
    bool tc=n>=3; for(int v=0;v<n&&tc;v++) if(comps(full^(1u<<v))!=1) tc=false;
    int scat=-99; if(doscat) for(unsigned S=0;S<full;S++){int c=comps(full^S)-__builtin_popcount(S); if(c>scat)scat=c;}
    printf("%s n=%d f=%d b=%d p=%d slack=%d bip=%d 2c=%d scat=%d dom=%d conn=%d\n",lab?lab:line,n,f,b,p,s,(int)bp[full],(int)tc,scat,(int)(tc&&doscat&&scat<p),comps(full)==1);
    fflush(stdout);
  }
}
