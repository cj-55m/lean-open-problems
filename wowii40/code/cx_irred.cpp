// cx_irred: deletion-reducibility.  For a connected graph G and nonempty S with G-S connected on >=2 vertices define
//   Delta(S) = 2(f(G)-f(G-S)) - (b(G)-b(G-S)) - (p(G)-p(G-S))  = slack(G) - slack(G-S).
// If Delta(S) >= 0 for some such S then conjecture(G-S) => conjecture(G).  G is IRREDUCIBLE if no such S exists.
// Reads graph6 (n<=16). Prints irreducible graphs; stderr: histogram of the minimum |S| with Delta(S)>=0.
// argv[1]=maxS (only use |S|<=maxS, default n).  argv[2]=1: print every graph with its min reducing |S|.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char acyc[1<<16], bp[1<<16], m_[1<<16], fR[1<<16], bR[1<<16]; static unsigned short E_[1<<16];
bool conn(unsigned S){ if(!S) return false; unsigned seen=S&-S, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} return seen==S;}
bool bipf(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){
  int maxS=argc>1?atoi(argv[1]):99; int all=argc>2?atoi(argv[2]):0; char line[256]; map<int,long> hist; long cnt=0;
  while(fgets(line,256,stdin)){
    if(line[0]=='>') continue; line[strcspn(line," \n")]=0;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*q=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bit=(q[k/6]-63)>>(5-k%6)&1; k++; if(bit){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; acyc[0]=1;bp[0]=1;m_[0]=0;E_[0]=0;fR[0]=0;bR[0]=0;
    for(unsigned S=1;S<=full;S++){
      int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      if(leaf>=0){ unsigned U=S^(1u<<leaf); acyc[S]=acyc[U]; bp[S]=bp[U]; } else { acyc[S]=0; bp[S]=bipf(S); }
      int c=__builtin_popcount(S); int bf=acyc[S]?c:0, bb=bp[S]?c:0;
      int best=99; unsigned e=0;
      for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); if(fR[U]>bf)bf=fR[U]; if(bR[U]>bb)bb=bR[U];
        int d=(adj[v]&E_[U])? m_[U]:m_[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;}
      m_[S]=best;E_[S]=e; fR[S]=bf; bR[S]=bb;
    }
    int f=fR[full],b=bR[full],p=m_[full]; int mn=99; unsigned arg=0;
    for(unsigned S=1;S<full;S++){ int sz=__builtin_popcount(S); if(sz>=mn||sz>maxS||n-sz<2) continue; unsigned R=full^S; if(!conn(R)) continue;
      int D=2*(f-fR[R])-(b-bR[R])-(p-m_[R]); if(D>=0){mn=sz;arg=S;} }
    hist[mn]++; cnt++;
    if(mn==99) printf("IRREDUCIBLE %s n=%d f=%d b=%d p=%d slack=%d\n",line,n,f,b,p,2*f-b-p-1);
    else if(all) printf("%s n=%d f=%d b=%d p=%d slack=%d minS=%d S=%x\n",line,n,f,b,p,2*f-b-p-1,mn,arg);
  }
  fprintf(stderr,"n=%d graphs=%ld min|S| hist:",n,cnt); for(auto&kv:hist)fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr,"\n");
}
