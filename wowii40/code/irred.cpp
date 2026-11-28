// irred: graph6 (general connected graphs, n<=16) from stdin. For each graph reports which reductions apply:
//  (a) some non-bridge edge e with f(G-e)=f(G)            [edge reduction]
//  (b) some non-cut vertex v with f(G-v)=f(G)-1            [vertex reduction]
//  (c) some nonempty S with p(G-S)+c'(G-S) >= p(G)+|S|+1   [separator induction, Lemma A; c' = #components with >=2 vertices]
//  (d) p(G) <= sc(G)                                       [scattering lemma of R1]
// prints "IRRED ..." for graphs where none applies (candidates for a minimal counterexample), and a summary.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned reach[1<<16]; static signed char cov[1<<16], cyc[1<<16], cmp[1<<16], cmp2[1<<16];
int comps(unsigned S,int*nontriv=0){int c=0,c2=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++; if(seen&(seen-1))c2++;} if(nontriv)*nontriv=c2; return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
long *HP=0;
int main(int argc,char**argv){ char line[128]; long cnt=0,ca=0,cb=0,cc=0,cd=0,ci=0;
  while(fgets(line,128,stdin)){
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++;
    int f=0,b=0; cmp[0]=0;cmp2[0]=0;
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); int c2; cmp[S]=comps(S,&c2); cmp2[S]=c2; cyc[S]=edges(S)-c+cmp[S]; if(cyc[S]==0&&c>f)f=c;}
    reach[0]=0; for(unsigned S=1;S<=full;S++){ if(!(S&(S-1))){reach[S]=S;continue;} unsigned r=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; }
    cov[0]=0; for(unsigned S=1;S<=full;S++){ if(reach[S]){cov[S]=1;continue;} unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(reach[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    int p=cov[full];
    int sc=-99; for(unsigned S=1;S<=full;S++){ int v=cmp[S]-(n-__builtin_popcount(S)); if(v>sc)sc=v; }
    bool rd=(p<=sc);
    bool rc=false; int bests=99; unsigned bestT=0; for(unsigned T=1;T<full;T++){ int s=n-__builtin_popcount(T); if(cov[T]+cmp2[T]>=p+s+1){ rc=true; if(s<bests){bests=s;bestT=T;} } }
    if(rc&&getenv("SHOWS")&&p>=2) printf("SEP p=%d minS=%d S=%x pGS=%d c=%d cnontriv=%d %s",p,bests,full^bestT,cov[bestT],cmp[bestT],cmp2[bestT],line);
    bool rb=false; for(int v=0;v<n&&!rb;v++){ if(cmp[full^(1u<<v)]!=1) continue; bool avoid=false; for(unsigned S=1;S<=full;S++) if(!((S>>v)&1)&&cyc[S]==0&&__builtin_popcount(S)==f){avoid=true;break;} if(!avoid) rb=true; }
    bool ra=false; for(int u=0;u<n&&!ra;u++)for(unsigned t=adj[u]>>(u+1)<<(u+1);t&&!ra;t&=t-1){int v=__builtin_ctz(t);
      adj[u]^=1u<<v; adj[v]^=1u<<u; bool bridge=(comps(full)!=1); adj[u]^=1u<<v; adj[v]^=1u<<u; if(bridge) continue;
      bool crit=false; for(unsigned S=1;S<=full&&!crit;S++){ if(cyc[S]!=1||__builtin_popcount(S)!=f+1||!((S>>u)&1)||!((S>>v)&1)) continue;
        adj[u]^=1u<<v; adj[v]^=1u<<u; int c1=comps(S); adj[u]^=1u<<v; adj[v]^=1u<<u; if(c1==cmp[S]) crit=true; }
      if(!crit) ra=true; }
    ca+=ra; cb+=rb; cc+=rc; cd+=rd; { static long h[2][8]; if(p>=2){ h[0][(ra?1:0)+(rb?2:0)+(rc?4:0)]++; } if(getenv("HIST")&&feof(stdin)==0){} if(getenv("HIST")) { static bool reg=false; if(!reg){reg=true; atexit([](){ });} } extern long *HP; HP=&h[0][0]; } if(!(ra||rb||rc)){ static long abc=0, abc2=0; abc++; if(p>=2){abc2++; printf("ABC-IRRED-P2 n=%d p=%d sc=%d f=%d %s",n,p,sc,f,line);} if(getenv("ABC")) printf("ABC n=%d m=%d p=%d sc=%d f=%d %s",n,edges(full),p,sc,f,line); }
    if(!(ra||rb||rc||rd)){ ci++; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>b&&bip(S))b=c;} printf("IRRED n=%d m=%d p=%d sc=%d f=%d b=%d slack=%d %s",n,edges(full),p,sc,f,b,2*f-p-b-1,line); }
    else if(argc>1) printf("RED a=%d b=%d c=%d d=%d p=%d sc=%d f=%d %s",(int)ra,(int)rb,(int)rc,(int)rd,p,sc,f,line);
  }
  if(HP){printf("P2HIST(mask a=1,b=2,c=4):"); for(int i=0;i<8;i++)printf(" %d:%ld",i,HP[i]); printf("\n");}
  printf("COUNT %ld edge(a) %ld vertex(b) %ld separator(c) %ld scattering(d) %ld IRRED %ld\n",cnt,ca,cb,cc,cd,ci);
}
