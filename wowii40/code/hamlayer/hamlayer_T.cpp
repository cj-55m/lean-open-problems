// hamlayer_T a b : stdin = genbg a b graphs (A = first a vertices, B = next b), a >= b >= 1.
// keeps graphs with f = a+1.  G+ = G + (a-b) new B-vertices adjacent to all of A (balanced a+a).
// T0: p(G) <= a-b+1  <=> G+ has a Ham path with an end in B(original) [any y]
// T1: for every y in B: G+ has Ham path starting at y        (L: deg(y)<=1, other B deg 2)
// T2: for every y in B, x in A: G+ has Ham path y -> x
// E (a>b): p(G) = a-b  <=> G + (a-b-1) universal has a Ham path with both ends in A
// prints summary counts split by connected / not; with verbose prints failures.
#include <bits/stdc++.h>
using namespace std;
int n,a,b; unsigned adj[18]; static unsigned char acyc[1<<17]; static unsigned dp[1<<17];
bool hasForest(int nn,int target){ unsigned N=1u<<nn; acyc[0]=1;
  for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
    acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0; if(acyc[S] && __builtin_popcount(S)>=target) return true; } return false; }
unsigned endsFrom(int s,int nn,unsigned*ad){ unsigned N=1u<<nn; for(unsigned S=0;S<N;S++)dp[S]=0; dp[1u<<s]=1u<<s;
  for(unsigned S=1;S<N;S++){ unsigned e=dp[S]; if(!e)continue; for(unsigned t=e;t;t&=t-1){int v=__builtin_ctz(t); for(unsigned u=ad[v]&~S;u;u&=u-1){int w=__builtin_ctz(u); dp[S|(1u<<w)]|=1u<<w;}}}
  return dp[N-1]; }
int main(int argc,char**argv){ a=atoi(argv[1]); b=atoi(argv[2]); n=a+b; int verbose=argc>3?atoi(argv[3]):0; char buf[256];
  long cnt[2]={0,0},f0[2]={0,0},f1[2]={0,0},f2[2]={0,0},fe[2]={0,0};
  while(fgets(buf,256,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<18;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int bb=((p[k/6]-63)>>(5-k%6))&1; k++; if(bb){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    if(hasForest(n,a+2))continue;
    unsigned seen=1,fr=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&~seen; seen|=nw; fr|=nw;} int conn=(seen==(1u<<n)-1);
    unsigned ad[18]; for(int i=0;i<18;i++)ad[i]=adj[i]; unsigned AM=(1u<<a)-1; int nn=2*a;
    for(int z=n;z<nn;z++){ad[z]=AM; for(int i=0;i<a;i++)ad[i]|=1u<<z;}
    int t0=0,t1=1,t2=1; for(int y=a;y<n;y++){ unsigned e=endsFrom(y,nn,ad)&AM; if(e)t0=1; else t1=0; if(e!=AM)t2=0; }
    int E=1; if(a>b){ E=0; unsigned ad2[18]; for(int i=0;i<nn-1;i++)ad2[i]=ad[i]&((1u<<(nn-1))-1); for(int x=0;x<a&&!E;x++) if(endsFrom(x,nn-1,ad2)&AM)E=1; }
    cnt[conn]++; if(!t0)f0[conn]++; if(!t1)f1[conn]++; if(!t2)f2[conn]++; if(!E)fe[conn]++;
    if(verbose && ((verbose&1&&!t0)||(verbose&2&&!t1)||(verbose&4&&!t2)||(verbose&8&&!E))){buf[strcspn(buf,"\n")]=0; printf("%s conn=%d T0=%d T1=%d T2=%d E=%d\n",buf,conn,t0,t1,t2,E);} }
  for(int c=1;c>=0;c--)printf("a=%d b=%d %s: graphs=%ld failT0=%ld failT1=%ld failT2=%ld failE=%ld\n",a,b,c?"connected":"disconnected",cnt[c],f0[c],f1[c],f2[c],fe[c]); }
