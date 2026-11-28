// hamlayer_pm m [verbose]: for G in C_m and EVERY perfect matching M: does G have a Ham cycle / Ham path containing M?
// digraph D_M on [m]: i->j iff x_i ~ M-partner-of-x_j ... we index by X: i -> j iff y(i) ~ x_j, where y(i)=partner of x_i. path x_i y(i) x_j y(j)...
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16]; int part[8]; long nPM,failC,failP; unsigned out[8]; static unsigned short dp[1<<8];
bool check(bool&cyc){ // Ham path in D; cyc = Ham cycle
  bool path=false; cyc=false; unsigned N=1u<<m;
  for(int s=0;s<m;s++){ for(unsigned S=0;S<N;S++)dp[S]=0; dp[1u<<s]=1u<<s;
    for(unsigned S=1;S<N;S++){unsigned e=dp[S]; for(unsigned t=e;t;t&=t-1){int v=__builtin_ctz(t); for(unsigned u=out[v]&~S;u;u&=u-1){int w=__builtin_ctz(u); dp[S|(1u<<w)]|=1u<<w;}}}
    unsigned e=dp[N-1]; if(e)path=true; for(unsigned t=e;t;t&=t-1) if((out[__builtin_ctz(t)]>>s)&1)cyc=true; if(cyc)break; if(s>0&&path&&!cyc){} }
  return path; }
void rec(int i,unsigned usedY){ if(i==m){ for(int a=0;a<m;a++){out[a]=0; for(int b=0;b<m;b++) if(a!=b && ((adj[part[a]]>>b)&1)) out[a]|=1u<<b;} nPM++; bool c; bool p=check(c); if(!c)failC++; if(!p)failP++; return; }
  for(unsigned t=adj[i]&~usedY;t;t&=t-1){int y=__builtin_ctz(t); part[i]=y; rec(i+1,usedY|(1u<<y));} }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; int verbose=argc>2?atoi(argv[2]):0; char buf[512]; long G=0,gC=0,gP=0,tPM=0,tC=0,tP=0;
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    nPM=failC=failP=0; rec(0,0); G++; tPM+=nPM; tC+=failC; tP+=failP; if(failC)gC++; if(failP)gP++;
    if(verbose&&failP){buf[strcspn(buf," \n")]=0; printf("%s PMs=%ld noHC=%ld noHP=%ld\n",buf,nPM,failC,failP);} }
  printf("m=%d graphs=%ld PMs=%ld | PMs not in a Ham cycle: %ld (graphs %ld) | PMs not in a Ham path: %ld (graphs %ld)\n",m,G,tPM,tC,gC,tP,gP); }
