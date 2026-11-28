// bip1: reads graph6 (connected bipartite, n<=16) from stdin. For each graph computes
// n, p (path cover), f (max induced forest), sc (scattering bound max_S c(G-S)-|S|, S may be empty),
// fA,fB one-sided forests (whole side + max acyclic extension), 2-connectivity.
// Prints aggregated histograms + witnesses of minimum values.
// usage: geng -c -b n | ./bip1 [verbose]
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char hp[1<<16][16]; static bool ham[1<<16]; static signed char cov[1<<16]; static signed char ecnt[1<<16], ccnt[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
int pathcover(){ unsigned full=(1u<<n)-1;
  for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
  if(ham[full]) return 1;
  cov[0]=0;
  for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
  return cov[full]; }
int main(int argc,char**argv){
  bool verbose=argc>1; char line[64]; long cnt=0,cntH=0;
  map<int,long> hs, hone, honeH, hbigH, hsH; int ms=99,mone=99,mbigH=99,moneH=99;
  while(fgets(line,64,stdin)){
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; 
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++;
    // bipartition
    unsigned A=1,seen=1,fr=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&~seen; seen|=nb; fr|=nb; if(!((A>>v)&1)) A|=nb;}
    unsigned B=full^A;
    int p=pathcover();
    int f=0,fA=0,fB=0,sc=-99; bool twoconn=true;
    for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); int cc=comps(S); 
      // scattering with removed set = complement of S
      if(S){ int v=cc-(n-c); if(v>sc) sc=v; if(c==n-1 && cc>1) twoconn=false; }
      if(c>f || ((S&A)==A && c>fA) || ((S&B)==B && c>fB)){ if(edges(S)==c-cc){ if(c>f)f=c; if((S&A)==A && c>fA)fA=c; if((S&B)==B && c>fB)fB=c; } } }
    int a=__builtin_popcount(A), b=n-a;
    int s=2*f-n-p-1, one=2*max(fA,fB)-n-p-1; int fbig = a>b?fA:(b>a?fB:max(fA,fB)); int big=2*fbig-n-p-1;
    hs[s]++; hone[one]++;
    bool H=twoconn && n>=4 && sc<p;
    if(H){cntH++; hsH[s]++; honeH[one]++; hbigH[big]++;}
    if(s<ms){ms=s; printf("minslack n=%d s=%d f=%d p=%d sc=%d a=%d b=%d fA=%d fB=%d %s",n,s,f,p,sc,a,b,fA,fB,line);} 
    if(one<mone){mone=one; printf("minone n=%d one=%d f=%d p=%d sc=%d a=%d b=%d fA=%d fB=%d H=%d %s",n,one,f,p,sc,a,b,fA,fB,(int)H,line);} 
    if(H&&one<moneH){moneH=one; printf("minoneH n=%d one=%d f=%d p=%d sc=%d a=%d b=%d fA=%d fB=%d %s",n,one,f,p,sc,a,b,fA,fB,line);} 
    if(H&&big<mbigH){mbigH=big; printf("minbigH n=%d big=%d f=%d p=%d sc=%d a=%d b=%d fA=%d fB=%d %s",n,big,f,p,sc,a,b,fA,fB,line);} 
    if(getenv("ROW")) printf("ROW %d %d %d %d %d %d %d %d %d %s",n,p,sc,f,a,b,fA,fB,(int)twoconn,line);
    if(verbose && s==0) printf("TIGHT n=%d f=%d p=%d sc=%d a=%d b=%d fA=%d fB=%d tc=%d %s",n,f,p,sc,a,b,fA,fB,(int)twoconn,line);
    if(verbose && (one<0)) printf("ONEFAIL n=%d one=%d s=%d f=%d p=%d sc=%d a=%d b=%d fA=%d fB=%d H=%d %s",n,one,s,f,p,sc,a,b,fA,fB,(int)H,line);
  }
  printf("TOTAL %ld H1class %ld\n",cnt,cntH);
  printf("slack:");for(auto&kv:hs)printf(" %d:%ld",kv.first,kv.second); printf("\nonesided:");for(auto&kv:hone)printf(" %d:%ld",kv.first,kv.second);
  printf("\nH slack:");for(auto&kv:hsH)printf(" %d:%ld",kv.first,kv.second);printf("\nH onesided:");for(auto&kv:honeH)printf(" %d:%ld",kv.first,kv.second);printf("\nH bigside:");for(auto&kv:hbigH)printf(" %d:%ld",kv.first,kv.second);printf("\n");
}
