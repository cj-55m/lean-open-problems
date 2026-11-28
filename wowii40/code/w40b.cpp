#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char hp[1<<13][13]; static bool ham[1<<13]; static int cov[1<<13];
bool connected(unsigned S){ if(!S) return true; unsigned seen=S&-S, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} return seen==S;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
// returns 2f - (p+b+1)
int slack(int &f,int &b,int &p){
  unsigned full=(1u<<n)-1; f=0;b=0;
  for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>f && edges(S)==c-comps(S)) f=c; if(c>b && bip(S)) b=c;}
  for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
  cov[0]=0;
  for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
  p=cov[full]; return 2*f-(p+b+1);
}
int oneside(unsigned Y,unsigned X){ // max |X'| with Y∪X' forest
  int best=0; for(unsigned T=X;;T=(T-1)&X){ unsigned S=Y|T; int c=__builtin_popcount(T); if(c>best && edges(S)==__builtin_popcount(S)-comps(S)) best=c; if(!T)break;} return best;}
int main(int argc,char**argv){
  int mode=atoi(argv[1]); n=atoi(argv[2]); long trials=atol(argv[3]); double pr=atof(argv[4]); mt19937_64 rng(atoi(argv[5]));
  int minsl=99; long cnt=0; map<int,long> hist;
  for(long it=0;it<trials;it++){
    for(int i=0;i<n;i++)adj[i]=0;
    int a = mode==1 ? 1+rng()%(n-1) : 0; // bipartite: first a vs rest
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ if(mode==1 && !((i<a)&&(j>=a))) continue; if((rng()%1000000)<pr*1000000){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    if(!connected((1u<<n)-1)) continue; cnt++;
    int f,b,p; int s=slack(f,b,p);
    if(mode==1){ unsigned X=(1u<<a)-1, Y=((1u<<n)-1)^X; int xp=oneside(Y,X), yp=oneside(X,Y); int s2=xp+yp-(p+1); int fo=max(__builtin_popcount(Y)+xp,__builtin_popcount(X)+yp); int s3=2*fo-(p+n+1); s=s3; if(s2<0){printf("claimC fails: xp=%d yp=%d p=%d\n",xp,yp,p);} }
    hist[s]++;
    if(s<minsl){minsl=s; printf("n=%d slack=%d f=%d b=%d p=%d adj:",n,s,f,b,p); for(int i=0;i<n;i++)printf(" %x",adj[i]); printf("\n"); fflush(stdout);} 
    if(s<0){printf("COUNTEREXAMPLE\n"); return 0;}
  }
  printf("checked %ld connected; hist:",cnt); for(auto&kv:hist)printf(" %d:%ld",kv.first,kv.second); printf("\n");
}
