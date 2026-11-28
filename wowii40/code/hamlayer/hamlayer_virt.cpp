// hamlayer_virt m [verbose]: for G in C_m (g6 first token) and each edge xy classify:
//  a: G-x-y in C_{m-1} (good pair)
//  b: exists x' in N(y)-x, y' in N(x)-y with G-x-y+x'y' in C_{m-1}   (single virtual edge)
//  c: exists x' in N(y)-x with G-x-y + {x'y' : y' in N(x)-y} in C_{m-1}, or symmetric star at y'
//  d: none (full K(N(y)-x,N(x)-y) always works: Lemma V)
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16]; static unsigned char acyc[1<<16];
bool acyclicSub(unsigned S,unsigned*ad){ // peel leaves
  bool ch=true; while(ch&&S){ch=false; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=ad[v]&S; if(!(nb&(nb-1))){S^=1u<<v;ch=true;}}} return S==0; }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; int verbose=argc>2?atoi(argv[2]):0; char buf[512]; long G=0,cnt[4]={0,0,0,0},gworst[4]={0,0,0,0},gbest[4]={0,0,0,0};
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    unsigned N=1u<<n; acyc[0]=1; vector<unsigned> Fs;
    for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}}
      acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0; if(acyc[S]&&__builtin_popcount(S)==m+1)Fs.push_back(S); }
    int worst=0,best=3;
    for(int x=0;x<m;x++)for(unsigned ty=adj[x];ty;ty&=ty-1){ int y=__builtin_ctz(ty); vector<unsigned> B; for(unsigned S:Fs) if(!((S>>x)&1)&&!((S>>y)&1))B.push_back(S);
      int cls=3; if(B.empty())cls=0; else { unsigned NX=adj[y]&~(1u<<x), NY=adj[x]&~(1u<<y); unsigned ad[16];
        for(unsigned a=NX;a&&cls>1;a&=a-1)for(unsigned b=NY;b&&cls>1;b&=b-1){int x1=__builtin_ctz(a),y1=__builtin_ctz(b); if((adj[x1]>>y1)&1)continue; memcpy(ad,adj,sizeof ad); ad[x1]|=1u<<y1; ad[y1]|=1u<<x1; bool ok=true; for(unsigned S:B) if(acyclicSub(S,ad)){ok=false;break;} if(ok)cls=1; }
        if(cls>1){ for(unsigned a=NX;a&&cls>2;a&=a-1){int x1=__builtin_ctz(a); memcpy(ad,adj,sizeof ad); for(unsigned b=NY;b;b&=b-1){int y1=__builtin_ctz(b); ad[x1]|=1u<<y1; ad[y1]|=1u<<x1;} bool ok=true; for(unsigned S:B) if(acyclicSub(S,ad)){ok=false;break;} if(ok)cls=2; }
          for(unsigned b=NY;b&&cls>2;b&=b-1){int y1=__builtin_ctz(b); memcpy(ad,adj,sizeof ad); for(unsigned a=NX;a;a&=a-1){int x1=__builtin_ctz(a); ad[x1]|=1u<<y1; ad[y1]|=1u<<x1;} bool ok=true; for(unsigned S:B) if(acyclicSub(S,ad)){ok=false;break;} if(ok)cls=2; } } }
      cnt[cls]++; worst=max(worst,cls); best=min(best,cls); }
    G++; gworst[worst]++; gbest[best]++; if(verbose&&best>=verbose){buf[strcspn(buf," \n")]=0; printf("%s best=%d worst=%d\n",buf,best,worst);} }
  printf("m=%d graphs=%ld edges by class a/b/c/d: %ld %ld %ld %ld | graphs by WORST edge: %ld %ld %ld %ld | graphs by BEST edge: %ld %ld %ld %ld\n",m,G,cnt[0],cnt[1],cnt[2],cnt[3],gworst[0],gworst[1],gworst[2],gworst[3],gbest[0],gbest[1],gbest[2],gbest[3]); }
