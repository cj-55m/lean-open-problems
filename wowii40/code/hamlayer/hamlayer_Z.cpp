// hamlayer_Z mode [verbose]: stdin graph6 bipartite graphs (any), n<=14.
// Claim Z(G,M,T): M a matching of G, T a MINIMUM feedback vertex set, F=G-T. Exists a matching N in G-M, saturating T, every N-edge joining T to F,
//   with M u N acyclic (a linear forest).
// mode 0: M ranges over all PERFECT matchings; mode 1: over ALL matchings (incl. empty); mode 2: all MAXIMAL matchings.  T ranges over ALL minimum FVS.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; int mate[16]; char buf[512]; int mode,verbose; long nG,nTriples,fail,printed; vector<unsigned> minT;
bool acyclicSub(unsigned S){ bool ch=true; while(ch&&S){ch=false; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){S^=1u<<v;ch=true;}}} return S==0; }
int nm[16]; // N-mate
int par[16]; int findp(int x){while(par[x]!=x)x=par[x];return x;}
bool tryN(unsigned T,unsigned Tleft,unsigned F){ if(!Tleft){ return true; }
  int t=__builtin_ctz(Tleft);
  for(unsigned c=adj[t]&F;c;c&=c-1){ int g=__builtin_ctz(c); if(mate[t]==g||nm[g]>=0)continue; int a=findp(t),b=findp(g); if(a==b)continue; // would close cycle in M u N
    // union with undo: save
    int save=par[a]; par[a]=b; nm[g]=t; nm[t]=g; bool ok=tryN(T,Tleft&(Tleft-1),F); nm[g]=-1; nm[t]=-1; par[a]=save; if(ok)return true; }
  return false; }
void testM(){ for(unsigned T:minT){ unsigned F=((1u<<n)-1)&~T; nTriples++; for(int i=0;i<n;i++){par[i]=i;nm[i]=-1;} for(int i=0;i<n;i++) if(mate[i]>i&&mate[i]<n){ par[findp(i)]=findp(mate[i]); }
    if(!tryN(T,T,F)){ fail++; if(verbose&&printed<verbose){printed++; char bb[512]; strcpy(bb,buf); bb[strcspn(bb," \n")]=0; printf("ZFAIL %s T=%x M=",bb,T); for(int i=0;i<n;i++) if(mate[i]>i&&mate[i]<n)printf("%d-%d ",i,mate[i]); printf("\n");} } } }
void recM(int i){ while(i<n&&mate[i]>=0)i++; if(i>=n){ if(mode==0){ for(int v=0;v<n;v++) if(mate[v]<0)return; } if(mode==2){ for(int v=0;v<n;v++) if(mate[v]<0) for(unsigned t=adj[v];t;t&=t-1) if(mate[__builtin_ctz(t)]<0)return; } testM(); return; }
  if(mode!=0){ mate[i]=n; recM(i+1); mate[i]=-1; } // leave unmatched (marker n)
  for(unsigned t=adj[i];t;t&=t-1){int j=__builtin_ctz(t); if(j>i&&mate[j]<0){mate[i]=j;mate[j]=i; recM(i+1); mate[i]=-1;mate[j]=-1;} else if(j<i && mate[j]<0 && mode!=0){ /* j<i unmatched-by-choice: handled since j was marked n */ } } }
int main(int argc,char**argv){ mode=atoi(argv[1]); verbose=argc>2?atoi(argv[2]):0;
  while(fgets(buf,512,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    // all minimum FVS
    minT.clear(); int best=99; unsigned N=1u<<n; for(unsigned T=0;T<N;T++){ int c=__builtin_popcount(T); if(c>best)continue; if(acyclicSub((N-1)&~T)){ if(c<best){best=c;minT.clear();} minT.push_back(T);} }
    nG++; for(int i=0;i<n;i++)mate[i]=-1; recM(0); }
  printf("mode=%d graphs=%ld (G,M,T) triples=%ld fail=%ld\n",mode,nG,nTriples,fail); }
