// hamlayer_checkV m : for every G in C_m (first token g6; X=0..m-1) and every edge xy:
//  (V) G'' = G-x-y + K(N(y)-x, N(x)-y) has no induced forest on m+1 vertices;
//  (D2) if deg(y)=2 or deg(x)=2: for the degree-2 vertex w with nbrs u,u': G-w-u' has no induced forest on m+1 vertices and u,u' are adjacent to the whole other class.
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16];
bool acyclicSub(unsigned S,unsigned*ad){ bool ch=true; while(ch&&S){ch=false; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=ad[v]&S; if(!(nb&(nb-1))){S^=1u<<v;ch=true;}}} return S==0; }
bool hasForest(unsigned V,unsigned*ad,int target){ for(unsigned S=V;S;S=(S-1)&V) if(__builtin_popcount(S)==target && acyclicSub(S,ad))return true; return false; }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; char buf[512]; long G=0,E=0,failV=0,d2=0,failD2=0;
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    G++; unsigned ALL=(1u<<n)-1, XM=(1u<<m)-1, YM=ALL^XM;
    for(int x=0;x<m;x++)for(unsigned t=adj[x];t;t&=t-1){ int y=__builtin_ctz(t); E++; unsigned ad[16]; memcpy(ad,adj,sizeof ad);
      for(unsigned a=adj[y]&~(1u<<x);a;a&=a-1)for(unsigned b=adj[x]&~(1u<<y);b;b&=b-1){int x1=__builtin_ctz(a),y1=__builtin_ctz(b); ad[x1]|=1u<<y1; ad[y1]|=1u<<x1;}
      if(hasForest(ALL&~(1u<<x)&~(1u<<y),ad,m+1))failV++; }
    for(int w=0;w<n;w++) if(__builtin_popcount(adj[w])==2){ d2++; int u=__builtin_ctz(adj[w]); int u2=__builtin_ctz(adj[w]&(adj[w]-1)); unsigned other=(w<m)?XM:YM; // class of w
      unsigned full=(w<m)?XM:YM; if(adj[u]!=full||adj[u2]!=full){failD2++;continue;} if(hasForest(ALL&~(1u<<w)&~(1u<<u2),adj,m+1))failD2++; }
  }
  printf("m=%d graphs=%ld edges=%ld failV=%ld | deg2 vertices=%ld failD2=%ld\n",m,G,E,failV,d2,failD2); }
