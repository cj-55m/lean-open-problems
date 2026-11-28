// Exhaustive lemma tests. graph6 on stdin (connected graphs, n>=2).
// T1 (deletion inequality): for all S subset V (S != V): 2f(G) >= p(G-S) + b(G) - |S| + cnt(G-S)
// T2: p(G-S) <= p(G) + |S|
// T3: f >= alpha+1
// T4 (Chvatal-Erdos corollary): p <= max(1, alpha - kappa)
// T1' (sharp deletion inequality): 2f(G) >= p(G-S) + b(G) - min_{B max bipartite}|S cap B| + cnt(G-S)
// T1+ (CONJECTURED bonus): for nonempty S: 2f(G) >= p(G-S) + b(G) - min_B|S cap B| + cnt(G-S) + 1
// T5: bipartite => p >= n - 2 mu  (mu = n - alpha by Konig)   [checked as p >= 2 alpha - n when bipartite]
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char hp[1<<14][14]; static bool ham[1<<14]; static int cov[1<<14];
void compinfo(unsigned S,int&c,int&cn){c=0;cn=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++; if(seen&(seen-1)) cn++;} }
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(){ string line; long v1p=0, v1plus=0; vector<unsigned> Bs; long cnt=0, v1=0,v2=0,v3=0,v4=0,v5=0, t1tight=0;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; cnt++; int f=0,b=0,al=0,kappa=n-1;
    for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S),cc,cn; compinfo(S,cc,cn); int e=edges(S); if(e==c-cc&&c>f)f=c; if(e==0&&c>al)al=c; if(c>b&&bip(S))b=c; }
    for(unsigned S=0;S<full;S++){ int cc,cn; compinfo(full^S,cc,cn); int s=__builtin_popcount(S); if(cc>1 && s<kappa) kappa=s; }
    for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
    cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    int p=cov[full]; Bs.clear(); for(unsigned S=1;S<=full;S++) if((int)__builtin_popcount(S)==b && bip(S)) Bs.push_back(S);
    for(unsigned S=0;S<full;S++){ int cc,cn; compinfo(full^S,cc,cn); int s=__builtin_popcount(S); int rhs=cov[full^S]+b-s+cn; if(2*f<rhs){v1++; printf("T1 VIOLATION %s S=%x\n",line.c_str(),S);} if(2*f==rhs) t1tight++; { int m=99; for(unsigned B:Bs) m=min(m,(int)__builtin_popcount(S&B)); int r2=cov[full^S]+b-m+cn; if(2*f<r2){v1p++; printf("T1' VIOLATION %s S=%x\n",line.c_str(),S);} if(S && 2*f<r2+1){ v1plus++; if(v1plus<4) printf("T1+ violation %s S=%x\n",line.c_str(),S);} } if(cov[full^S]>p+s){v2++; printf("T2 VIOLATION %s\n",line.c_str());} }
    if(f<al+1){v3++; printf("T3 VIOLATION %s\n",line.c_str());}
    if(p>max(1,al-kappa)){v4++; printf("T4 VIOLATION %s p=%d al=%d k=%d\n",line.c_str(),p,al,kappa);}
    if(b==n && p<2*al-n){v5++; printf("T5 VIOLATION %s\n",line.c_str());}
  }
  printf("T1'=%ld T1+=%ld | ",v1p,v1plus); printf("graphs=%ld violations T1=%ld T2=%ld T3=%ld T4=%ld T5=%ld (T1 tight pairs=%ld)\n",cnt,v1,v2,v3,v4,v5,t1tight);
}
