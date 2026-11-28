// konig_crit.cpp: list connected bipartite tau-edge-critical graphs (tau(G-e)<tau(G) for every edge e); g6 stdin.
// prints g6, n, m, tau, #minFVS, #minFVS that are one-sided (inside one colour class), degree sequence
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n; u32 adj[32];
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
int tau(int ub){u32 full=(1u<<n)-1; if(acyc(full))return 0; for(int k=1;k<=ub;k++){ for(u32 t=(1u<<k)-1;t<=full;){ if(acyc(full&~t))return k; u32 c=t&-t,r=t+c; t=(((r^t)>>2)/c)|r; }} return ub+1;}
int main(int argc,char**argv){ int quiet=argc>1; char buf[256]; long long ng=0,nc=0,nos=0; map<int,long long> bytau;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; int tt=tau(n); if(tt==0)continue; bool crit=true; int m=0;
    for(int a=0;a<n&&crit;a++)for(int b=a+1;b<n&&crit;b++)if((adj[a]>>b)&1){ adj[a]^=1u<<b;adj[b]^=1u<<a; if(tau(tt-1)>=tt)crit=false; adj[a]^=1u<<b;adj[b]^=1u<<a;}
    if(!crit)continue; nc++; bytau[tt]++;
    int col[32]; for(int i=0;i<n;i++)col[i]=-1; col[0]=0; {vector<int>q{0}; for(size_t h=0;h<q.size();h++){int a=q[h];u32 mm=adj[a];while(mm){int b=__builtin_ctz(mm);mm&=mm-1;if(col[b]<0){col[b]=1-col[a];q.push_back(b);}}}}
    u32 c0=0; for(int i=0;i<n;i++)if(col[i]==0)c0|=1u<<i; u32 full=(1u<<n)-1; int nf=0,os=0;
    for(u32 t=(1u<<tt)-1;t<=full;){ if(acyc(full&~t)){nf++; if((t&c0)==t||(t&c0)==0)os++;} u32 c=t&-t,r=t+c; t=(((r^t)>>2)/c)|r; }
    if(os)nos++;
    if(!quiet){ printf("%s n=%d tau=%d minFVS=%d onesided=%d deg:",buf,n,tt,nf,os); for(int i=0;i<n;i++){printf("%d",__builtin_popcount(adj[i]));m+=__builtin_popcount(adj[i]);} printf(" m=%d\n",m/2);} }
  printf("graphs=%lld critical=%lld with-one-sided-minFVS=%lld ;",ng,nc,nos); for(auto&k:bytau)printf(" tau%d:%lld",k.first,k.second); printf("\n");
}
