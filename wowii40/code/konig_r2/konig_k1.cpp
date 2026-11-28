// konig_k1.cpp: for bipartite graphs (g6 stdin), every MIN FVS T, F=G-T:
//  K1: for every v in F there is a linear forest L in H=G[T,F], deg_L(t)=2 for all t, with deg_L(v)<=1
//  K1z: same with deg_L(v)=0   (expected false)
//  K2: for every pair u,v in F on the same side: L with deg(u)<=1 and deg(v)<=1  (expected false sometimes)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
int n; u32 adj[32]; int T[32],nt; u32 Fm; int cap[32];
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
int degv[32],comp[32]; bool found;
void rec(int i){ if(found)return; if(i==nt){found=true;return;}
  int t=T[i]; int nb[32],k=0; u32 m=adj[t]&Fm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[k++]=a;}
  for(int x=0;x<k&&!found;x++)for(int y=x+1;y<k&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
bool run(){found=false; for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0); return found;}
int main(){ char buf[256]; long long np=0,f1=0,f1z=0,f2=0,inst1=0,inst2=0; int sh1=0,sh2=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0;
    u32 full=(1u<<n)-1; if(acyc(full))continue; int tau=n; vector<u32> fvs;
    // 2-colouring
    int col[32]; for(int i=0;i<n;i++)col[i]=-1; for(int s=0;s<n;s++)if(col[s]<0){col[s]=0; vector<int>q{s}; for(size_t h=0;h<q.size();h++){int a=q[h];u32 m=adj[a];while(m){int b=__builtin_ctz(m);m&=m-1;if(col[b]<0){col[b]=1-col[a];q.push_back(b);}}}}
    for(int k=1;k<n&&fvs.empty();k++){ for(u32 t=(1u<<k)-1;t<=full;){ if(acyc(full&~t))fvs.push_back(t); u32 c=t&-t,r=t+c; t=(((r^t)>>2)/c)|r; } tau=k;}
    for(u32 tm:fvs){ np++; Fm=full&~tm; nt=0; for(int v=0;v<n;v++)if((tm>>v)&1)T[nt++]=v;
      sort(T,T+nt,[&](int a,int b){return __builtin_popcount(adj[a]&Fm)<__builtin_popcount(adj[b]&Fm);});
      for(int v=0;v<n;v++)cap[v]=2;
      for(int v=0;v<n;v++)if((Fm>>v)&1){ inst1++; cap[v]=1; if(!run()){f1++; if(sh1++<5)printf("K1-FAIL %s T=%x v=%d\n",buf,tm,v);} cap[v]=0; if(!run())f1z++; cap[v]=2;}
      for(int u=0;u<n;u++)if((Fm>>u)&1)for(int v=u+1;v<n;v++)if(((Fm>>v)&1)&&col[u]==col[v]){ inst2++; cap[u]=cap[v]=1; if(!run()){f2++; if(sh2++<5)printf("K2-FAIL %s T=%x u=%d v=%d\n",buf,tm,u,v);} cap[u]=cap[v]=2;}
    }}
  printf("pairs=%lld K1 inst=%lld fail=%lld  K1z fail=%lld  K2 inst=%lld fail=%lld\n",np,inst1,f1,f1z,inst2,f2);
}
