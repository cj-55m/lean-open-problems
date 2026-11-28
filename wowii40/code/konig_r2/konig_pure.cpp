// konig_pure.cpp: PURE (F-free) statement test. Input: bipartite graphs from genbg k m (first k vertices = T, last m = B), arg1 = k.
//  HYP_P : for every S subset B: #{t in T : |N(t)-S| <= 1} <= |S|          (F-independent swaps only)
//  HYP_P1(v): additionally the weighted form for U={v}: #{t: |N(t)-S|<=1} <= |S| - [v in S]/2 + 1/2  (same thing for single v; kept for clarity)
//  CONCL : path system: linear forest with deg(t)=2 for all t ;  CONCL1(v): and deg(v)<=1
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n,k; u32 adj[32]; int cap[32]; int degv[32],comp[32]; bool found;
void rec(int i){ if(found)return; if(i==k){found=true;return;}
  int nb[32],c=0; u32 m=adj[i]; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[c++]=a;}
  for(int x=0;x<c&&!found;x++)for(int y=x+1;y<c&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[i]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
bool run(){found=false; for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0); return found;}
int main(int argc,char**argv){ k=atoi(argv[1]); char buf[256]; long long ng=0,nh=0,f0=0,f1=0; int sh=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; int mB=n-k; bool hyp=true;
    for(u32 s=0;s<(1u<<mB)&&hyp;s++){ u32 S=s<<k; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(adj[t]&~S)<=1)c++; if(c>__builtin_popcount(S))hyp=false; }
    if(!hyp)continue; nh++;
    for(int v=0;v<n;v++)cap[v]=2;
    if(!run()){f0++; if(sh++<6)printf("PURE-K0-FAIL %s\n",buf); continue;}
    for(int v=k;v<n;v++){cap[v]=1; if(!run()){f1++; if(sh++<6)printf("PURE-K1-FAIL %s v=%d\n",buf,v);} cap[v]=2;}
  }
  printf("k=%d m=%d graphs=%lld hypP=%lld K0fail=%lld K1fail(instances)=%lld\n",k,n-k,ng,nh,f0,f1);
}
