// konig_pcap.cpp: PURE weighted statement PCAP. Input bipartite graphs from genbg k m (first k = T, last m = B), arg1=k.
//  c(S) = #{t : |N(t)-S| <= 1}.   HYP(U): for all S subset B: 2c(S) <= 2|S| - |S&U| + 1.
//  FEAS(U): linear forest with deg(t)=2 (all t), deg(u)<=1 (u in U).   PCAP: HYP(U) => FEAS(U), all U subset B.
//  Also the robust-matching form RM (should coincide with HYP(empty)): checked on the fly for k<=4 by brute force (arg2=1).
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n,k,mB; u32 adj[32]; int degv[32],comp[32]; vector<char> feas;
void rec(int i){ if(i==k){u32 ni=0; for(int v=k;v<n;v++)if(degv[v]<=1)ni|=1u<<(v-k); feas[ni]=1; return;}
  int nb[32],c=0; u32 m=adj[i]; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<2)nb[c++]=a;}
  for(int x=0;x<c;x++)for(int y=x+1;y<c;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[i]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
bool pm(u32 *a){ // T-perfect matching in graph with T-adjacency a[] (bits over B index)
  int match[32]; for(int i=0;i<mB;i++)match[i]=-1;
  function<bool(int,u32&)> aug=[&](int t,u32&seen){u32 m=a[t]&~seen; while(m){int b=__builtin_ctz(m);m&=m-1;seen|=1u<<b; if(match[b]<0){match[b]=t;return true;} if(aug(match[b],seen)){match[b]=t;return true;}} return false;};
  for(int t=0;t<k;t++){u32 seen=0; if(!aug(t,seen))return false;} return true;}
int main(int argc,char**argv){ k=atoi(argv[1]); int rm=argc>2; char buf[256]; long long ng=0,nh0=0,nhU=0,fail=0,rmMismatch=0; int sh=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; mB=n-k; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++;
    vector<int> cS(1u<<mB); bool h0=true; u32 nbB[32]; for(int t=0;t<k;t++)nbB[t]=adj[t]>>k;
    for(u32 s=0;s<(1u<<mB);s++){int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(nbB[t]&~s)<=1)c++; cS[s]=c; if(c>__builtin_popcount(s))h0=false;}
    if(rm){ // robust matching: every deletion of one edge per t leaves a T-perfect matching
      bool r=true; int idx[8]={0}; int d[8]; int lst[8][16]; for(int t=0;t<k;t++){d[t]=0;u32 m=nbB[t];while(m){lst[t][d[t]++]=__builtin_ctz(m);m&=m-1;}}
      while(r){ u32 a[8]; for(int t=0;t<k;t++)a[t]=nbB[t]&~(1u<<lst[t][idx[t]]); if(!pm(a)){r=false;break;} int t=0; while(t<k){ if(++idx[t]<d[t])break; idx[t]=0;t++;} if(t==k)break; }
      if(r!=h0)rmMismatch++; }
    if(!h0)continue; nh0++;
    feas.assign(1u<<mB,0); for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0);
    for(int v=0;v<mB;v++) for(u32 s=(1u<<mB)-1;;s--){ if(feas[s]&&((s>>v)&1))feas[s&~(1u<<v)]=1; if(s==0)break;}
    for(u32 U=0;U<(1u<<mB);U++){ bool hyp=true; for(u32 s=0;s<(1u<<mB);s++) if(2*cS[s]>2*__builtin_popcount(s)-__builtin_popcount(s&U)+1){hyp=false;break;}
      if(hyp){nhU++; if(!feas[U]){fail++; if(sh++<6)printf("PCAP-FAIL %s U=%x\n",buf,U);} } }
  }
  printf("k=%d m=%d graphs=%lld hyp0=%lld hypU=%lld PCAPfail=%lld RMmismatch=%lld\n",k,mB,ng,nh0,nhU,fail,rmMismatch);
}
