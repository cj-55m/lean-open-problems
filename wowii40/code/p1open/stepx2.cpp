// stepx2.cpp: Step-X-prime test (delete at the w end). Hyp(v,w): star, and f(K)>=|K| for every K (|K|>=2) with w in K, v not in K.
// Step-X: (n>=3) there are t containing v and u in A_t-{v,w} such that for every K subset B-v, |K|>=2, with |A_t & K|>=2:
//    w notin K => f(K)>=|K| ;  w in K, u notin K => f(K)>=|K|+1.      (then (B-v,T-t) satisfies Hyp(u,w))
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; int f[1<<10];
long long cstar=0,hyp=0,fail=0; int shown=0;
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=0;J<=full;J++){ int s=__builtin_popcount(J); int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; f[J]=c; if(s>=2&&c<s-1) return; }
  cstar++;
  for(int v=0;v<n;v++)for(int w=0;w<n;w++) if(v!=w){ bool h=true; for(u32 K=1;K<=full&&h;K++) if(__builtin_popcount(K)>=2&&((K>>w)&1)&&!((K>>v)&1)&&f[K]<__builtin_popcount(K)) h=false;
    if(!h)continue; hyp++; bool ok=false; u32 R=full&~(1u<<v);
    R=full&~(1u<<w);
    if(n==2){ok=true;}
    for(int t=0;t<k&&!ok;t++) if((A[t]>>w)&1){ u32 cand=A[t]&~(1u<<v)&~(1u<<w); while(cand&&!ok){int u=__builtin_ctz(cand); cand&=cand-1; bool good=true;
        for(u32 K=R;K&&good;K=(K-1)&R){ int s=__builtin_popcount(K); if(s<2||__builtin_popcount(A[t]&K)<2)continue;
          bool hu=(K>>u)&1, hv=(K>>v)&1; int need = (!hu)? s : (hv? s : s+1); if(f[K]<need)good=false; }
        if(good)ok=true; } }
    if(!ok){fail++; if(shown++<15){printf("STEPX-FAIL n=%d v=%d w=%d:",n,v,w); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}} } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld Hyp(v,w) instances=%lld Step-X failures=%lld\n",n,cstar,hyp,fail); }
