// konig_step3.cpp: "3-trick" induction step test. HP family (A_t). STEP3: exists t0 and a 3-subset U of A_t0 such that the family T - t0 with U
// satisfies the PCAP hypothesis (2c(S) <= 2|S| - |S&U| + 1 for all S). Then a path system for T - t0 with U non-interior extends to t0
// (two of the three vertices lie in different components).  Also STEP2: |A_t0| = 2 handled by contraction (not tested here).
// Reports HP families with no t0 admitting STEP3 (among those where every |A_t| >= 3) and with no t0 at all.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int k,mB;
bool hyp(const vector<u32>&A,u32 U){ for(u32 s=0;s<(1u<<mB);s++){int c=0; for(u32 a:A) if(__builtin_popcount(a&~s)<=1)c++; if(2*c>2*__builtin_popcount(s)-__builtin_popcount(s&U)+1)return false;} return true;}
int main(int argc,char**argv){ k=atoi(argv[1]); char buf[256]; long long ng=0,nh=0,noStep=0,noStepAll3=0,all3=0,has2=0; int sh=0;
  while(fgets(buf,256,stdin)){ int n=buf[0]-63; mB=n-k; u32 adj[32]; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; vector<u32> A(k); for(int t=0;t<k;t++)A[t]=adj[t]>>k; if(!hyp(A,0))continue; nh++;
    bool deg2=false; for(int t=0;t<k;t++)if(__builtin_popcount(A[t])==2)deg2=true; if(deg2)has2++; else all3++;
    bool ok=false; for(int t0=0;t0<k&&!ok;t0++){ vector<u32> A2; for(int t=0;t<k;t++)if(t!=t0)A2.push_back(A[t]);
      for(int x=0;x<mB&&!ok;x++)if((A[t0]>>x)&1)for(int y=x+1;y<mB&&!ok;y++)if((A[t0]>>y)&1)for(int z=y+1;z<mB&&!ok;z++)if((A[t0]>>z)&1) if(hyp(A2,(1u<<x)|(1u<<y)|(1u<<z)))ok=true; }
    if(!ok){noStep++; if(!deg2){noStepAll3++; if(sh++<6)printf("NO-STEP3 (all |A_t|>=3) %s\n",buf);} }
  }
  printf("k=%d m=%d graphs=%lld HP=%lld | with a 2-set=%lld all>=3: %lld | noSTEP3=%lld of which all>=3: %lld\n",k,mB,ng,nh,has2,all3,noStep,noStepAll3);
}
