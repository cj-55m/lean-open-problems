// test_sb.cpp (R3): brute-force test of Lemma SB (size bound for element-minimal HP families) on genbg k m families.
//  d(P) = 2|P| - |A(P)|, e(P) = |P| - nu(P), P tight iff |A(P)| - nu(P) = |P|.  Checks (for every HP family):
//   (a) d(P) <= e(P) for all P; (b) e monotone; (c) S tight (c(S)=|S|) => T_S tight in packing form and S subset A(T_S);
//   (d) if every b lies in a tight S:  B = A(W*), W* = union of tight P;  d(W*) >= max d(P) over tight P;  |B| <= 2|W*| - max d(P) <= 2k.
//   (e) statistics: element-minimal families with |B| = 2k / 2k-1 and whether some set has two private elements.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int main(int argc,char**argv){ int k=atoi(argv[1]); char buf[256]; ll ng=0,nh=0,nem=0,bad=0,eq2k=0,eq2k_twopriv=0,eq2k1=0,eq2k1_nopriv2=0; int n=0,mB=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; u32 adj[32]; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; mB=n-k; u32 A[8]; for(int t=0;t<k;t++)A[t]=adj[t]>>k; bool hyp=true; u32 un=0; vector<u32> tightS;
    for(u32 S=0;S<(1u<<mB);S++){int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~S)<=1)c++; if(c>__builtin_popcount(S))hyp=false; if(c==(int)__builtin_popcount(S)&&S){un|=S;tightS.push_back(S);} }
    if(!hyp)continue; nh++;
    int NP=1<<k; vector<int> aP(NP),nuP(NP),dP(NP),eP(NP); vector<u32> AP(NP,0); vector<char> tP(NP,0);
    for(int P=1;P<NP;P++){ u32 U=0; for(int t=0;t<k;t++)if((P>>t)&1)U|=A[t]; AP[P]=U; aP[P]=__builtin_popcount(U); int best=0;
      for(u32 X=U;;X=(X-1)&U){ bool ok=true; for(int t=0;t<k&&ok;t++)if(((P>>t)&1)&&__builtin_popcount(A[t]&X)>1)ok=false; if(ok)best=max(best,(int)__builtin_popcount(X)); if(!X)break; }
      nuP[P]=best; dP[P]=2*__builtin_popcount(P)-aP[P]; eP[P]=__builtin_popcount(P)-best; tP[P]=(aP[P]-best==(int)__builtin_popcount(P));
      if(dP[P]>eP[P]){bad++;printf("BAD(a) %s\n",buf);} }
    for(int P=1;P<NP;P++)for(int Q=(P-1)&P;Q;Q=(Q-1)&P) if(eP[Q]>eP[P]){bad++;printf("BAD(b) %s\n",buf);}
    for(u32 S:tightS){ int P=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~S)<=1)P|=1<<t; if(!tP[P]||(S&~AP[P])){bad++;printf("BAD(c) %s\n",buf);} }
    if(un==(1u<<mB)-1){ nem++; int W=0,mx=0; for(int P=1;P<NP;P++)if(tP[P]){W|=P; mx=max(mx,dP[P]);}
      if(AP[W]!=(1u<<mB)-1||dP[W]<mx||mB>2*(int)__builtin_popcount(W)-mx||mB>2*k){bad++;printf("BAD(d) %s\n",buf);}
      bool two=false; for(int t=0;t<k;t++){u32 o=0; for(int s=0;s<k;s++)if(s!=t)o|=A[s]; if(__builtin_popcount(A[t]&~o)>=2)two=true;}
      if(mB==2*k){eq2k++; if(two)eq2k_twopriv++;} if(mB==2*k-1){eq2k1++; if(!two)eq2k1_nopriv2++;} } }
  printf("k=%d m=%d graphs=%lld HP=%lld element-minimal=%lld violations=%lld | |B|=2k: %lld (with a 2-private set: %lld) | |B|=2k-1: %lld (no 2-private set: %lld)\n",k,mB,ng,nh,nem,bad,eq2k,eq2k_twopriv,eq2k1,eq2k1_nopriv2); }
