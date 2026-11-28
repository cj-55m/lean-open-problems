// konig_red.cpp: REDUCIBILITY test for the pure weighted statement PCAP.
// Instance: sets A_t subset B (t in T), U subset B.  HYP: for all S: 2c(S) <= 2|S| - |S&U| + 1, c(S)=#{t:|A_t - S|<=1}.
// Reduction at (t0; x,y), x,y in A_t0 (commit the path x - t0 - y):
//   x,y notin U : remove t0, merge x,y into z, z in U'      (z keeps one free end)
//   x in U, y notin U : remove t0 and x, put y in U'
//   x,y in U : remove t0, x, y
// REDUCIBLE: some (t0,x,y) gives an instance satisfying HYP again.  If every HYP-instance with T nonempty is REDUCIBLE, PCAP follows by induction on |T|.
// Input: genbg k m graphs (first k = T). arg1 = k.  Options arg2: 0 = all U, 1 = only U = empty
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
bool hyp(const vector<u32>&A,int mB,u32 U){ for(u32 s=0;s<(1u<<mB);s++){int c=0; for(u32 a:A) if(__builtin_popcount(a&~s)<=1)c++; if(2*c>2*__builtin_popcount(s)-__builtin_popcount(s&U)+1)return false;} return true;}
// remove bit position p from mask
static inline u32 delbit(u32 a,int p){ return (a&((1u<<p)-1)) | ((a>>(p+1))<<p); }
int main(int argc,char**argv){ int k=atoi(argv[1]); int onlyEmpty=argc>2?atoi(argv[2]):0; char buf[256]; long long ng=0,ninst=0,nored=0,cnt1=0; int sh=0; long long redcount_hist[4]={0};
  while(fgets(buf,256,stdin)){ int n=buf[0]-63; int mB=n-k; u32 adj[32]; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; vector<u32> A(k); for(int t=0;t<k;t++)A[t]=adj[t]>>k;
    if(!hyp(A,mB,0))continue;
    for(u32 U=0;U<(1u<<mB);U++){ if(onlyEmpty&&U)break; if(!hyp(A,mB,U))continue; ninst++; int nred=0;
      for(int t0=0;t0<k&&!nred;t0++) for(int x=0;x<mB&&!nred;x++) if((A[t0]>>x)&1) for(int y=x+1;y<mB&&!nred;y++) if((A[t0]>>y)&1){
        bool ux=(U>>x)&1, uy=(U>>y)&1; vector<u32> A2; u32 U2; int m2;
        if(!ux&&!uy){ // merge y into x (x plays z), then delete bit y
          for(int t=0;t<k;t++)if(t!=t0){u32 a=A[t]; if((a>>y)&1)a|=1u<<x; A2.push_back(delbit(a,y));} U2=delbit(U|(1u<<x),y); m2=mB-1; }
        else if(ux&&uy){ int hi=y,lo=x; for(int t=0;t<k;t++)if(t!=t0)A2.push_back(delbit(delbit(A[t],hi),lo)); U2=delbit(delbit(U,hi),lo); m2=mB-2; }
        else { int d=ux?x:y, keep=ux?y:x; for(int t=0;t<k;t++)if(t!=t0)A2.push_back(delbit(A[t],d)); U2=delbit(U|(1u<<keep),d); m2=mB-1; }
        if(hyp(A2,m2,U2))nred++; }
      if(!nred){nored++; if(sh++<10)printf("NOT-REDUCIBLE %s U=%x\n",buf,U);} }
  }
  printf("k=%d graphs=%lld HYPinstances=%lld notReducible=%lld\n",k,ng,ninst,nored);
}
