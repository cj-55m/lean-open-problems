// peel.cpp (R3): one-step peeling test for P1.  PEEL(v): there is t with v in A_t such that the family (A_s - v)_{s != t} on B - v satisfies HP
// (then P1 for the smaller family, prescribed u in A_t - v, plus the path v - t - u gives P1 for v).  Equivalent: some t containing v is counted in
// EVERY tight set S' containing v.  DEL(v): the family with v deleted satisfies HP (v in no tight set).  Input genbg k m.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int main(int argc,char**argv){ int k=atoi(argv[1]); char buf[256]; ll ng=0,nh=0,inst=0,del=0,peel=0,bad=0; int shown=0,n=0,mB=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; u32 adj[32]; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; mB=n-k; u32 A[8]; for(int t=0;t<k;t++)A[t]=adj[t]>>k; bool hyp=true; vector<pair<u32,int>> tight;
    for(u32 S=0;S<(1u<<mB);S++){int c=0,P=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~S)<=1){c++;P|=1<<t;} if(c>(int)__builtin_popcount(S))hyp=false; if(S&&c==(int)__builtin_popcount(S))tight.push_back({S,P}); }
    if(!hyp)continue; nh++;
    for(int v=0;v<mB;v++){ inst++; int common=(1<<k)-1; bool any=false; for(auto&q:tight) if((q.first>>v)&1){any=true; common&=q.second;}
      if(!any){del++;continue;} int cv=0; for(int t=0;t<k;t++) if((A[t]>>v)&1)cv|=1<<t;
      if(common&cv)peel++; else { bad++; if(shown++<12){ printf("PEEL-FAIL %s v=%d sets:",buf,v); for(int t=0;t<k;t++){printf(" {");for(int b=0;b<mB;b++)if((A[t]>>b)&1)printf("%d",b);printf("}");} printf("\n"); } } } }
  printf("k=%d m=%d graphs=%lld HP=%lld (family,v)=%lld  DEL=%lld PEEL=%lld NEITHER=%lld\n",k,mB,ng,nh,inst,del,peel,bad); }
