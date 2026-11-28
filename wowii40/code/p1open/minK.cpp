// minK.cpp: star-systems (n, n-1 labels), v contained in a proper tight set. K = inclusion-minimal tight set containing v (K != B).
// Outer system O'(K,v): points (B-K)+k*, labels t notin T_K, with k* in the label iff A_t meets K in a point != v.
//  (i)  is O' a star-system?   (ii) does O' have a rainbow Ham path from k* ?   counted: for SOME minimal K / for EVERY minimal K.
// Also the same for "bad" v only (G(v) empty).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; bool tight[1<<10]; int TK[1<<10];
long long cstar=0,cnt=0,someStar=0,allStar=0,someHam=0,allHam=0, bcnt=0,bsomeStar=0,bsomeHam=0,ballHam=0; int shown=0;
bool hamFrom(int m,int kk,const u32*L,int s){ static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
  vector<array<int,3>> st; st.push_back({1<<s,s,0}); seen[1<<s][s][0]=1;
  while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<m)-1) return true;
    for(int t=0;t<kk;t++) if(!((us>>t)&1)&&((L[t]>>e)&1)){ u32 x=L[t]&~vis; while(x){int b=__builtin_ctz(x); x&=x-1; int nv=vis|(1<<b),nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } }
  return false; }
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); tight[J]=false; TK[J]=0; if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2){c++;TK[J]|=1<<t;} if(c<s-1) return; tight[J]=(c==s-1); }
  cstar++;
  for(int v=0;v<n;v++){ u32 R=full&~(1u<<v); bool good=false;
    for(int t=0;t<k&&!good;t++) if((A[t]>>v)&1){ bool ok=true; for(u32 J=R;J;J=(J-1)&R) if(tight[J]&&__builtin_popcount(A[t]&J)>=2){ok=false;break;} if(ok)good=true; }
    bool any=false,sS=false,aS=true,sH=false,aH=true;
    for(u32 K=1;K<full;K++) if(tight[K]&&((K>>v)&1)){ bool mn=true; for(u32 X=(K-1)&K;X&&mn;X=(X-1)&K) if(tight[X]&&((X>>v)&1))mn=false; if(!mn)continue; any=true;
      // build outer system: points = B-K (reindexed) + k* (index m-1)
      int idx[10],m=0; for(int b=0;b<n;b++) if(!((K>>b)&1)) idx[b]=m++; int ks=m++; u32 L[16]; int kk=0;
      for(int t=0;t<k;t++) if(!((TK[K]>>t)&1)){ u32 x=0; for(int b=0;b<n;b++) if((A[t]>>b)&1){ if((K>>b)&1){ if(b!=v) x|=1u<<ks; } else x|=1u<<idx[b]; } L[kk++]=x; }
      bool st=true; for(u32 J=1;J<(1u<<m)&&st;J++){int s=__builtin_popcount(J); if(s<2)continue; int c=0; for(int t=0;t<kk;t++) if(__builtin_popcount(L[t]&J)>=2)c++; if(c<s-1)st=false;}
      bool hm=hamFrom(m,kk,L,ks);
      if(st)sS=true; else aS=false; if(hm)sH=true; else aH=false; }
    if(!any)continue; cnt++; someStar+=sS; allStar+=aS; someHam+=sH; allHam+=aH;
    if(!good){ bcnt++; bsomeStar+=sS; bsomeHam+=sH; ballHam+=aH; if(!sH&&shown++<10){printf("BAD v, no minimal K with outer Ham path: n=%d v=%d:",n,v); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");} } } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld | (sys,v) with v in a proper tight set: %lld ; outer star for some min K: %lld, for all: %lld ; outer Ham path from k* for some min K: %lld, for all: %lld\n   bad v among them: %lld ; some-star %lld ; some-Ham %lld ; all-Ham %lld\n",n,cstar,cnt,someStar,allStar,someHam,allHam,bcnt,bsomeStar,bsomeHam,ballHam); }
