// termseg.cpp: for star-systems (n, n-1 labels) and v with G(v) empty ("bad"): 
//  is there a tight K subset B-v (2<=|K|) and a rainbow Ham path from v whose LAST |K| vertices are exactly K, using exactly the labels T_K inside K?
//  variants: (a) some tight K; (b) some inclusion-maximal tight K avoiding v; (c) every inclusion-maximal tight K avoiding v.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; bool tight[1<<10]; int TK[1<<10];
long long cstar=0,bad=0,fa=0,fb=0,fc=0; int shown=0;
// path from v covering B-K with labels outside TK[K], then enters K: exists label s not in TK, end e, with A_s meets K -> then inside K any ham path from port using TK (exists by P1 in K; we just verify by search)
bool pathK(int v,u32 K){ u32 full=(1u<<n)-1; u32 O=full&~K; int tk=TK[K]; static unsigned char seen[1<<8][8][1<<7]; memset(seen,0,sizeof(seen));
  vector<array<int,3>> st; st.push_back({1<<v,v,0}); seen[1<<v][v][0]=1;
  while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(int)full) return true;
    bool inK=(K>>e)&1; bool outdone=((vis&O)==O);
    for(int t=0;t<k;t++) if(!((us>>t)&1)&&((A[t]>>e)&1)){ bool tin=(tk>>t)&1; 
      u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1; bool bK=(K>>b)&1;
        if(inK){ if(!bK||!tin)continue; } else { if(tin)continue; if(bK&&!outdone)continue; }
        int nv=vis|(1<<b),nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } }
  return false; }
void process(){ u32 full=(1u<<n)-1;
  for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); tight[J]=false; TK[J]=0; if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2){c++;TK[J]|=1<<t;} if(c<s-1) return; tight[J]=(c==s-1); }
  cstar++;
  for(int v=0;v<n;v++){ u32 R=full&~(1u<<v); bool good=false;
    for(int t=0;t<k&&!good;t++) if((A[t]>>v)&1){ bool ok=true; for(u32 J=R;J;J=(J-1)&R) if(tight[J]&&__builtin_popcount(A[t]&J)>=2){ok=false;break;} if(ok)good=true; }
    if(good)continue; bad++; bool a=false,b=false,c=true;
    for(u32 K=R;K;K=(K-1)&R) if(tight[K]){ bool mx=true; u32 rest=R&~K; for(u32 X=rest;X&&mx;X=(X-1)&rest) if(tight[K|X])mx=false;
      bool p=pathK(v,K); if(p)a=true; if(mx){ if(p)b=true; else c=false; } }
    if(!a)fa++; if(!b)fb++; if(!c)fc++;
    if(!b&&shown++<12){printf("TS-FAIL(maximal) n=%d v=%d any=%d:",n,v,(int)a); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");} } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d star=%lld bad (system,v)=%lld | no tight terminal segment at all=%lld | none among maximal=%lld | not all maximal work=%lld\n",n,cstar,bad,fa,fb,fc); }
