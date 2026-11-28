// konig_pure_k5.cpp: COMPLETE verification of the pure statement P1 for |T| = k (arg1; intended k = 5; also re-checks k <= 4).
// Reductions used (proved in lemmas/konig_pure_form.md), all relying on P1 for k-1:
//   Lemma B (big sets are free): WLOG 2 <= |A_t| <= k+1.      Lemma A (two private vertices): WLOG every singleton type has multiplicity <= 1.
// Instances = multiplicity vectors mu over the 2^k-1 types.
// HP test (Lemma H): HP <=> for every nonempty T': |A(T')| - nu(T') >= |T'|, nu(T') = max number of pairwise disjoint traces type&T'.
// For each HP instance: find a linear forest (deg(t)=2 all t); every type must have a vertex with degree <= 1 in SOME solution.
// args: k J jobid   (work split: leaves under the j-th partial assignment of the first SPLIT types with j % J == jobid)
#include <bits/stdc++.h>
using namespace std;
int k,nty; int mu[64]; int rem[8]; long long total=0,nhp=0,fail=0,checks=0; int J=1,jobid=0; long long splitctr=0; const int SPLIT=10;
int mB; int typ[64]; int cap[64],degv[64],comp[64]; bool found; int sizeA[8];
int ordT[8];
void rec(int i){ if(found)return; if(i==k){found=true;return;} int t=ordT[i];
  for(int a=0;a<mB&&!found;a++) if(((typ[a]>>t)&1)&&degv[a]<cap[a]) for(int b=a+1;b<mB&&!found;b++) if(((typ[b]>>t)&1)&&degv[b]<cap[b]&&comp[a]!=comp[b]){
    int sc[64]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b]; for(int v=0;v<mB;v++)if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(i+1); if(found)return; degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);} }
bool run(){found=false; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;} rec(0); return found;}   // on success degv holds the solution degrees
unsigned availTr; int memo[64];
int nu(int R){ if(R==0)return 0; if(memo[R]>=0)return memo[R]; int e=R&-R; int best=nu(R^e);
  for(int s=R;s;s=(s-1)&R) if((s&e)&&((availTr>>s)&1)){int v=1+nu(R^s); if(v>best)best=v;} return memo[R]=best; }
bool hp(){ for(int Tp=1;Tp<=nty;Tp++){ int sz=0; availTr=0; for(int ty=1;ty<=nty;ty++) if(mu[ty]&&(ty&Tp)){sz+=mu[ty]; availTr|=1u<<(ty&Tp);}
    for(int r=0;r<=nty;r++)memo[r]=-1; if(sz-nu(Tp)<__builtin_popcount(Tp))return false; } return true; }
void leaf(){ for(int t=0;t<k;t++){sizeA[t]=k+1-rem[t]; if(sizeA[t]<2)return;} total++;
  if(!hp())return; nhp++; mB=0; for(int ty=1;ty<=nty;ty++)for(int j=0;j<mu[ty];j++)typ[mB++]=ty;
  for(int i=0;i<k;i++)ordT[i]=i; sort(ordT,ordT+k,[&](int a,int b){return sizeA[a]<sizeA[b];});
  for(int v=0;v<mB;v++)cap[v]=2; checks++; if(!run()){fail++; printf("P-FAIL mu:"); for(int ty=1;ty<=nty;ty++)printf(" %d",mu[ty]); printf("\n"); return;}
  bool okty[64]; for(int ty=1;ty<=nty;ty++)okty[ty]=false; for(int v=0;v<mB;v++) if(degv[v]<=1)okty[typ[v]]=true;
  int last=-1; for(int v=0;v<mB;v++) if(typ[v]!=last){ last=typ[v]; if(okty[last])continue; checks++; cap[v]=1; if(!run()){fail++; printf("P1-FAIL type=%d mu:",typ[v]); for(int ty=1;ty<=nty;ty++)printf(" %d",mu[ty]); printf("\n");} cap[v]=2; } }
void gen(int ty){ if(ty>nty){leaf();return;}
  if(ty==SPLIT+1 && nty>SPLIT){ if((splitctr++)%J!=jobid)return; }
  int mx=99; for(int t=0;t<k;t++)if((ty>>t)&1)mx=min(mx,rem[t]); if(getenv("CAP1")&&__builtin_popcount(ty)==1)mx=min(mx,1);
  for(int s=0;s<=mx;s++){ mu[ty]=s; for(int t=0;t<k;t++)if((ty>>t)&1)rem[t]-=s; gen(ty+1); for(int t=0;t<k;t++)if((ty>>t)&1)rem[t]+=s; } mu[ty]=0; }
int main(int argc,char**argv){ k=atoi(argv[1]); if(argc>3){J=atoi(argv[2]);jobid=atoi(argv[3]);} nty=(1<<k)-1; for(int t=0;t<k;t++)rem[t]=k+1; gen(1);
  printf("k=%d job=%d/%d instances=%lld HP-instances=%lld checks=%lld failures=%lld\n",k,jobid,J,total,nhp,checks,fail); }
