// konig_pure_small.cpp: COMPLETE verification of the pure statement P1 for |T| = k (arg1), using
//   Lemma B (big sets are free): a set with |A_t| >= k+2 can be deleted and re-inserted, so WLOG 2 <= |A_t| <= k+1 for all t.
// An instance is a multiplicity vector mu over the 2^k-1 types (nonempty subsets of T) with sum_{type contains t} mu = |A_t| in [2,k+1].
// HP: for all S subset B with |S| <= k-1: c(S) <= |S|  (larger S are automatic since c <= k).  S is taken up to type-symmetry.
// For HP-instances: require a linear forest with deg(t)=2 for all t, and for each type one with deg(v)<=1 for a vertex v of that type.
// arg2 (optional) = only count instances (no checks).
#include <bits/stdc++.h>
using namespace std;
int k,nty; int mu[64]; int rem[8]; long long total=0,nhp=0,fail=0,checks=0; int countOnly=0;
int mB; int typ[64]; int cap[64],degv[64],comp[64]; bool found; int sizeA[8];
void rec(int t){ if(found)return; if(t==k){found=true;return;}
  for(int a=0;a<mB&&!found;a++) if(((typ[a]>>t)&1)&&degv[a]<cap[a]) for(int b=a+1;b<mB&&!found;b++) if(((typ[b]>>t)&1)&&degv[b]<cap[b]&&comp[a]!=comp[b]){
    int sc[64]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b]; for(int v=0;v<mB;v++)if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(t+1); degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);} }
bool run(){found=false; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;} rec(0); return found;}
int sv[64]; int inS[8];
bool hpgo(int ty,int sz){ // choose s_ty <= mu[ty], total <= k-1
  if(ty>nty){ int c=0; for(int t=0;t<k;t++) if(sizeA[t]-inS[t]<=1)c++; return c<=sz; }
  for(int s=0;s<=mu[ty]&&sz+s<=k-1;s++){ for(int t=0;t<k;t++)if((ty>>t)&1)inS[t]+=s; bool ok=hpgo(ty+1,sz+s); for(int t=0;t<k;t++)if((ty>>t)&1)inS[t]-=s; if(!ok)return false; }
  return true; }
void leaf(){ total++; if(countOnly)return; for(int t=0;t<k;t++){sizeA[t]=k+1-rem[t]; if(sizeA[t]<2)return; inS[t]=0;}
  if(!hpgo(1,0))return; nhp++; mB=0; for(int ty=1;ty<=nty;ty++)for(int j=0;j<mu[ty];j++)typ[mB++]=ty;
  for(int v=0;v<mB;v++)cap[v]=2; checks++; if(!run()){fail++; printf("P-FAIL mu:"); for(int ty=1;ty<=nty;ty++)printf(" %d",mu[ty]); printf("\n"); return;}
  int last=-1; for(int v=0;v<mB;v++) if(typ[v]!=last){ last=typ[v]; checks++; cap[v]=1; if(!run()){fail++; printf("P1-FAIL type=%d mu:",typ[v]); for(int ty=1;ty<=nty;ty++)printf(" %d",mu[ty]); printf("\n");} cap[v]=2; } }
void gen(int ty){ if(ty>nty){leaf();return;}
  int mx=99; for(int t=0;t<k;t++)if((ty>>t)&1)mx=min(mx,rem[t]);
  for(int s=0;s<=mx;s++){ mu[ty]=s; for(int t=0;t<k;t++)if((ty>>t)&1)rem[t]-=s; gen(ty+1); for(int t=0;t<k;t++)if((ty>>t)&1)rem[t]+=s; } mu[ty]=0; }
int main(int argc,char**argv){ k=atoi(argv[1]); countOnly=argc>2; nty=(1<<k)-1; for(int t=0;t<k;t++)rem[t]=k+1; gen(1);
  printf("k=%d instances(all |A_t|<=k+1)=%lld HP-instances=%lld checks=%lld failures=%lld\n",k,total,nhp,checks,fail); }
