// konig_pure_k3.cpp: COMPLETE verification of the pure statement P1 for |T| = k <= 3 (arg1 = k).
// By the capping lemma (lemmas/konig_pure_form.md, Lemma C) it suffices to check all instances in which every type
// (= nonempty subset of T) has multiplicity 0..k+1.  For each such instance: if HP holds (c(S) <= |S| for all S; only |S| <= k-1 matters,
// we check all S with |S| <= k for safety), then for every v in B (one representative per type) there must be a linear forest
// with deg(t) = 2 for all t and deg(v) <= 1.
#include <bits/stdc++.h>
using namespace std;
int k,ntypes,mB; vector<int> typ; // type mask of each B vertex
int cap[64],degv[64],comp[64]; bool found;
void rec(int t){ if(found)return; if(t==k){found=true;return;}
  for(int a=0;a<mB&&!found;a++) if(((typ[a]>>t)&1)&&degv[a]<cap[a]) for(int b=a+1;b<mB&&!found;b++) if(((typ[b]>>t)&1)&&degv[b]<cap[b]&&comp[a]!=comp[b]){
    int sc[64]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b]; for(int v=0;v<mB;v++)if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(t+1); degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);} }
bool run(){found=false; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;} rec(0); return found;}
bool hp(){ // all S with |S|<=k
  vector<int> idx; function<bool(int,int)> go=[&](int start,int sz)->bool{
    int c=0; for(int t=0;t<k;t++){int out=0; for(int b=0;b<mB;b++) if((typ[b]>>t)&1){bool in=false; for(int x:idx)if(x==b)in=true; if(!in)out++;} if(out<=1)c++;}
    if(c>sz)return false; if(sz==k)return true;
    for(int b=start;b<mB;b++){idx.push_back(b); bool ok=go(b+1,sz+1); idx.pop_back(); if(!ok)return false;} return true;};
  return go(0,0);}
int main(int argc,char**argv){ k=atoi(argv[1]); ntypes=(1<<k)-1; int capm=k+1; long long total=0,nhp=0,fail=0,inst=0;
  vector<int> mu(ntypes,0);
  while(true){ total++; typ.clear(); for(int i=0;i<ntypes;i++)for(int j=0;j<mu[i];j++)typ.push_back(i+1); mB=typ.size();
    if(hp()){ nhp++; for(int v=0;v<mB;v++)cap[v]=2; inst++; if(!run()){fail++; printf("P-FAIL mu:"); for(int x:mu)printf(" %d",x); printf("\n");}
      else { int last=-1; for(int v=0;v<mB;v++) if(typ[v]!=last){ last=typ[v]; inst++; cap[v]=1; if(!run()){fail++; printf("P1-FAIL type=%d mu:",typ[v]); for(int x:mu)printf(" %d",x); printf("\n");} cap[v]=2; } } }
    int i=0; while(i<ntypes){ if(++mu[i]<=capm)break; mu[i]=0; i++; } if(i==ntypes)break; }
  printf("k=%d multiplicity vectors=%lld HP-instances=%lld checks=%lld failures=%lld\n",k,total,nhp,inst,fail);
}
