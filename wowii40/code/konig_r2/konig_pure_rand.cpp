// konig_pure_rand.cpp: random edge-minimal instances of the pure hypothesis HP (c(S) <= |S| for all S), test P1 (path system, every v with deg<=1).
// args: k m trials seed density_percent
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int k,mB; u32 A[32]; int cap[32],degv[32],comp[64]; bool found; long long nodes;
bool hp(){ for(u32 s=0;s<(1u<<mB);s++){int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~s)<=1)c++; if(c>__builtin_popcount(s))return false;} return true;}
int ord[32];
void rec(int i){ if(found)return; if(i==k){found=true;return;}
  int bi=i,bk=99; for(int j=i;j<k;j++){int c=0;u32 m=A[ord[j]];while(m){int a=__builtin_ctz(m);m&=m-1;if(degv[a]<cap[a])c++;} if(c<bk){bk=c;bi=j;}}
  if(bk<2)return; swap(ord[i],ord[bi]); int t=ord[i];
  int nb[32],c=0; u32 m=A[t]; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[c++]=a;}
  for(int x=0;x<c&&!found;x++)for(int y=x+1;y<c&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b];
    for(int v=0;v<mB;v++) if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);}
  swap(ord[i],ord[bi]); }
bool run(){found=false; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;} for(int i=0;i<k;i++)ord[i]=i; rec(0); return found;}
int main(int argc,char**argv){ k=atoi(argv[1]); mB=atoi(argv[2]); long long trials=atoll(argv[3]); mt19937 rng(atoi(argv[4])); int dens=atoi(argv[5]);
  long long made=0,f0=0,f1=0; map<int,long long> edgeHist;
  for(long long it=0;it<trials;it++){ for(int t=0;t<k;t++){A[t]=0; for(int b=0;b<mB;b++) if((int)(rng()%100)<dens)A[t]|=1u<<b;}
    if(!hp())continue; vector<pair<int,int>> es; for(int t=0;t<k;t++)for(int b=0;b<mB;b++)if((A[t]>>b)&1)es.push_back({t,b}); shuffle(es.begin(),es.end(),rng);
    for(auto&e:es){A[e.first]^=1u<<e.second; if(!hp())A[e.first]^=1u<<e.second;}
    made++; int ne=0; for(int t=0;t<k;t++)ne+=__builtin_popcount(A[t]); edgeHist[ne]++;
    for(int v=0;v<mB;v++)cap[v]=2; if(!run()){f0++; printf("P-FAIL sets:"); for(int t=0;t<k;t++)printf(" %x",A[t]); printf("\n"); continue;}
    for(int v=0;v<mB;v++){cap[v]=1; if(!run()){f1++; printf("P1-FAIL v=%d sets:",v); for(int t=0;t<k;t++)printf(" %x",A[t]); printf("\n");} cap[v]=2;} }
  printf("k=%d m=%d edge-minimal HP instances=%lld P-fail=%lld P1-fail=%lld edges:",k,mB,made,f0,f1); for(auto&e:edgeHist)printf(" %d:%lld",e.first,e.second); printf("\n");
}
