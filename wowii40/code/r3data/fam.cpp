// fam.cpp (R3): pure families (A_t subset of B, |B| = m <= 20, |T| = k <= 16), HP test, P1 test, solution counting, simulated annealing.
//  fam eval            : stdin lines "k m a_0 ... a_{k-1}" (hex masks) -> HP?, #edges, edge-minimal?, P / P1 result, min_v #solutions (capped)
//  fam sa k m iters seed [dens%] : walk on EDGE-MINIMAL HP families (add a random edge, re-minimalise in random order);
//                        energy = min_v #path systems with deg(v)<=1 (cap 3000) + small tie-breaker. Any energy-0 family is printed as P1-FAIL.
//  fam rand k m trials seed dens% : independent random edge-minimal HP families, P1 test (like konig_pure_rand but with solution statistics)
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int k,mB; u32 A[16];
bool hp(){ u32 full=1u<<mB; for(u32 s=0;s<full;s++){int c=0,ps=__builtin_popcount(s); for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~s)<=1){ if(++c>ps)return false; } } return true;}
int cap[32],degv[32],comp[32],ord[16]; ll cntS,capS;
void rec(int i){ if(cntS>=capS)return; if(i==k){cntS++;return;}
  int bi=i,bk=99; for(int j=i;j<k;j++){int c=0;u32 m=A[ord[j]];while(m){int a=__builtin_ctz(m);m&=m-1;if(degv[a]<cap[a])c++;} if(c<bk){bk=c;bi=j;}}
  if(bk<2)return; swap(ord[i],ord[bi]); int t=ord[i];
  int nb[32],c=0; u32 m=A[t]; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[c++]=a;}
  for(int x=0;x<c&&cntS<capS;x++)for(int y=x+1;y<c&&cntS<capS;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b];
    for(int v=0;v<mB;v++) if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);}
  swap(ord[i],ord[bi]); }
ll countsol(int v,ll cp){ cntS=0;capS=cp; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;cap[i]=2;} if(v>=0)cap[v]=1; for(int i=0;i<k;i++)ord[i]=i; rec(0); return cntS; }
void pr(const char*tag){ printf("%s k=%d m=%d sets:",tag,k,mB); for(int t=0;t<k;t++)printf(" %x",A[t]); printf("\n"); fflush(stdout); }
mt19937 rng;
void minimalise(){ vector<pair<int,int>> es; for(int t=0;t<k;t++)for(int b=0;b<mB;b++)if((A[t]>>b)&1)es.push_back({t,b}); shuffle(es.begin(),es.end(),rng);
  for(auto&e:es){ if(__builtin_popcount(A[e.first])<=2)continue; A[e.first]^=1u<<e.second; if(!hp())A[e.first]^=1u<<e.second; } }
double energy(ll&mn,int&argv_){ mn=LLONG_MAX; double tie=0; for(int v=0;v<mB;v++){ bool used=false; for(int t=0;t<k;t++)if((A[t]>>v)&1)used=true; if(!used)continue; ll c=countsol(v,3000); if(c<mn){mn=c;argv_=v;} tie+=min<ll>(c,50); if(c==0)return 0; } return mn+0.2*tie/(50.0*mB); }
int main(int argc,char**argv){ string mode=argv[1];
  if(mode=="eval"){ char line[4096]; while(fgets(line,4096,stdin)){ istringstream is(line); if(!(is>>k>>mB))continue; for(int t=0;t<k;t++){string h;is>>h;A[t]=strtoul(h.c_str(),0,16);}
      bool h=hp(); int ne=0; for(int t=0;t<k;t++)ne+=__builtin_popcount(A[t]); if(!h){printf("notHP edges=%d :: %s",ne,line);continue;}
      bool em=true; for(int t=0;t<k&&em;t++)for(int b=0;b<mB&&em;b++)if((A[t]>>b)&1){A[t]^=1u<<b; if(hp())em=false; A[t]^=1u<<b;}
      ll p0=countsol(-1,100000); ll mn=LLONG_MAX; int av=-1; for(int v=0;v<mB;v++){ll c=countsol(v,100000); if(c<mn){mn=c;av=v;}}
      printf("HP edges=%d edgeMinimal=%d P#=%lld minP1#=%lld (v=%d) %s:: %s",ne,em,p0,mn,av,(p0==0||mn==0)?"*** FAIL *** ":"",line); } return 0; }
  if(mode=="mins"){ int N=atoi(argv[2]); rng.seed(atoi(argv[3])); char line[4096]; ll tot=0,fails=0,nothp=0; map<ll,ll> hist;
    while(fgets(line,4096,stdin)){ istringstream is(line); if(!(is>>k>>mB))continue; u32 O[16]; for(int t=0;t<k;t++){string h;is>>h;O[t]=strtoul(h.c_str(),0,16);} memcpy(A,O,sizeof(O)); if(!hp()){nothp++;continue;}
      for(int i=0;i<N;i++){ memcpy(A,O,sizeof(O)); minimalise(); ll mn;int av; energy(mn,av); tot++; hist[min<ll>(mn,20)]++; if(mn==0){fails++;pr("P1-FAIL");} } }
    printf("mins: notHP inputs=%lld, edge-minimal subfamilies tested=%lld, P1-fail=%lld | min_v #solutions histogram (20 = >=20):",nothp,tot,fails); for(auto&h:hist)printf(" %lld:%lld",h.first,h.second); printf("\n"); return 0; }
  if(mode=="pert"){ // fam pert k2 m2 trials seed < seeds : extend random seed family to k2 x m2 by random sets/elements/edges, minimalise, test P1
    int k2=atoi(argv[2]),m2=atoi(argv[3]); ll trials=atoll(argv[4]); rng.seed(atoi(argv[5])); vector<vector<u32>> seeds; vector<pair<int,int>> dims; char line[4096];
    while(fgets(line,4096,stdin)){ istringstream is(line); int a,b; if(!(is>>a>>b))continue; if(a>k2||b>m2)continue; vector<u32> v(a); for(int t=0;t<a;t++){string h;is>>h;v[t]=strtoul(h.c_str(),0,16);} seeds.push_back(v); dims.push_back({a,b}); }
    ll made=0,fails=0; map<ll,ll> hist; set<vector<u32>> seen; k=k2; mB=m2;
    for(ll it=0;it<trials;it++){ int si=rng()%seeds.size(); int k0=dims[si].first,m0=dims[si].second; for(int t=0;t<k0;t++)A[t]=seeds[si][t];
      int dn=20+rng()%50; for(int t=k0;t<k2;t++){A[t]=0; for(int b=0;b<m2;b++) if((int)(rng()%100)<dn)A[t]|=1u<<b;}
      for(int b=m0;b<m2;b++){ int c=1+rng()%3; for(int q=0;q<c;q++)A[rng()%k2]|=1u<<b; }
      int r=rng()%5; for(int q=0;q<r;q++)A[rng()%k2]|=1u<<(rng()%m2);
      if(!hp())continue; minimalise(); vector<u32> key(A,A+k2); sort(key.begin(),key.end()); if(!seen.insert(key).second)continue;
      made++; ll mn;int av; energy(mn,av); hist[min<ll>(mn,20)]++; if(mn==0){fails++;pr("P1-FAIL");} }
    printf("pert k=%d m=%d seeds=%zu trials=%lld distinct edge-minimal HP families=%lld P1-fail=%lld | min_v #solutions histogram:",k2,m2,seeds.size(),trials,made,fails); for(auto&h:hist)printf(" %lld:%lld",h.first,h.second); printf("\n"); return 0; }
  k=atoi(argv[2]); mB=atoi(argv[3]); ll iters=atoll(argv[4]); rng.seed(atoi(argv[5])); int dens=argc>6?atoi(argv[6]):60;
  auto randfam=[&](){ for(;;){ for(int t=0;t<k;t++){A[t]=0; for(int b=0;b<mB;b++) if((int)(rng()%100)<dens)A[t]|=1u<<b;} if(hp())break; } minimalise(); };
  if(mode=="rand"){ ll fails=0; map<ll,ll> hist; for(ll it=0;it<iters;it++){ randfam(); ll mn;int av; double e=energy(mn,av); hist[min<ll>(mn,20)]++; if(mn==0){fails++;pr("P1-FAIL");} }
    printf("rand k=%d m=%d dens=%d trials=%lld P1-fail=%lld | min_v #solutions histogram (20 = >=20):",k,mB,dens,iters,fails); for(auto&h:hist)printf(" %lld:%lld",h.first,h.second); printf("\n"); return 0; }
  // sa
  randfam(); ll mn;int av; double E=energy(mn,av),bestE=E; u32 best[16]; memcpy(best,A,sizeof(A)); ll fails=0; double T0=1.5;
  for(ll it=0;it<iters;it++){ double T=T0*(1.0-(double)it/iters)+0.05; u32 sv[16]; memcpy(sv,A,sizeof(A));
    int nadd=1+rng()%2; for(int q=0;q<nadd;q++){int t=rng()%k,b=rng()%mB; A[t]|=1u<<b;} minimalise();
    ll mn2;int av2; double E2=energy(mn2,av2); if(mn2==0){fails++;pr("P1-FAIL");}
    if(E2<=E || exp((E-E2)/T)*4294967296.0>rng()){E=E2; if(E<bestE){bestE=E;memcpy(best,A,sizeof(A));}} else memcpy(A,sv,sizeof(A)); }
  memcpy(A,best,sizeof(A)); printf("sa k=%d m=%d iters=%lld P1-fail=%lld bestE=%.3f ",k,mB,iters,fails,bestE); pr("best");
}
