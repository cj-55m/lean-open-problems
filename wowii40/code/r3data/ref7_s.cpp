// ref6.cpp (R3 p1-counterexample-data): INDEPENDENT re-implementation of tree.cpp (different type order, different canonical form,
// HP decided by the packing form (Lemma H) instead of the definition, different path-system search, element-minimality by deleting elements).
// Order of types: highest set index descending, then code ASCENDING. Canonical = lexicographically largest count vector in that order.
// usage: ref6 k M [J job] [stats]
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int k,M,J=1,job=0,STATS=0,NT; vector<int> ordT; vector<vector<int>> perms; // perms[g][i] = index (in ordT) of image of ordT[i]
int cntI[128]; int seqI[40]; int szs[8],prv[8];
ll nodes=0,cut=0,leavesN[40],candN[40],eminN[40],pf=0,p1f=0,srch=0,splitc=0;
static inline int hb(int x){return 31-__builtin_clz(x);}
// family as vector of types
bool HPpack(const vector<int>&fam,int allowed){ // sets in mask 'allowed'
  for(int Tp=allowed;Tp;Tp=(Tp-1)&allowed){ int a=0; bool pres[128]; memset(pres,0,sizeof(pres));
    for(int x:fam){int r=x&Tp; if(r){a++;pres[r]=true;}}
    int best[128]; best[0]=0; // best[U]: max packing by restricted types inside U (U subset of Tp), enumerate submasks increasing
    vector<int> subs; for(int U=Tp;;U=(U-1)&Tp){subs.push_back(U); if(!U)break;} reverse(subs.begin(),subs.end());
    for(int U:subs){ if(!U)continue; int l=U&-U; int b=best[U^l]; for(int r=U;r;r=(r-1)&U) if((r&l)&&pres[r]) b=max(b,1+best[U^r]); best[U]=b; }
    if(a-best[Tp] < __builtin_popcount(Tp)) return false; }
  return true; }
bool HPdef(const vector<int>&fam){ int m=fam.size(); for(int S=0;S<(1<<m);S++){ int out[8]={0}; for(int b=0;b<m;b++) if(!((S>>b)&1)) for(int t=0;t<k;t++) if((fam[b]>>t)&1) out[t]++;
    int c=0; for(int t=0;t<k;t++) if(out[t]<=1)c++; if(c>__builtin_popcount(S))return false;} return true; }
// path system: choose pair for sets 0..k-1, degree<=cap, final acyclicity check
int capv[40],dg[40],pa[8],pb[8]; int mm_; vector<int> elemsOf[8];
bool acyclic(){ int par[40]; for(int i=0;i<mm_;i++)par[i]=i; function<int(int)> f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
  for(int t=0;t<k;t++){int a=f(pa[t]),b=f(pb[t]); if(a==b)return false; par[a]=b;} return true; }
bool ps(int t){ if(t==k) return acyclic(); auto&E=elemsOf[t]; for(size_t i=0;i<E.size();i++){ if(dg[E[i]]>=capv[E[i]])continue; for(size_t j=i+1;j<E.size();j++){ if(dg[E[j]]>=capv[E[j]])continue;
    // cheap partial acyclicity: do not repeat an existing pair (2-cycle)
    bool rep=false; for(int s=0;s<t;s++) if(pa[s]==E[i]&&pb[s]==E[j]){rep=true;break;} if(rep)continue;
    pa[t]=E[i];pb[t]=E[j]; dg[E[i]]++;dg[E[j]]++; bool r=ps(t+1); dg[E[i]]--;dg[E[j]]--; if(r)return true; } } return false; }
bool solve(const vector<int>&fam,int v){ srch++; mm_=fam.size(); for(int t=0;t<k;t++){elemsOf[t].clear(); for(int b=0;b<mm_;b++) if((fam[b]>>t)&1)elemsOf[t].push_back(b);}
  for(int b=0;b<mm_;b++){capv[b]=2;dg[b]=0;} if(v>=0)capv[v]=1; return ps(0); }
void showf(const char*tag,const vector<int>&fam,int v){ printf("%s k=%d m=%d v=%d types:",tag,k,(int)fam.size(),v); for(int x:fam)printf(" %d",x); printf("\n"); fflush(stdout);}
bool canon(){ for(auto&g:perms){ for(int i=0;i<NT;i++){int c1=cntI[i],c2=cntI[g[i]]; if(c2>c1)return false; if(c2<c1)break;} } return true; }
void leaf(const vector<int>&fam){ int m=fam.size(); leavesN[m]++;
  if(!solve(fam,-1)){pf++;showf("P-FAIL",fam,-1);return;}
  for(int v=0;v<m;v++){ bool seen=false; for(int u=0;u<v;u++) if(fam[u]==fam[v])seen=true; if(seen)continue; if(!solve(fam,v)){p1f++;showf("P1-FAIL",fam,v);} }
  if(STATS){ bool em=true; for(int b=0;b<m&&em;b++){ vector<int> g=fam; g.erase(g.begin()+b); bool two=true; for(int t=0;t<k;t++){int s=0; for(int x:g)s+=(x>>t)&1; if(s<2)two=false;} if(two&&((m<=10)?HPdef(g):HPpack(g,NT)))em=false; }
    if(em){ candN[m]++; bool ed=true; for(int b=0;b<m&&ed;b++)for(int t=0;t<k&&ed;t++) if((fam[b]>>t)&1){ vector<int> g=fam; g[b]^=1<<t; if(g[b]==0)g.erase(g.begin()+b); if(HPpack(g,NT))ed=false; }
      if(ed)eminN[m]++; } } }
void go(vector<int>&fam,int lastI){ nodes++; int m=fam.size();
  if(m==SPLITD&&J>1){ if((splitc++)%J!=job)return; }
  bool two=true; for(int t=0;t<k;t++) if(szs[t]<2)two=false;
  if(two&&HPpack(fam,NT)){leaf(fam);return;}
  if(m==M){cut++;return;}
  for(int i=lastI;i<NT;i++){ int x=ordT[i]; bool bad=false; for(int t=0;t<k;t++) if(((x>>t)&1)&&szs[t]>=k+1)bad=true; if(bad)continue;
    if(__builtin_popcount(x)==1&&prv[hb(x)]>=1)continue;
    int h=hb(x); // sets > h are final
    if(h<k-1){ int fin=0; bool f=true; for(int t=h+1;t<k;t++){fin|=1<<t; if(szs[t]<2)f=false;} if(!f)break; if(m==0||h<hb(ordT[lastI])){ if(!HPpack(fam,fin))break; } }
    fam.push_back(x); for(int t=0;t<k;t++) if((x>>t)&1)szs[t]++; if(__builtin_popcount(x)==1)prv[hb(x)]++; cntI[i]++;
    if(canon()) go(fam,i);
    fam.pop_back(); for(int t=0;t<k;t++) if((x>>t)&1)szs[t]--; if(__builtin_popcount(x)==1)prv[hb(x)]--; cntI[i]--; } }
int main(int argc,char**argv){ k=atoi(argv[1]);M=atoi(argv[2]); if(argc>4){J=atoi(argv[3]);job=atoi(argv[4]);} if(argc>5)STATS=atoi(argv[5]); NT=(1<<k)-1;
  for(int x=1;x<=NT;x++)ordT.push_back(x); sort(ordT.begin(),ordT.end(),[](int a,int b){ if(hb(a)!=hb(b))return hb(a)>hb(b); return a<b;});
  vector<int> idx(NT+1); for(int i=0;i<NT;i++)idx[ordT[i]]=i;
  vector<int> p(k); iota(p.begin(),p.end(),0); do{ vector<int> g(NT); for(int i=0;i<NT;i++){int x=ordT[i],y=0; for(int t=0;t<k;t++)if((x>>t)&1)y|=1<<p[t]; g[i]=idx[y];} perms.push_back(g);}while(next_permutation(p.begin(),p.end()));
  vector<int> fam; go(fam,0);
  printf("REF k=%d M=%d J=%d job=%d cut=%lld nodes=%lld searches=%lld P-fail=%lld P1-fail=%lld\n",k,M,J,job,cut,nodes,srch,pf,p1f);
  for(int m=0;m<=M;m++) if(leavesN[m]) printf("  m=%d leaves=%lld elem-minimal=%lld edge-minimal=%lld\n",m,leavesN[m],candN[m],eminN[m]); }
