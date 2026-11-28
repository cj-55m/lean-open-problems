#include "lib.h"
// Referee 2 (R2): KV5 re-check. stdin: connected bipartite graphs (geng -cb -d2 n). Finds tau-edge-critical ones (own test),
// checks 2-connectivity (C1), f(G-w)=f (C2), and Claim KV for every minimum FVS T and every v by explicit verified witness.
int n; G g; u32 ALL; vector<unsigned char> acy;
long long cG=0,cCrit=0,cGT=0,cTrip=0,cTripT=0,fail=0;
int deg[20],comp[20]; vector<pair<int,int>> L; vector<int> ts; u32 Tm; int vv; vector<pair<int,int>> cand; int needExtra;
void joinc(int a,int b){ int ca=comp[a],cb=comp[b]; for(int j=0;j<n;j++) if(comp[j]==cb)comp[j]=ca; }
bool ext(size_t from,int need){ if(need==0) return true; for(size_t i=from;i<cand.size();i++){ int a=cand[i].first,b=cand[i].second; int ca=(a==vv)?1:2, cb=(b==vv)?1:2; if(deg[a]>=ca||deg[b]>=cb||comp[a]==comp[b])continue; int sv[20]; memcpy(sv,comp,sizeof sv); joinc(a,b); deg[a]++;deg[b]++; L.push_back({a,b}); if(ext(i+1,need-1))return true; L.pop_back(); deg[a]--;deg[b]--; memcpy(comp,sv,sizeof sv);} return false; }
bool dfs(size_t i){ if(i==ts.size()) return ext(0,needExtra); int t=ts[i]; int c[20],k=0; u32 x=g.a[t]&~Tm; while(x){int e=__builtin_ctz(x);x&=x-1; if(deg[e]>=((e==vv)?1:2))continue; c[k++]=e;}
  for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){ int u=c[a],w=c[b]; if(comp[u]==comp[w])continue; int sv[20]; memcpy(sv,comp,sizeof sv); joinc(u,w); deg[u]++;deg[w]++; L.push_back({t,u});L.push_back({t,w}); if(dfs(i+1))return true; L.pop_back();L.pop_back(); deg[u]--;deg[w]--; memcpy(comp,sv,sizeof sv);} return false; }
bool verify(int tau){ // independent verification of witness L
  int d[20]={0}; int par[20]; for(int i=0;i<n;i++)par[i]=i; function<int(int)> fd=[&](int x){return par[x]==x?x:par[x]=fd(par[x]);};
  set<pair<int,int>> seen; for(auto e:L){ int a=e.first,b=e.second; if(!(g.a[a]>>b&1))return false; if((Tm>>a&1)&&(Tm>>b&1))return false; if(!seen.insert({min(a,b),max(a,b)}).second)return false; d[a]++;d[b]++; int ra=fd(a),rb=fd(b); if(ra==rb)return false; par[ra]=rb; }
  for(int i=0;i<n;i++){ if(d[i]>2)return false; if((Tm>>i&1)&&i!=vv&&d[i]!=2)return false; } if(d[vv]>1)return false; return (int)L.size()>=2*tau+1; }
int main(int argc,char**argv){ bool onlycrit = argc<2 || atoi(argv[1])==1; string s; FILE*out=argc>2?fopen(argv[2],"w"):0;
 while(getline(cin,s)){ readg6(s,g); n=g.n; ALL=(1u<<n)-1; u32 N=1u<<n; cG++;
  acy.assign(N,0); acy[0]=1; int f=0; for(u32 m=1;m<N;m++){ bool ok=false; u32 x=m; while(x){int v=__builtin_ctz(x);x&=x-1; if(pc(g.a[v]&m)<=1){ok=acy[m^(1u<<v)];break;}} acy[m]=ok; if(ok&&pc(m)>f)f=pc(m); }
  int tau=n-f; if(tau==0) continue;
  // critical edges
  u32 critadj[20]={0}; for(u32 U=0;U<N;U++){ if(pc(U)!=f+1||acy[U])continue; u32 C=0,x=U; while(x){int v=__builtin_ctz(x);x&=x-1; if(acy[U^(1u<<v)])C|=1u<<v;} if(!C)continue; if(nedges(g,U)-pc(U)+ncomp(g,U)!=1)continue; x=C; while(x){int v=__builtin_ctz(x);x&=x-1; critadj[v]|=g.a[v]&C;} }
  bool crit=true; for(int v=0;v<n;v++) if(critadj[v]!=g.a[v]) crit=false;
  if(onlycrit && !crit) continue; if(crit){ cCrit++; if(out) fprintf(out,"%s\n",s.c_str());
    for(int v=0;v<n;v++){ if(!connected(g,ALL&~(1u<<v))){fail++;printf("FAIL C1 %s\n",s.c_str());} bool miss=false; for(u32 U=0;U<N&&!miss;U++) if(pc(U)==f&&acy[U]&&!(U>>v&1))miss=true; if(!miss){fail++;printf("FAIL C2 %s\n",s.c_str());} } }
  for(u32 T=0;T<N;T++){ if(pc(T)!=tau||!acy[ALL^T])continue; cGT++; Tm=T;
    for(int v=0;v<n;v++){ vv=v; ts.clear(); for(int t=0;t<n;t++) if((T>>t&1)&&t!=v)ts.push_back(t); cand.clear(); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if((g.a[a]>>b&1)&&!((T>>a&1)&&(T>>b&1))&&(!(T>>a&1)||a==v)&&(!(T>>b&1)||b==v)) cand.push_back({a,b});
      needExtra = 2*tau+1-2*(int)ts.size(); for(int i=0;i<n;i++){deg[i]=0;comp[i]=i;} L.clear(); if(T>>v&1)cTripT++; else cTrip++;
      if(!dfs(0)){ fail++; printf("FAIL KV %s T=%u v=%d\n",s.c_str(),T,v); } else if(!verify(tau)){ fail++; printf("FAIL witness %s T=%u v=%d\n",s.c_str(),T,v); } } }
 }
 printf("graphs=%lld critical=%lld GT=%lld triples(v notin T)=%lld triples(v in T)=%lld FAIL=%lld\n",cG,cCrit,cGT,cTrip,cTripT,fail); }
