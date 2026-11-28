// Referee 1: independent checker for Claim KV (peel_KV_endpoint_konig.md). No code shared with peel_kv.cpp.
// usage: ref_kv EX CRITONLY < graph6     (connected bipartite graphs, n<=16)
// For every minimum FVS T and every v: is there a linear forest L, no edge inside T, deg(t)=2 for t in T-v, deg(v)<=1, |E(L)|>=2tau+1+EX ?
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
vector<char> acyTab(const unsigned*a){ size_t N=1u<<n; vector<char> ac(N,0); ac[0]=1;
  for(unsigned S=1;S<N;S++){ // S acyclic iff some x in S has <=1 nbr in S and S-x acyclic (a forest always has such x)
    bool ok=false; for(int x=0;x<n;x++) if((S>>x)&1){ if(__builtin_popcount(a[x]&S)<=1){ ok=ac[S^(1u<<x)]; break; } }
    ac[S]=ok; } return ac; }
int deg_[20], cap_[20], oth[20]; unsigned Tm; int v0; int need;
vector<int> tl; vector<pair<int,int>> extra;
bool canAdd(int a,int b){ return deg_[a]<cap_[a] && deg_[b]<cap_[b] && oth[a]!=b; }
struct Undo{int a,b,ea,eb;};
Undo doAdd(int a,int b){ Undo u{a,b,oth[a],oth[b]}; oth[u.ea]=u.eb; oth[u.eb]=u.ea; deg_[a]++; deg_[b]++; return u; }
void undo(const Undo&u){ deg_[u.a]--; deg_[u.b]--; oth[u.ea]=u.a; oth[u.a]=u.ea; oth[u.eb]=u.b; oth[u.b]=u.eb; }
bool ext(int idx,int k){ if(k<=0) return true; for(int i=idx;i<(int)extra.size();i++){ int a=extra[i].first,b=extra[i].second; if(canAdd(a,b)){ Undo u=doAdd(a,b); bool r=ext(i+1,k-1); undo(u); if(r) return true; } } return false; }
bool rec(int i){ if(i==(int)tl.size()) return ext(0,need);
  int t=tl[i]; unsigned nb=adj[t]&~Tm; // neighbours outside T
  for(int a=0;a<n;a++) if((nb>>a)&1) for(int b=a+1;b<n;b++) if((nb>>b)&1){
    if(deg_[a]>=cap_[a]||deg_[b]>=cap_[b]) continue;
    // t is fresh (deg 0): adding t-a then t-b; cycle iff a and b are ends of the same path
    if(oth[a]==b) continue;
    Undo u1=doAdd(t,a); Undo u2=doAdd(t,b); bool r=rec(i+1); undo(u2); undo(u1); if(r) return true; }
  return false; }
int main(int argc,char**argv){ int EX=argc>1?atoi(argv[1]):0; int CRIT=argc>2?atoi(argv[2]):0; string s;
  long graphs=0,used=0,pairs=0,trIn=0,trOut=0,failIn=0,failOut=0,not2c=0; map<int,long> byn;
  while(getline(cin,s)){ if(s.empty()||s[0]=='>')continue; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int c=s[k]-63; if((c>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;k++;} }
    graphs++; unsigned full=(1u<<n)-1; vector<char> ac=acyTab(adj); int f=0; for(unsigned S=0;S<=full;S++) if(ac[S]) f=max(f,__builtin_popcount(S));
    int tau=n-f; if(tau==0) continue;
    if(CRIT){ bool crit=true; for(int a=0;a<n&&crit;a++)for(int b=a+1;b<n&&crit;b++) if((adj[a]>>b)&1){ unsigned sv[20]; memcpy(sv,adj,sizeof sv); sv[a]&=~(1u<<b); sv[b]&=~(1u<<a);
          vector<char> a2=acyTab(sv); bool bigger=false; for(unsigned S=0;S<=full&&!bigger;S++) if(a2[S]&&__builtin_popcount(S)==f+1) bigger=true; if(!bigger) crit=false; }
      if(!crit) continue;
      // 2-connectivity check (should follow from Lemma C1)
      for(int w=0;w<n;w++){ unsigned rest=full^(1u<<w); unsigned seen=rest&-rest, fr=seen; while(fr){ int x=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[x]&rest&~seen; seen|=nw; fr|=nw; } if(seen!=rest){ not2c++; printf("NOT2C %s\n",s.c_str()); break; } } }
    used++; byn[n]++;
    for(unsigned T=1;T<=full;T++){ if(__builtin_popcount(T)!=tau||!ac[full^T]) continue; pairs++; Tm=T;
      extra.clear(); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if((adj[a]>>b)&1){ bool ta=(T>>a)&1,tb=(T>>b)&1; if(ta&&tb) continue; /* F-F edges, or edges at v when v in T: filter per v below */ extra.push_back({a,b}); }
      vector<pair<int,int>> allE=extra;
      for(int v=0;v<n;v++){ v0=v; bool inT=(T>>v)&1; tl.clear(); for(int t=0;t<n;t++) if(((T>>t)&1)&&t!=v) tl.push_back(t);
        extra.clear(); for(auto&e:allE){ int a=e.first,b=e.second; bool ta=(T>>a)&1&&a!=v, tb=(T>>b)&1&&b!=v; if(ta||tb) continue; // edges at T-v are chosen in rec()
          extra.push_back(e); }
        for(int i=0;i<n;i++){deg_[i]=0;cap_[i]=2;oth[i]=i;} cap_[v]=1;
        need=2*tau+1+EX-2*(int)tl.size();
        bool ok=rec(0);
        if(inT){trIn++; if(!ok){failIn++; if(failIn<20)printf("FAIL-in v=%d T=%x %s\n",v,T,s.c_str());}} else {trOut++; if(!ok){failOut++; if(failOut<20)printf("FAIL-out v=%d T=%x %s\n",v,T,s.c_str());}} } } }
  printf("REFKV EX=%d CRIT=%d read=%ld used(tau>=1%s)=%ld (G,T)=%ld v-notin-T=%ld fail=%ld v-in-T=%ld fail=%ld not2conn=%ld |", EX,CRIT,graphs,CRIT?",critical":"",used,pairs,trOut,failOut,trIn,failIn,not2c);
  for(auto&p:byn) printf(" n%d:%ld",p.first,p.second); printf("\n"); }
