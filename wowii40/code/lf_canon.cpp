// CANONICAL-FORM test. Bipartite graphs, graph6 on stdin. For every path cover P given as ACTUAL paths
// (p_1..p_s each), irreducible (no cover Q, |Q|<|P|, End(Q) subseteq End(P)):
//   exists choice, per path, of a canonical set:
//     s odd : {p_1,p_3,...,p_s}                         (majority class, both ends)
//     s even: {p_1,p_3,..,p_{2i-1}} u {p_{2i},p_{2i+2},..,p_s} for some 1<=i<=s/2   (both ends, one switch)
//   such that the union U induces a forest, and (bonus) every component K of G with >=2 vertices all of whose
//   paths are odd has a vertex v in K\U with U+v still a forest.
// arg1=0: test without bonus; 1: with bonus.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[12]; unsigned full; int bonus=1;
static bool hp2[1<<10][10][10]; static bool isf[1<<10]; static int g[1<<10];
vector<vector<pair<int,int>>> endsOf(1<<10); vector<unsigned> compsets;
map<unsigned, vector<vector<int>>> pathsOf; // all Hamiltonian paths (start<end) of a set
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
void gen(unsigned S, vector<int>&cur, unsigned used, vector<vector<int>>&out){ if(used==S){ if(cur.size()==1||cur[0]<cur.back()) out.push_back(cur); return;} int v=cur.back(); for(unsigned t=adj[v]&S&~used;t;t&=t-1){int w=__builtin_ctz(t); cur.push_back(w); gen(S,cur,used|(1u<<w),out); cur.pop_back();} }
const vector<vector<int>>& getPaths(unsigned S){ auto it=pathsOf.find(S); if(it!=pathsOf.end()) return it->second; vector<vector<int>> out; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); vector<int> c{v}; gen(S,c,1u<<v,out);} return pathsOf[S]=out; }
vector<unsigned> parts; vector<const vector<int>*> chosen; long ncov,nirr,nfail; string failmsg;
bool pick(int i, unsigned U){ if(!isf[U]) return false; if(i==(int)chosen.size()){ if(!bonus) return true; for(unsigned K:compsets){ if(__builtin_popcount(K)<2) continue; bool allodd=true; for(unsigned P:parts) if((P&K)&&__builtin_popcount(P)%2==0) allodd=false; if(!allodd) continue; bool ok=false; for(unsigned t=K&~U;t&&!ok;t&=t-1) if(isf[U|(t&-t)]) ok=true; if(!ok) return false; } return true; }
  const vector<int>&p=*chosen[i]; int s=p.size();
  if(s%2){ unsigned A=0; for(int j=0;j<s;j+=2)A|=1u<<p[j]; return pick(i+1,U|A); }
  for(int sw=1;sw<=s/2;sw++){ unsigned A=0; for(int j=0;j<2*sw-1;j+=2)A|=1u<<p[j]; for(int j=2*sw-1;j<s;j+=2)A|=1u<<p[j]; if(pick(i+1,U|A)) return true; } return false; }
void combos(int i, unsigned E){ if(i==(int)parts.size()){ ncov++; if(g[E]<(int)parts.size()) return; nirr++; if(!pick(0,0)){ nfail++; if(failmsg.empty()){ for(auto pp:chosen){ failmsg+=" ["; for(int v:*pp) failmsg+=to_string(v)+" "; failmsg+="]"; } } } return; }
  for(auto&p: getPaths(parts[i])){ chosen.push_back(&p); combos(i+1, E|(1u<<p[0])|(1u<<p.back())); chosen.pop_back(); } }
int phase;
void rec(unsigned S){ if(!S){ if(phase==0){ // record g over all end choices
      function<void(int,unsigned)> f=[&](int i,unsigned E){ if(i==(int)parts.size()){ if((int)parts.size()<g[E]) g[E]=parts.size(); return;} for(auto&pr:endsOf[parts[i]]) f(i+1,E|(1u<<pr.first)|(1u<<pr.second)); }; f(0,0);
    } else combos(0,0); return; }
  unsigned low=S&-S, rest=S^low; for(unsigned T=rest;;T=(T-1)&rest){ if(!endsOf[T|low].empty()){ parts.push_back(T|low); rec(rest^T); parts.pop_back(); } if(!T)break; } }
int main(int argc,char**argv){ if(argc>1) bonus=atoi(argv[1]); string line; long cnt=0,bad=0,tc=0,ti=0; int shown=0;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    full=(1u<<n)-1; pathsOf.clear(); compsets.clear(); { unsigned rem=full; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&~seen; seen|=nb; fr|=nb;} rem&=~seen; compsets.push_back(seen);} }
    isf[0]=true; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); isf[S]=(edges(S)==c-comps(S));}
    for(unsigned S=1;S<=full;S++){ endsOf[S].clear(); for(int u=0;u<n;u++)for(int v=0;v<n;v++)hp2[S][u][v]=false;
      if(__builtin_popcount(S)==1){int v=__builtin_ctz(S); hp2[S][v][v]=true; endsOf[S].push_back({v,v}); continue;}
      for(int u=0;u<n;u++) if((S>>u)&1) for(int v=0;v<n;v++) if(v!=u && ((S>>v)&1)){ unsigned T=S^(1u<<v); bool ok=false; for(unsigned t=adj[v]&T;t&&!ok;t&=t-1){int w=__builtin_ctz(t); if(hp2[T][u][w] && (w!=u || T==(1u<<u))) ok=true; }
        hp2[S][u][v]=ok; if(ok && u<v) endsOf[S].push_back({u,v}); } }
    for(unsigned E=0;E<=full;E++) g[E]=99; parts.clear(); phase=0; rec(full);
    for(int i=0;i<n;i++) for(unsigned E=0;E<=full;E++) if((E>>i)&1) g[E]=min(g[E],g[E^(1u<<i)]);
    ncov=nirr=nfail=0; failmsg.clear(); phase=1; rec(full); cnt++; tc+=ncov; ti+=nirr;
    if(nfail){ bad++; if(shown<5){ shown++; printf("FAIL n=%d g6=%s irreducible=%ld fails=%ld cover:%s adj:",n,line.c_str(),nirr,nfail,failmsg.c_str()); for(int i=0;i<n;i++)printf(" %x",adj[i]); printf("\n"); } }
  }
  printf("graphs=%ld covers(actual paths)=%ld irreducible=%ld graphs_with_failure=%ld\n",cnt,tc,ti,bad);
}
