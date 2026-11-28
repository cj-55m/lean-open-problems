// GMF test (Gallai-Milgram-style, arbitrary path covers). graph6 on stdin.
// For every path cover P (set partition into paths with chosen endpoints; End(P)=set of all path ends):
//   either exists path cover Q with |Q|<|P| and End(Q) subseteq End(P)   [reducible]
//   or exists induced forest F with |F cap P_i| >= ceil((|P_i|+1)/2) for all i  [good forest]
// arg3 plusflag=1: additionally for each nontrivial component K: 2|F cap K| >= |K| + (#paths in K) + 1.
// arg4 needEnds=1: additionally F must contain End(P) (for the first irreducible end-choice found).
// mode 0: irreducible = no Q with |Q|<|P|, End(Q) subseteq End(P).  mode 2: irreducible = End-inclusion-minimal (no Q with End(Q) strictly inside End(P)).  mode 3: both.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[12]; unsigned full;
static bool hp2[1<<10][10][10]; static bool isf[1<<10]; static int g[1<<10]; static bool ex[1<<10], sub[1<<10]; int mode=0; int onesided=0; int plusflag=0; int needEnds=0; unsigned curE=0; vector<unsigned> compsets;
vector<unsigned> forests; vector<vector<pair<int,int>>> endsOf(1<<10);
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
vector<unsigned> cur; int phase; long ncov, nirr, nfail; vector<unsigned> failparts; unsigned failE;
bool good(){ for(unsigned F: forests){ bool ok=true; if(needEnds==1 && (F&curE)!=curE) continue; if(plusflag){ for(unsigned K:compsets){ if(__builtin_popcount(K)<2) continue; int pk=0; for(unsigned P:cur) if(P&K) pk++; if(2*__builtin_popcount(F&K) < __builtin_popcount(K)+pk+1){ok=false;break;} } if(!ok) continue; } for(unsigned P:cur){ int s=__builtin_popcount(P); if(__builtin_popcount(F&P)*2 < s+1){ok=false;break;} } if(ok) return true;} return false; }
void ends(int i, unsigned E, bool &foundIrr){ // phase 0: record g; phase 1: find irreducible end choice
  if(phase==1 && foundIrr) return;
  if(i==(int)cur.size()){ int k=cur.size(); if(phase==0){ if(k<g[E]) g[E]=k; ex[E]=true; } else { bool irr = mode==0 ? (g[E]>=k) : mode==2 ? !sub[E] : (g[E]>=k && !sub[E]); if(irr){ foundIrr=true; failE=E; } } return; }
  for(auto&pr: endsOf[cur[i]]) ends(i+1, E|(1u<<pr.first)|(1u<<pr.second), foundIrr);
}
void rec(unsigned S){ if(!S){ bool irr=false; ends(0,0,irr); if(phase==1){ ncov++; if(irr){ nirr++; curE=failE; if(!good()){ nfail++; if(failparts.empty()) failparts=cur; } } } return; }
  unsigned low=S&-S, rest=S^low; for(unsigned T=rest;;T=(T-1)&rest){ if(!endsOf[T|low].empty()){ cur.push_back(T|low); rec(rest^T); cur.pop_back(); } if(!T)break; } }
int main(int argc,char**argv){ if(argc>1) mode=atoi(argv[1]); if(argc>2) onesided=atoi(argv[2]); if(argc>3) plusflag=atoi(argv[3]); if(argc>4) needEnds=atoi(argv[4]); string line; long cnt=0, bad=0, totcov=0, totirr=0; int shown=0;
  while(getline(cin,line)){ if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    full=(1u<<n)-1; forests.clear(); compsets.clear(); { unsigned rem=full; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&~seen; seen|=nb; fr|=nb;} rem&=~seen; compsets.push_back(seen);} }
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); isf[S]=(edges(S)==c-comps(S));}
    for(unsigned S=1;S<=full;S++) if(isf[S]){ bool mx=true; for(unsigned t=full&~S;t&&mx;t&=t-1) if(isf[S|(t&-t)]) mx=false; if(mx) forests.push_back(S);}
    if(onesided){ // 2-colour (graph assumed connected bipartite)
      unsigned A=1,B=0,fr=1,seen=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nw=adj[v]&~seen; if((A>>v)&1) B|=nw; else A|=nw; seen|=nw; fr|=nw;}
      vector<unsigned> f2; for(unsigned F:forests) if((F&A)==A||(F&B)==B) f2.push_back(F); forests=f2; }
    // hp2[S][u][v]: Hamiltonian path of S from u to v
    for(unsigned S=1;S<=full;S++){ endsOf[S].clear(); for(int u=0;u<n;u++)for(int v=0;v<n;v++)hp2[S][u][v]=false;
      if(__builtin_popcount(S)==1){int v=__builtin_ctz(S); hp2[S][v][v]=true; endsOf[S].push_back({v,v}); continue;}
      for(int u=0;u<n;u++) if((S>>u)&1) for(int v=0;v<n;v++) if(v!=u && ((S>>v)&1)){ unsigned T=S^(1u<<v); bool ok=false; for(unsigned t=adj[v]&T;t&&!ok;t&=t-1){int w=__builtin_ctz(t); if(hp2[T][u][w] && (w!=u || T==(1u<<u))) ok=true; }
        hp2[S][u][v]=ok; if(ok && u<v) endsOf[S].push_back({u,v}); } }
    for(unsigned E=0;E<=full;E++){ g[E]=99; ex[E]=false; } cur.clear(); phase=0; rec(full);
    for(int i=0;i<n;i++) for(unsigned E=0;E<=full;E++) if((E>>i)&1) g[E]=min(g[E],g[E^(1u<<i)]);
    for(unsigned E=0;E<=full;E++){ sub[E]=false; for(unsigned t=E;t;t&=t-1){ unsigned E2=E^(t&-t); if(ex[E2]||sub[E2]){sub[E]=true;break;} } }
    ncov=nirr=nfail=0; failparts.clear(); phase=1; rec(full); cnt++; totcov+=ncov; totirr+=nirr;
    if(nfail){ bad++; if(shown<6){ shown++; printf("FAIL n=%d g6=%s covers=%ld irreducible=%ld fails=%ld parts:",n,line.c_str(),ncov,nirr,nfail); for(unsigned P:failparts)printf(" %x",P); printf("  adj:"); for(int i=0;i<n;i++)printf(" %x",adj[i]); printf("\n"); } }
  }
  printf("graphs=%ld covers(partitions)=%ld irreducible=%ld graphs_with_failure=%ld\n",cnt,totcov,totirr,bad);
}
