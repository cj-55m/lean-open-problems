// tree.cpp (R3 p1-counterexample-data): orderly enumeration of "last-element-critical" HP families with |T| = k, |B| <= M, and P1 test on each.
// Family = multiset of types (type = nonempty subset of T = set of t with b in A_t), generated as a NONINCREASING sequence of type codes,
// canonical = lexicographically largest count vector under S_k (prefix-closed => orderly generation is complete).
// Restrictions (all justified for a lex-minimal counterexample, see lemmas/konig_pure_form.md 4, 5.5): |A_t| <= k+1, <= 1 private element per t.
// Pruning: once the sequence drops below 2^j, the sets j..k-1 are final, so the subfamily {j..k-1} must already satisfy HP.
// A node that satisfies HP is a leaf (supersets are not element-minimal). Every element-minimal HP family (= every b in a tight set) with the
// restrictions and |B| <= M is a leaf. At each leaf: path system (P) and, for every type class, one with deg(v) <= 1 (P1).
// usage: tree k M [J job] [stats]
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int k,M,J=1,job=0,STATS=0; int NT; vector<vector<int>> ginv; int cnt[128]; int seq[32]; u32 A[8]; int sz[8],priv[8];
ll cut=0,nodes=0,leaves[32],cand[32],emin[32],pfail=0,p1fail=0,searches=0,splitctr=0; int maxmult[32];
bool canonical(){ for(auto&g:ginv){ for(int x=NT;x>=1;x--){int c1=cnt[x],c2=cnt[g[x]]; if(c2>c1)return false; if(c2<c1)break;} } return true; }
// HP on sets with index >= j, elements 0..m-1.  m <= HYB: definition (all S);  m > HYB: packing form (Lemma H): |A(P)| - nu(P) >= |P| for all P.
int HYB=11;
bool hp_def(int j,int m){ u32 full=(1u<<m); for(u32 S=0;S<full;S++){int c=0; for(int t=j;t<k;t++) if(__builtin_popcount(A[t]&~S)<=1)c++; if(c>__builtin_popcount(S))return false;} return true;}
bool hp_pack(int j,int m){ int allowed=((1<<k)-1)&~((1<<j)-1); static unsigned char pres[128]; static int best[128];
  for(int P=allowed;P;P=(P-1)&allowed){ memset(pres,0,NT+1); int a=0; for(int b=0;b<m;b++){int r=seq[b]&P; if(r){a++;pres[r]=1;}}
    // best[U] for U subset of P, increasing order
    best[0]=0; for(int U=1;U<=P;U++){ if(U&~P)continue; int l=U&-U; int bb=best[U^l]; int rest=U^l; for(int r=rest;;r=(r-1)&rest){ if(pres[r|l]){int c=1+best[rest^r]; if(c>bb)bb=c;} if(!r)break; } best[U]=bb; }
    if(a-best[P]<__builtin_popcount(P))return false; }
  return true; }
bool hp(int j,int m){ return m<=HYB? hp_def(j,m) : hp_pack(j,m); }
int cap[32],degv[32],comp[32],ord[8]; bool found; int mB;
void rec(int i){ if(found)return; if(i==k){found=true;return;}
  int bi=i,bk=99; for(int j=i;j<k;j++){int c=0;u32 m=A[ord[j]];while(m){int a=__builtin_ctz(m);m&=m-1;if(degv[a]<cap[a])c++;} if(c<bk){bk=c;bi=j;}}
  if(bk<2)return; swap(ord[i],ord[bi]); int t=ord[i];
  int nb[32],c=0; u32 m=A[t]; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[c++]=a;}
  for(int x=0;x<c&&!found;x++)for(int y=x+1;y<c&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b];
    for(int v=0;v<mB;v++) if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);}
  swap(ord[i],ord[bi]); }
bool run(){searches++; found=false; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;} for(int i=0;i<k;i++)ord[i]=i; rec(0); return found;}
void show(const char*tag,int m,int v){ printf("%s k=%d m=%d v=%d sets:",tag,k,m,v); for(int t=0;t<k;t++){printf(" {");for(int b=0;b<m;b++)if((A[t]>>b)&1)printf("%d%s",b,"," );printf("}");} printf("\n"); fflush(stdout);}
void leaf(int m){ leaves[m]++; mB=m; for(int v=0;v<m;v++)cap[v]=2;
  if(!run()){pfail++; show("P-FAIL",m,-1); return;}
  for(int v=0;v<m;v++){ if(v>0&&seq[v]==seq[v-1])continue; cap[v]=1; if(!run()){p1fail++; show("P1-FAIL",m,v);} cap[v]=2; }
  if(STATS){ // element-minimal? (every b in a tight set)   edge-minimal?
    u32 full=1u<<m, un=0; for(u32 S=0;S<full;S++){int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~S)<=1)c++; if(c==__builtin_popcount(S))un|=S;}
    if(un==full-1){ cand[m]++; bool em=true; for(int t=0;t<k&&em;t++)for(int b=0;b<m&&em;b++)if((A[t]>>b)&1){A[t]^=1u<<b; if(hp_def(0,m))em=false; A[t]^=1u<<b;}
      if(em){emin[m]++; int mm=1,r=1; for(int v=1;v<m;v++){ if(seq[v]==seq[v-1])r++; else r=1; mm=max(mm,r);} maxmult[m]=max(maxmult[m],mm);
        if(STATS>=2) show("EMIN",m,-1);} } }
}
void dfs(int m,int last){ // m elements placed, last type used (next types <= last)
  nodes++;
  if(m==SPLITD && J>1){ if((splitctr++)%J!=job) return; }
  // all sets nonempty & HP ?
  bool ok=true; for(int t=0;t<k;t++) if(sz[t]<2){ok=false;break;}
  if(ok && hp(0,m)){ leaf(m); return; }
  if(m==M){cut++; return;}
  for(int x=last;x>=1;x--){
    // feasibility: sizes
    bool bad=false; for(int t=0;t<k;t++) if((x>>t)&1){ if(sz[t]>=k+1){bad=true;break;} }
    if(bad)continue; int pc=__builtin_popcount(x); if(pc==1){int t=__builtin_ctz(x); if(priv[t]>=1)continue;}
    // finality prune: sets j with 2^j > x are final (no further elements) -> need sz>=2 and HP on them; check only when threshold newly crossed
    int jx=32-__builtin_clz(x); // sets >= jx are final when x is the max future type
    int jl=(m==0)?k:(32-__builtin_clz(last));
    if(jx<k && (m==0 || jx<jl)){ bool f=true; for(int t=jx;t<k;t++) if(sz[t]<2){f=false;break;} if(!f) break; // smaller x only makes more sets final: still fails
      if(!hp(jx,m)) break; }
    // remaining budget: sets below need >=2 elements each; cheap bound skipped
    for(int t=0;t<k;t++) if((x>>t)&1){A[t]|=1u<<m; sz[t]++;} if(pc==1)priv[__builtin_ctz(x)]++; cnt[x]++; seq[m]=x;
    if(canonical()) dfs(m+1,x);
    for(int t=0;t<k;t++) if((x>>t)&1){A[t]&=~(1u<<m); sz[t]--;} if(pc==1)priv[__builtin_ctz(x)]--; cnt[x]--;
  } }
int main(int argc,char**argv){ k=atoi(argv[1]); M=atoi(argv[2]); if(argc>4){J=atoi(argv[3]);job=atoi(argv[4]);} if(argc>5)STATS=atoi(argv[5]); if(argc>6)HYB=atoi(argv[6]); NT=(1<<k)-1;
  vector<int> p(k); iota(p.begin(),p.end(),0); do{ vector<int> g(NT+1,0); for(int x=1;x<=NT;x++){int y=0; for(int t=0;t<k;t++)if((x>>t)&1)y|=1<<p[t]; g[x]=y;} ginv.push_back(g);}while(next_permutation(p.begin(),p.end()));
  dfs(0,NT);
  printf("k=%d M=%d J=%d job=%d cut=%lld nodes=%lld searches=%lld P-fail=%lld P1-fail=%lld\n",k,M,J,job,cut,nodes,searches,pfail,p1fail);
  for(int m=0;m<=M;m++) if(leaves[m]) printf("  m=%d leaves=%lld elem-minimal=%lld edge-minimal=%lld maxmult(edge-min)=%d\n",m,leaves[m],cand[m],emin[m],maxmult[m]);
}
