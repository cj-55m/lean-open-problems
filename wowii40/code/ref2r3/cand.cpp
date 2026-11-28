// R3 referee 2: independent enumeration of P1 candidates (p1_theorem_S6.md §2) for k sets, ASCENDING type order,
// prefix canonicity by lex-min over all k! relabellings, prefix-HP stop (Lemma C4), prunes (ii) |A_t|<=k+1, (iii) <=1 private per set.
// Depth bound |B| <= maxB (use 2k = Lemma SB bound, NOT the SB2 bound). Tests P (no v) and P1 at every element of every candidate
// and every HP leaf. Reports candidates / edge-minimal by |B| (isomorphism classes = canonical leaves).
// usage: cand k maxB [split_mod split_id]
#include <bits/stdc++.h>
using namespace std;
int k,maxB; vector<vector<int>> perms; vector<int> seq; // types (bitmask over sets)
long long nodes=0,leaves=0,p1fail=0,pfail=0; map<int,long long> candBy,eminBy,hpLeafBy;
int pc(int x){return __builtin_popcount(x);}
// c(S) with S a subset of element indices
void masks(const vector<int>&ty,int*Am){ for(int t=0;t<k;t++){Am[t]=0; for(size_t i=0;i<ty.size();i++) if(ty[i]>>t&1) Am[t]|=1<<i;}}
int cnt(const int*Am,int S){int c=0; for(int t=0;t<k;t++) if(pc(Am[t]&~S)<=1) c++; return c;}
bool HP(const vector<int>&ty){ int m=ty.size(); int Am[8]; masks(ty,Am);
  for(int S=0;S<(1<<m);S++) if(cnt(Am,S)>pc(S)) return false; return true;}
bool canonPrefix(){ int m=seq.size(); vector<int> img(m);
  for(auto&p:perms){ for(int i=0;i<m;i++){int x=seq[i],y=0; for(int t=0;t<k;t++) if(x>>t&1) y|=1<<p[t]; img[i]=y;} sort(img.begin(),img.end());
    if(lexicographical_compare(img.begin(),img.end(),seq.begin(),seq.end())) return false; } return true;}
// path system: choose for each set t two elements of A_t (distinct pairs), linear forest, deg(v)<=1 (v=-1: none)
bool pathsys(const vector<int>&ty,int v){ int m=ty.size(); vector<vector<pair<int,int>>> opt(k);
  for(int t=0;t<k;t++){ vector<int> el; for(int i=0;i<m;i++) if(ty[i]>>t&1) el.push_back(i); for(size_t a=0;a<el.size();a++) for(size_t b=a+1;b<el.size();b++) opt[t].push_back({el[a],el[b]});}
  vector<int> deg(m,0),par(m); iota(par.begin(),par.end(),0);
  auto find=[&](int z){while(par[z]!=z) z=par[z]; return z;};
  function<bool(int)> rec=[&](int t)->bool{ if(t==k) return true;
    for(auto e:opt[t]){ int x=e.first,y=e.second; int cx=(x==v)?1:2, cy=(y==v)?1:2; if(deg[x]>=cx||deg[y]>=cy) continue;
      int rx=find(x),ry=find(y); if(rx==ry) continue; // also excludes repeated pair
      par[rx]=ry; deg[x]++;deg[y]++; bool r=rec(t+1); par[rx]=rx; deg[x]--;deg[y]--; if(r) return true; }
    return false;};
  return rec(0);}
bool inTight(const vector<int>&ty,int b){ int m=ty.size(); int Am[8]; masks(ty,Am); for(int S=0;S<(1<<m);S++) if((S>>b&1) && cnt(Am,S)==pc(S)) return true; return false;}
void leaf(){ leaves++; int m=seq.size(); hpLeafBy[m]++;
  if(!pathsys(seq,-1)) pfail++;
  for(int v=0;v<m;v++){ if(v>0&&seq[v]==seq[v-1]) continue; if(!pathsys(seq,v)) {p1fail++; fprintf(stderr,"P1FAIL"); for(int x:seq) fprintf(stderr," %d",x); fprintf(stderr," v=%d\n",v);} }
  // candidate conditions (ii),(iii) hold by construction; (iv) every element in a tight set
  for(int b=0;b<m;b++) if(!inTight(seq,b)) return;
  candBy[m]++;
  // edge-minimal: deleting any incidence destroys HP
  for(int b=0;b<m;b++) for(int t=0;t<k;t++) if(seq[b]>>t&1){ vector<int> ty=seq; ty[b]&=~(1<<t); if(ty[b]==0){ ty.erase(ty.begin()+b);} if(HP(ty)) return; }
  eminBy[m]++;}
int smod=1,sid=0;
void rec(int lo,vector<int>&sz,vector<int>&priv){
  nodes++;
  int m=seq.size();
  if(m>=1 && HP(seq)){ leaf(); return; }
  if(m==maxB) return;
  for(int x=lo;x<(1<<k);x++){
    bool ok=true; for(int t=0;t<k;t++) if((x>>t&1)&&sz[t]+1>k+1) ok=false;
    if(pc(x)==1){ int t=__builtin_ctz(x); if(priv[t]>=1) ok=false; }
    if(!ok) continue;
    seq.push_back(x); bool skip=false; if(m==2){ static long long ctr=0; skip = (ctr++ % smod)!=sid; } if(!skip && canonPrefix()){ for(int t=0;t<k;t++) if(x>>t&1) sz[t]++; if(pc(x)==1) priv[__builtin_ctz(x)]++;
      rec(x,sz,priv); for(int t=0;t<k;t++) if(x>>t&1) sz[t]--; if(pc(x)==1) priv[__builtin_ctz(x)]--; }
    seq.pop_back(); }
}
int main(int argc,char**argv){ k=atoi(argv[1]); maxB=atoi(argv[2]); if(argc>4){smod=atoi(argv[3]);sid=atoi(argv[4]);}
  vector<int> p(k); iota(p.begin(),p.end(),0); do perms.push_back(p); while(next_permutation(p.begin(),p.end()));
  vector<int> sz(k,0),priv(k,0); rec(1,sz,priv);
  printf("k=%d maxB=%d split=%d/%d nodes=%lld HPleaves=%lld Pfail=%lld P1fail=%lld\n",k,maxB,sid,smod,nodes,leaves,pfail,p1fail);
  printf("cand:"); for(auto&kv:candBy) printf(" %d:%lld",kv.first,kv.second); printf("\nemin:"); for(auto&kv:eminBy) printf(" %d:%lld",kv.first,kv.second);
  printf("\nhpleaves:"); for(auto&kv:hpLeafBy) printf(" %d:%lld",kv.first,kv.second); printf("\n");
}
