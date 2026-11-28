// R3 referee 2 graph-level checks (own code; only geng shared). Reads graph6 on stdin.
// mode S : Lemma S (series reduction) inequalities on every configuration        (all connected graphs)
// mode X : p1_exchange_acyclic on every (U forest, R subset U, D independent)    (all graphs)
// mode H : bipartite: p1_hp (HP for each colour, every maximum forest U) + P1 on those families for every v in U
//          + p+n+1<=2f + criticality-free reduction sanity                       (connected bipartite)
// mode B : BM-minus: all matchings; l_M >= 2 tau(G'/M)+1 ; l_M >= l_{M-e}-2 ; irreducible count (Lemma BR (a)-(c))
#include <bits/stdc++.h>
using namespace std;
int n; vector<int> adj;
int pc(int x){return __builtin_popcount(x);}
bool parse(const string&s){ if(s.empty())return false; n=s[0]-63; adj.assign(n,0); int bit=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=1+bit/6, off=5-bit%6; if((s[byte]-63)>>off&1){adj[i]|=1<<j;adj[j]|=1<<i;} bit++;} return true;}
// generic graph on N vertices with adjacency masks
bool acyclic(const vector<int>&A,int mask){ // induced subgraph on mask is a forest
  int e=0,comp=0,seen=0; for(int v=0;v<(int)A.size();v++) if(mask>>v&1) e+=pc(A[v]&mask); e/=2;
  for(int v=0;v<(int)A.size();v++) if((mask>>v&1)&&!(seen>>v&1)){comp++; int st=1<<v; seen|=st; while(st){int u=__builtin_ctz(st); st&=st-1; int nb=A[u]&mask&~seen; seen|=nb; st|=nb;}}
  return e==pc(mask)-comp;}
bool connectedM(const vector<int>&A,int mask){ if(!mask) return true; int v=__builtin_ctz(mask); int seen=1<<v, st=seen; while(st){int u=__builtin_ctz(st); st&=st-1; int nb=A[u]&mask&~seen; seen|=nb; st|=nb;} return seen==mask;}
bool bipM(const vector<int>&A,int mask){ int N=A.size(); vector<int> col(N,-1);
  for(int s=0;s<N;s++) if((mask>>s&1)&&col[s]<0){ col[s]=0; vector<int> q{s}; for(size_t i=0;i<q.size();i++){int u=q[i]; for(int w=0;w<N;w++) if((A[u]&mask)>>w&1){ if(col[w]<0){col[w]=col[u]^1;q.push_back(w);} else if(col[w]==col[u]) return false;}}}
  return true;}
int fofG(const vector<int>&A){int N=A.size(),best=0; for(int m=0;m<(1<<N);m++) if(pc(m)>best&&acyclic(A,m)) best=pc(m); return best;}
int bofG(const vector<int>&A){int N=A.size(),best=0; for(int m=0;m<(1<<N);m++) if(pc(m)>best&&bipM(A,m)) best=pc(m); return best;}
int pofG(const vector<int>&A){ int N=A.size(); int F=1<<N;
  // hp[mask][v]: Ham path of G[mask] ending at v
  vector<vector<char>> dp(F,vector<char>(N,0)); vector<char> hp(F,0);
  for(int v=0;v<N;v++) dp[1<<v][v]=1;
  for(int m=1;m<F;m++) for(int v=0;v<N;v++) if(dp[m][v]){ hp[m]=1; int nb=A[v]&~m; while(nb){int w=__builtin_ctz(nb); nb&=nb-1; dp[m|1<<w][w]=1;} }
  vector<int> p(F,99); p[0]=0;
  for(int m=1;m<F;m++){ int low=m&-m; int rest=m^low; for(int s=rest;;s=(s-1)&rest){ int sub=s|low; if(hp[sub]) p[m]=min(p[m],1+p[m^sub]); if(!s)break;} }
  return p[F-1];}
int tauOf(const vector<int>&A){ int N=A.size(); int full=(1<<N)-1; for(int k=0;k<=N;k++){ // min FVS
    for(int m=0;m<=full;m++) if(pc(m)==k && acyclic(A,full&~m)) return k;} return N;}

// ---------- mode S
long long sCfg=0,sFail=0;
void modeS(){
  vector<int> A=adj; int f=fofG(A),b=bofG(A),p=pofG(A);
  for(int x=0;x<n;x++) for(int y=0;y<n;y++) if(x!=y && (A[x]>>y&1) && pc(A[x])==2 && pc(A[y])==2){
    int a=__builtin_ctz(A[x]&~(1<<y)); int bb=__builtin_ctz(A[y]&~(1<<x));
    if(a==bb || (A[a]>>bb&1) || a==y || bb==x) continue;
    if(x>y) continue; // unordered config
    sCfg++;
    // G' on V-{x,y} + ab
    vector<int> id(n,-1); int q=0; for(int v=0;v<n;v++) if(v!=x&&v!=y) id[v]=q++;
    vector<int> B2(q,0); for(int u=0;u<n;u++) if(id[u]>=0) for(int w=0;w<n;w++) if(id[w]>=0 && (A[u]>>w&1)) B2[id[u]]|=1<<id[w];
    B2[id[a]]|=1<<id[bb]; B2[id[bb]]|=1<<id[a];
    bool con=connectedM(B2,(1<<q)-1); int f2=fofG(B2),b2=bofG(B2),p2=pofG(B2);
    if(!con || p>p2+1 || b>b2+2 || f2+2>f) sFail++;
  }}
// ---------- mode X
long long xInst=0,xFail=0;
void modeX(){
  int full=(1<<n)-1;
  for(int U=0;U<=full;U++) if(acyclic(adj,U)){
    int rest=full&~U;
    for(int D=rest;;D=(D-1)&rest){
      bool ind=true; for(int d=0;d<n;d++) if((D>>d&1)&&(adj[d]&D)){ind=false;break;}
      if(ind){
        for(int R=U;;R=(R-1)&U){ bool ok=true; for(int d=0;d<n;d++) if((D>>d&1)&&pc(adj[d]&R)>1){ok=false;break;}
          if(ok){ xInst++; if(!acyclic(adj,R|D)) xFail++; }
          if(!R)break; }
      }
      if(!D)break; }
  }}
// ---------- mode H
long long hGraphs=0,hFam=0,hHPfail=0,hP1inst=0,hP1fail=0,hConjFail=0,hCritMis=0;
bool P1fam(const vector<int>&Aset,int v){ // Aset: masks over vertices; edge choice per set, linear forest, deg v<=1
  int k=Aset.size(); vector<vector<pair<int,int>>> opts(k);
  for(int t=0;t<k;t++) for(int x=0;x<n;x++) if(Aset[t]>>x&1) for(int y=x+1;y<n;y++) if(Aset[t]>>y&1) opts[t].push_back({x,y});
  vector<int> deg(n,0); vector<int> par(n); iota(par.begin(),par.end(),0);
  set<pair<int,int>> used;
  function<int(int)> find=[&](int z){while(par[z]!=z) z=par[z]; return z;};
  function<bool(int)> rec=[&](int t)->bool{ if(t==k) return true;
    for(auto e:opts[t]){ int x=e.first,y=e.second; if(deg[x]>=2||deg[y]>=2) continue; if((x==v&&deg[x]>=1)||(y==v&&deg[y]>=1)) continue;
      int rx=find(x),ry=find(y); if(rx==ry) continue; if(used.count(e)) continue;
      int sv=par[rx]; par[rx]=ry; deg[x]++;deg[y]++; used.insert(e);
      if(rec(t+1)) {par[rx]=sv;deg[x]--;deg[y]--;used.erase(e); return true;}
      par[rx]=sv; deg[x]--;deg[y]--; used.erase(e);} return false;};
  return rec(0);}
bool HPfam(const vector<int>&Aset,int ground){ for(int S=ground;;S=(S-1)&ground){ int c=0; for(int a:Aset) if(pc(a&~S)<=1) c++; if(c>pc(S)) return false; if(!S)break;} return true;}
void modeH(){
  hGraphs++; int full=(1<<n)-1;
  vector<int> col(n,-1); col[0]=0; vector<int> q{0}; for(size_t i=0;i<q.size();i++){int u=q[i]; for(int w=0;w<n;w++) if((adj[u]>>w&1)&&col[w]<0){col[w]=col[u]^1;q.push_back(w);}}
  int f=fofG(adj), p=pofG(adj); if(p+n+1>2*f) hConjFail++;
  for(int U=0;U<=full;U++) if(pc(U)==f && acyclic(adj,U)){
    for(int i=0;i<2;i++){
      vector<int> Aset; for(int t=0;t<n;t++) if(!(U>>t&1) && col[t]==i) Aset.push_back(adj[t]&U);
      hFam++;
      if(!HPfam(Aset,U)){ hHPfail++; continue; }
      for(int v=0;v<n;v++) if(U>>v&1){ hP1inst++; if(!P1fam(Aset,v)) hP1fail++; }
      // criticality: tight witness exists <=> deleting b destroys HP
      for(size_t t=0;t<Aset.size();t++) for(int b=0;b<n;b++) if(Aset[t]>>b&1){
        vector<int> A2=Aset; A2[t]&=~(1<<b); bool destroys=!HPfam(A2,U);
        bool wit=false; for(int S=U;;S=(S-1)&U){ if(!(S>>b&1) && pc(Aset[t]&~S)==2){ int c=0; for(int a:Aset) if(pc(a&~S)<=1) c++; if(pc(S)<=c){wit=true;break;} } if(!S)break; }
        if(destroys!=wit) hCritMis++; }
    }
  }}
// ---------- mode B
long long bPairs=0,bFail=0,bIrr=0,bMono=0,bF2=0; map<int,long long> irrByN;
vector<pair<int,int>> E;
int lMbest; vector<int> dg; vector<int> par;
int findp(int z){while(par[z]!=z) z=par[z]; return z;}
// max linear forest containing forced edges (bitmask over E)
void lrec(size_t i,int cnt,unsigned long long forced){
  if(cnt+(int)(E.size()-i)<=lMbest) return; if(i==E.size()){ lMbest=cnt; return; }
  int x=E[i].first,y=E[i].second; bool can = dg[x]<2&&dg[y]<2 && findp(x)!=findp(y);
  if(can){ int rx=findp(x),ry=findp(y); par[rx]=ry; dg[x]++;dg[y]++; lrec(i+1,cnt+1,forced); par[rx]=rx; dg[x]--;dg[y]--; }
  if(!(forced>>i&1ULL)) lrec(i+1,cnt,forced);
}
int lM(unsigned long long forced){ // returns -1 if forced not a linear forest (cannot happen for matching)
  dg.assign(n,0); par.resize(n); iota(par.begin(),par.end(),0); lMbest=-1; lrec(0,0,forced);
  return lMbest;}
// contraction by matching (bitmask over E), simple graph
vector<int> contract(const vector<int>&A,unsigned long long Mmask,int dropEdge){
  vector<int> rep(n); iota(rep.begin(),rep.end(),0);
  for(size_t i=0;i<E.size();i++) if(Mmask>>i&1ULL){ rep[E[i].second]=E[i].first; }
  vector<int> id(n,-1); int q=0; for(int v=0;v<n;v++) if(rep[v]==v) id[v]=q++;
  vector<int> H(q,0);
  for(size_t i=0;i<E.size();i++){ if((Mmask>>i&1ULL) || (int)i==dropEdge) continue; int a=id[rep[E[i].first]], b=id[rep[E[i].second]]; if(a!=b){H[a]|=1<<b;H[b]|=1<<a;} }
  return H;}
bool twoConn(){ if(n<3) return false; int full=(1<<n)-1; if(!connectedM(adj,full)) return false; for(int v=0;v<n;v++) if(!connectedM(adj,full&~(1<<v))) return false; return true;}
void modeB(){
  E.clear(); for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(adj[i]>>j&1) E.push_back({i,j});
  int m=E.size(); bool tc=twoConn();
  // enumerate matchings
  vector<unsigned long long> Ms; function<void(size_t,int,unsigned long long)> gen=[&](size_t i,int used,unsigned long long mm){ if(i==E.size()){Ms.push_back(mm);return;} gen(i+1,used,mm); int x=E[i].first,y=E[i].second; if(!(used>>x&1)&&!(used>>y&1)) gen(i+1,used|1<<x|1<<y,mm|1ULL<<i);};
  gen(0,0,0);
  map<unsigned long long,int> tauM;
  for(auto M:Ms) tauM[M]=tauOf(contract(adj,M,-1));
  for(auto M:Ms){
    bPairs++; int tau=tauM[M]; int l=lM(M); if(l<2*tau+1) bFail++;
    for(int i=0;i<m;i++) if(M>>i&1ULL){ int l2=lM(M&~(1ULL<<i)); if(l<l2-2) bMono++; if(tauM[M&~(1ULL<<i)]<tau) bF2++; }
    // irreducible: 2-connected, (b) every non-M edge e: tau((G'-e)/M)=tau-1, (c) every M edge: tau(G'/(M-e))=tau
    if(!tc) continue; bool irr=true;
    for(int i=0;i<m&&irr;i++){ if(M>>i&1ULL){ if(tauM[M&~(1ULL<<i)]!=tau) irr=false; } else { if(tauOf(contract(adj,M,i))!=tau-1) irr=false; } }
    if(irr){ bIrr++; irrByN[n]++; }
  }}

// ---------- mode I : input must be 2-connected bipartite (geng -Cb). irreducible pairs only, then BM-minus on them
long long iPairs=0,iIrr=0,iFail=0,iMinMargin=1000;
int tauK(const vector<int>&A,int lo){ int N=A.size(); int full=(1<<N)-1; for(int k=max(lo,0);k<=N;k++){ for(int m=0;m<=full;m++) if(pc(m)==k && acyclic(A,full&~m)) return k;} return N;}
void modeI(){
  E.clear(); for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(adj[i]>>j&1) E.push_back({i,j});
  int m=E.size();
  vector<unsigned long long> Ms; function<void(size_t,int,unsigned long long)> gen=[&](size_t i,int used,unsigned long long mm){ if(i==E.size()){Ms.push_back(mm);return;} gen(i+1,used,mm); int x=E[i].first,y=E[i].second; if(!(used>>x&1)&&!(used>>y&1)) gen(i+1,used|1<<x|1<<y,mm|1ULL<<i);};
  gen(0,0,0);
  unordered_map<unsigned long long,int> tauM; for(auto M:Ms) tauM[M]=tauK(contract(adj,M,-1),0);
  for(auto M:Ms){ iPairs++; int tau=tauM[M]; bool irr=true;
    for(int i=0;i<m&&irr;i++) if(M>>i&1ULL){ if(tauM[M&~(1ULL<<i)]!=tau) irr=false; }
    for(int i=0;i<m&&irr;i++) if(!(M>>i&1ULL)){ if(tauK(contract(adj,M,i),tau-1)!=tau-1) irr=false; }
    if(!irr) continue; iIrr++; int l=lM(M); if(l<2*tau+1) iFail++; iMinMargin=min(iMinMargin,(long long)(l-2*tau-1)); }
}
int main(int argc,char**argv){
  char mode=argv[1][0]; string s;
  while(getline(cin,s)){ if(s.empty()||s[0]=='>') continue; parse(s);
    if(mode=='S') modeS(); else if(mode=='X') modeX(); else if(mode=='H') modeH(); else if(mode=='B') modeB(); else if(mode=='I') modeI(); }
  if(mode=='S') printf("S: configs=%lld failures=%lld\n",sCfg,sFail);
  if(mode=='X') printf("X: instances=%lld failures=%lld\n",xInst,xFail);
  if(mode=='H') printf("H: graphs=%lld (G,U,colour) families=%lld HPfail=%lld P1 instances=%lld P1fail=%lld conj(p+n+1<=2f) fail=%lld crit-witness mismatches=%lld\n",hGraphs,hFam,hHPfail,hP1inst,hP1fail,hConjFail,hCritMis);
  if(mode=='I') printf("I: pairs=%lld irreducible=%lld BMminus fail=%lld min margin=%lld\n",iPairs,iIrr,iFail,iMinMargin);
  if(mode=='B') printf("B: pairs=%lld BMminus fail=%lld  l_M<l_{M-e}-2: %lld  F2 fail: %lld  irreducible=%lld\n",bPairs,bFail,bMono,bF2,bIrr);
}
