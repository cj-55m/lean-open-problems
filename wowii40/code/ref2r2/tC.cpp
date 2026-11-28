#include "lib.h"
// Referee 2 (R2): class C_m (balanced bipartite m+m, f=m+1). stdin: g6 of graphs on 2m vertices; filters members itself.
// Checks: >=2 common nbrs, perfect matching, Lemma V, Lemma D2, Lemma GP, Lemma C (m<=5).
long long members=0,fail=0,cV=0,cD2=0,cGP=0,cGPnone=0,cC=0,cClift=0;
int fn(const G&g){ // fast f via degree<=1 peeling DP
  u32 N=1u<<g.n; static vector<unsigned char> acy; acy.assign(N,0); acy[0]=1; int best=0; for(u32 m=1;m<N;m++){ u32 x=m; bool ok=false; while(x){int v=__builtin_ctz(x);x&=x-1; if(pc(g.a[v]&m)<=1){ok=acy[m^(1u<<v)];break;}} acy[m]=ok; if(ok&&pc(m)>best)best=pc(m);} return best; }
// R[s][mask] = ends of Hamiltonian paths of mask starting at s
void hamtab(const G&g,vector<vector<u32>>&R){ int n=g.n; u32 N=1u<<n; R.assign(n,vector<u32>(N,0)); for(int s=0;s<n;s++){ auto&r=R[s]; r[1u<<s]=1u<<s; for(u32 m=1;m<N;m++){ if(!r[m])continue; u32 e=r[m]; while(e){int v=__builtin_ctz(e);e&=e-1; u32 x=g.a[v]&~m; while(x){int w=__builtin_ctz(x);x&=x-1; r[m|1u<<w]|=1u<<w;}} } } }
bool hamWithM(const G&g,const int*mate){ // Hamiltonian path containing all edges of perfect matching mate[]
  int n=g.n; u32 N=1u<<n, all=N-1; vector<u32> r(N,0); // r[mask] = ends; mask always union of M-edges; path enters edge at u, leaves at mate[u]
  for(int u=0;u<n;u++) r[(1u<<u)|(1u<<mate[u])]|=1u<<mate[u];
  for(u32 m=1;m<N;m++){ if(!r[m])continue; if(m==all) return true; u32 e=r[m]; while(e){int v=__builtin_ctz(e);e&=e-1; u32 x=g.a[v]&~m; while(x){int w=__builtin_ctz(x);x&=x-1; r[m|(1u<<w)|(1u<<mate[w])]|=1u<<mate[w];}} }
  return r[all]!=0; }
int main(int argc,char**argv){ string s; while(getline(cin,s)){ G g; if(s.empty()||s[0]=='#')continue; { size_t sp=s.find(' '); if(sp!=string::npos) s=s.substr(0,sp);} readg6(s,g); int n=g.n; if(n%2)continue; int m=n/2; u32 all=(1u<<n)-1;
  if(!connected(g,all)||!bipartite(g,all)) continue; int col[20]; { for(int i=0;i<n;i++)col[i]=-1; col[0]=0; vector<int> st{0}; while(!st.empty()){int v=st.back();st.pop_back(); u32 x=g.a[v]; while(x){int w=__builtin_ctz(x);x&=x-1; if(col[w]<0){col[w]=1-col[v];st.push_back(w);}}} }
  u32 X=0; for(int i=0;i<n;i++) if(!col[i])X|=1u<<i; if(pc(X)!=m) continue; if(fn(g)!=m+1) continue; members++; if(m<2) continue;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(col[a]==col[b]&&pc(g.a[a]&g.a[b])<2){fail++;printf("FAIL common %s\n",s.c_str());}
  vector<vector<u32>> R; hamtab(g,R); bool tr=false; for(int s0=0;s0<n;s0++) if(R[s0][all]) tr=true; if(!tr){fail++;printf("NONTRACEABLE member %s\n",s.c_str());}
  for(int x=0;x<n;x++) if(!col[x]) { u32 ny=g.a[x]; while(ny){int y=__builtin_ctz(ny);ny&=ny-1;
     // Lemma V
     G h=g; u32 A=g.a[y]&~(1u<<x), Bm=g.a[x]&~(1u<<y); for(int u=0;u<n;u++) if(A>>u&1){h.a[u]|=Bm;} for(int w=0;w<n;w++) if(Bm>>w&1){h.a[w]|=A;} G h2=delv(h,(1u<<x)|(1u<<y)); cV++; if(fn(h2)!=m){fail++;printf("FAIL LemmaV %s %d %d\n",s.c_str(),x,y);}
     // GP
     G d=delv(g,(1u<<x)|(1u<<y)); bool good=(fn(d)==m);
     if(good){ // Ham path in G-x-y from N(y)-x to N(x)-y (original labels): use R on g restricted
       u32 rest=all&~(1u<<x)&~(1u<<y); bool hp=false; u32 a=A; while(a){int x1=__builtin_ctz(a);a&=a-1; if(R[x1][rest]&Bm)hp=true;}
       // Ham cycle through xy in G: Ham path of G from x to y... equivalently path x1..y1 on rest (same thing) -> check via full path x -> y covering all
       bool cyc=(R[x][all]>>y&1); if(hp){cGP++; if(!cyc){fail++;printf("FAIL GP %s\n",s.c_str());}} else cGPnone++; }
  } }
  // D2
  for(int y=0;y<n;y++) if(pc(g.a[y])==2){ int x=__builtin_ctz(g.a[y]); int xp=__builtin_ctz(g.a[y]&~(1u<<x)); u32 cls=0; for(int i=0;i<n;i++) if(col[i]==col[y])cls|=1u<<i;
     cD2++; if((g.a[x]&cls)!=cls||(g.a[xp]&cls)!=cls){fail++;printf("FAIL D2(1) %s\n",s.c_str());}
     for(int del: {x,xp}){ G d=delv(g,(1u<<del)|(1u<<y)); if(fn(d)!=m){fail++;printf("FAIL D2(2) %s\n",s.c_str());}
       // (3): every Ham path of G* extends: check for every (start,end) pair realizable in G*, G has a Ham path (weaker: G traceable if G* traceable) -- and stronger: the explicit replacement works for any neighbour b of x on Q: needs x'b edge, i.e. (1).
       u32 rest=all&~(1u<<del)&~(1u<<y); bool trs=false; for(int s0=0;s0<n;s0++) if((rest>>s0&1)&&R[s0][rest])trs=true; if(trs&&!tr){fail++;printf("FAIL D2(3) %s\n",s.c_str());} }
  }
  // Lemma C for m<=5: all perfect matchings, all non-M edges
  if(m<=5){ int mate[20]; for(int i=0;i<n;i++)mate[i]=-1; function<void(int)> pm=[&](int v){ while(v<n&&mate[v]>=0)v++; if(v==n){ bool hm=hamWithM(g,mate);
        for(int x=0;x<n;x++) if(!col[x]){ u32 ny=g.a[x]; while(ny){int y=__builtin_ctz(ny);ny&=ny-1; if(mate[x]==y)continue; int xq=mate[y], yq=mate[x]; G h=g; h.a[xq]|=1u<<yq; h.a[yq]|=1u<<xq; int id[20],kk=0; for(int i=0;i<n;i++) if(i!=x&&i!=y) id[i]=kk++; G gc=delv(h,(1u<<x)|(1u<<y)); int mc[20]; for(int i=0;i<n;i++) if(i!=x&&i!=y){ int pr=(i==xq)?yq:(i==yq)?xq:mate[i]; mc[id[i]]=id[pr]; } cC++; if(hamWithM(gc,mc)){cClift++; if(!hm){fail++;printf("FAIL LemmaC %s\n",s.c_str());}} } }
        return; } u32 x=g.a[v]; while(x){int w=__builtin_ctz(x);x&=x-1; if(mate[w]>=0)continue; mate[v]=w;mate[w]=v; pm(v+1); mate[v]=mate[w]=-1;} };
     int cntpm=0; pm(0); (void)cntpm; }
 }
 printf("members=%lld V=%lld D2=%lld GP(fired)=%lld GP(good,nopath)=%lld C=%lld C(lift fired)=%lld FAIL=%lld\n",members,cV,cD2,cGP,cGPnone,cC,cClift,fail); }
