// hamlayer_U [verbose]: stdin = connected bipartite graphs (geng -c -b n), n<=16.
// U: for EVERY minimum path cover P of G (undirected) and both role assignments (X,Y) of the two colour classes:
//   orient each path (even path: start at its X-end; odd path: either end); "break pairs" = path edges traversed Y->X;
//   exists a choice of one vertex to delete from each break pair (keep all other vertices) giving an induced forest.
//   size = |Y| + #paths starting in X  (= a + e + x in excess notation).
// Ue: SOME minimum path cover works (for each role).
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; int col[16]; vector<pair<int,int>> E; int deg[16],par[16]; int target; long nG,failU,failUe,ncov; char buf[512]; int verbose; long printed;
bool anyOK[2], allOK[2]; vector<int> chosen;
bool acyclicSub(unsigned S){ bool ch=true; while(ch&&S){ch=false; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){S^=1u<<v;ch=true;}}} return S==0; }
int findp(int x){while(par[x]!=x)x=par[x];return x;}
void evalCover(){ ncov++; // build paths
  unsigned ladj[16]; for(int i=0;i<n;i++)ladj[i]=0; for(int id:chosen){ladj[E[id].first]|=1u<<E[id].second; ladj[E[id].second]|=1u<<E[id].first;}
  vector<vector<int>> paths; unsigned seen=0; for(int s=0;s<n;s++) if(!((seen>>s)&1) && __builtin_popcount(ladj[s])<=1){ vector<int> p; int v=s,prev=-1; while(true){p.push_back(v);seen|=1u<<v; unsigned nx=ladj[v]; if(prev>=0)nx&=~(1u<<prev); if(!nx)break; prev=v; v=__builtin_ctz(nx);} paths.push_back(p);} 
  for(int role=0;role<2;role++){ // X = colour 'role'
    // orientation options
    int np=paths.size(); vector<int> odd; for(int i=0;i<np;i++) if(paths[i].size()%2==1 && paths[i].size()>1) odd.push_back(i);
    bool found=false;
    for(unsigned om=0;om<(1u<<odd.size())&&!found;om++){ unsigned keep=(1u<<n)-1; vector<pair<int,int>> pairs;
      for(int i=0;i<np;i++){ vector<int> p=paths[i]; bool rev=false; if(p.size()%2==0){ if(col[p[0]]!=role)rev=true; } else { for(size_t t=0;t<odd.size();t++) if(odd[t]==i && ((om>>t)&1))rev=true; }
        if(rev)reverse(p.begin(),p.end()); for(size_t t=0;t+1<p.size();t++) if(col[p[t]]!=role) pairs.push_back({p[t],p[t+1]}); }
      int l=pairs.size(); for(unsigned c=0;c<(1u<<l)&&!found;c++){ unsigned S=keep; for(int t=0;t<l;t++) S&=~(1u<<(((c>>t)&1)?pairs[t].first:pairs[t].second)); if(acyclicSub(S))found=true; } }
    if(found)anyOK[role]=true; else { allOK[role]=false; if(verbose&&printed<verbose){printed++; char bb[512]; strcpy(bb,buf); bb[strcspn(bb," \n")]=0; printf("UFAIL %s role=%d paths:",bb,role); for(auto&p:paths){printf(" ["); for(int v:p)printf("%d%c",v,col[v]==role?'x':'y'); printf("]");} printf("\n");} } } }
void rec(int idx,int cnt){ if(cnt==target){evalCover();return;} if((int)E.size()-idx<target-cnt)return; if(idx==(int)E.size())return;
  int a=E[idx].first,b=E[idx].second; if(deg[a]<2&&deg[b]<2){int ra=findp(a),rb=findp(b); if(ra!=rb){ par[ra]=rb; deg[a]++;deg[b]++; chosen.push_back(idx); rec(idx+1,cnt+1); chosen.pop_back(); deg[a]--;deg[b]--; par[ra]=ra; } }
  rec(idx+1,cnt); }
static unsigned char mm[1<<16]; static unsigned short EE[1<<16];
int pathcover(){ unsigned N=1u<<n; mm[0]=0;EE[0]=0; for(unsigned S=1;S<N;S++){ int best=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); int d=(adj[v]&EE[U])? mm[U]:mm[U]+1; if(d<best){best=d;e=1u<<v;} else if(d==best) e|=1u<<v;} mm[S]=best;EE[S]=e; } return mm[N-1]; }
int main(int argc,char**argv){ verbose=argc>1?atoi(argv[1]):0;
  while(fgets(buf,512,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1; E.clear();
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;E.push_back({i,j});} }
    for(int i=0;i<n;i++)col[i]=-1; col[0]=0; vector<int> st={0}; while(!st.empty()){int v=st.back();st.pop_back(); for(unsigned t=adj[v];t;t&=t-1){int w=__builtin_ctz(t); if(col[w]<0){col[w]=1-col[v];st.push_back(w);}}}
    int pc=pathcover(); target=n-pc; for(int i=0;i<n;i++){deg[i]=0;par[i]=i;} anyOK[0]=anyOK[1]=false; allOK[0]=allOK[1]=true; chosen.clear(); rec(0,0);
    nG++; if(!allOK[0]||!allOK[1])failU++; if(!anyOK[0]||!anyOK[1])failUe++; }
  printf("graphs=%ld min covers=%ld | U fails (some min cover, some role, no structured forest)=%ld | Ue fails (no min cover works for some role)=%ld\n",nG,ncov,failU,failUe); }
