// hamlayer_Wdel [verbose]: stdin connected bipartite graphs (n<=14).
// N*(H) = (|H| + p(H) + e*(H))/2, e* = max number of even-order paths over MINIMUM path covers of H (H any induced subgraph, maybe disconnected).
// W (conjecture): f(H) >= N*(H).   triv(H) = sum over components: (max class + 1) if it has an edge, 1 if isolated vertex.
// Test DEL: N*(G) <= max( triv(G), max_v N*(G-v) ).  Also check W directly (f >= N*) and report e*=0 graphs separately.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16]; int col[16];
static int dp[1<<14][14][2];
int Nstar(unsigned V){ // returns 2*N* = |V| + p + e*
  int k=__builtin_popcount(V); if(!k)return 0; int idx[16],cnt=0; unsigned a2[16]; for(unsigned t=V;t;t&=t-1)idx[cnt++]=__builtin_ctz(t);
  for(int i=0;i<k;i++){a2[i]=0; for(int j=0;j<k;j++) if((adj[idx[i]]>>idx[j])&1)a2[i]|=1u<<j;}
  unsigned N=1u<<k; const int INF=1e9; for(unsigned S=0;S<N;S++)for(int v=0;v<k;v++)dp[S][v][0]=dp[S][v][1]=INF;
  for(int v=0;v<k;v++)dp[1u<<v][v][1]=0;
  for(unsigned S=1;S<N;S++)for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); for(int par=0;par<2;par++){ int c=dp[S][v][par]; if(c>=INF)continue;
        for(unsigned u=a2[v]&~S;u;u&=u-1){int w=__builtin_ctz(u); int&d=dp[S|(1u<<w)][w][1-par]; if(c<d)d=c;}
        int c2=c+100-(par==0?1:0); unsigned low=(~S)&(N-1); if(low){ int w=__builtin_ctz(low); // canonical: next path starts at lowest uncovered vertex
          int&d=dp[S|(1u<<w)][w][1]; if(c2<d)d=c2; } } }
  int best=INF; for(int v=0;v<k;v++)for(int par=0;par<2;par++){int c=dp[N-1][v][par]; if(c<INF){c+=100-(par==0?1:0); best=min(best,c);} }
  int p=(best+99)/100; int e=p*100-best; return k+p+e; }
int triv(unsigned V){ int tot=0; unsigned left=V; while(left){ int s=__builtin_ctz(left); unsigned comp=1u<<s,fr=comp; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; unsigned nw=adj[v]&V&~comp; comp|=nw;fr|=nw;} left&=~comp;
    int c0=0,c1=0; for(unsigned t=comp;t;t&=t-1){ if(col[__builtin_ctz(t)])c1++; else c0++; } tot+= (c0+c1==1)?1:max(c0,c1)+1; } return tot; }
static unsigned char acyc[1<<14];
int fOf(){ unsigned N=1u<<n; acyc[0]=1; int best=0; for(unsigned S=1;S<N;S++){ int leaf=-1; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){leaf=v;break;}} acyc[S]= leaf>=0 ? acyc[S^(1u<<leaf)] : 0; if(acyc[S]) best=max(best,(int)__builtin_popcount(S)); } return best; }
int main(int argc,char**argv){ int verbose=argc>1?atoi(argv[1]):0; char buf[512]; long G=0,failW=0,failDel=0,e0=0,e0tight=0,printed=0; map<int,long> gap;
  while(fgets(buf,512,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    for(int i=0;i<n;i++)col[i]=-1; col[0]=0; vector<int> st={0}; while(!st.empty()){int v=st.back();st.pop_back(); for(unsigned t=adj[v];t;t&=t-1){int w=__builtin_ctz(t); if(col[w]<0){col[w]=1-col[v];st.push_back(w);}}}
    unsigned ALL=(1u<<n)-1; int NS=Nstar(ALL); int f=fOf(); G++; if(2*f<NS)failW++; gap[2*f-NS]++;
    int best=2*triv(ALL); for(int v=0;v<n&&best<NS;v++) best=max(best,Nstar(ALL&~(1u<<v)));
    if(best<NS){failDel++; if(verbose&&printed<verbose){printed++; buf[strcspn(buf,"\n")]=0; printf("DELFAIL %s 2N*=%d best=%d f=%d\n",buf,NS,best,f);} } }
  printf("graphs=%ld failW=%ld failDEL=%ld | 2f-2N* hist:",G,failW,failDel); for(auto&h:gap)printf(" %d:%ld",h.first,h.second); printf("\n"); }
