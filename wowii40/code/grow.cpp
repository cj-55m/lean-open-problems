// grow: reads bipartite connected graph6 seeds (n<=17). For each seed generates mutants:
//  mode e: flip one cross pair (add/remove edge);  mode v: add a new vertex adjacent to a random/all subsets (size 2..3) of one side.
// Keeps mutants that are 2-connected, bipartite and have p > sc (H1 class); prints
//  "G n p sc f st slack slackST graph6".  usage: ./grow e|v|V < seeds
// (mode V: new vertex with all neighbour subsets of size 2..4)
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[20];
static unsigned reach[1<<18]; static signed char cov[1<<18];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
string g6(){ string s; s+=(char)(n+63); int k=0,cur=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ cur=(cur<<1)|((adj[i]>>j)&1); if(++k%6==0){s+=(char)(cur+63);cur=0;} } if(k%6){cur<<=(6-k%6); s+=(char)(cur+63);} return s; }
void eval(){ unsigned full=(1u<<n)-1; if(comps(full)!=1) return;
  for(int v=0;v<n;v++) if(comps(full^(1u<<v))!=1) return;
  reach[0]=0; for(unsigned S=1;S<=full;S++){ if(!(S&(S-1))){reach[S]=S;continue;} unsigned r=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; }
  if(reach[full]) return;
  int sc=-99; for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int v=comps(S)-(n-c); if(v>sc) sc=v; }
  // quick: p>=2; if sc>=2 need full p
  if(sc>=2 && n>16) return; // large n: only handle sc=1 quickly
  int p; bool two=false; for(unsigned S=1;S<full;S+=2) if(reach[S]&&reach[full^S]){two=true;break;}
  if(two) p=2; else { cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(reach[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;} p=cov[full]; }
  if(p<=sc) return;
  int f=0,st=0; for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c<=st) continue; if(edges(S)!=c-comps(S)) continue; if(c>f)f=c;
      bool star=true; for(unsigned t=S;t&&star;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(__builtin_popcount(nb)>=2){ for(unsigned q=nb;q;q&=q-1){int u=__builtin_ctz(q); if(__builtin_popcount(adj[u]&S)>=2){star=false;break;}}}} if(star) st=c; }
  for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); if(c>f&&edges(S)==c-comps(S))f=c;}
  printf("G %d %d %d %d %d %d %d %s\n",n,p,sc,f,st,2*f-n-p-1,2*st-n-p-1,g6().c_str()); }
int main(int argc,char**argv){ char mode=argv[1][0]; char line[128]; mt19937 rng(argc>2?atoi(argv[2]):1);
  while(fgets(line,128,stdin)){
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; unsigned A=1,seen=1,fr=1; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&~seen; seen|=nb; fr|=nb; if(!((A>>v)&1)) A|=nb;}
    unsigned B=full^A;
    if(mode=='s'){ eval(); continue; }
    if(mode=='e'){ for(int u=0;u<n;u++) if((A>>u)&1) for(int v=0;v<n;v++) if((B>>v)&1){ adj[u]^=1u<<v; adj[v]^=1u<<u; eval(); adj[u]^=1u<<v; adj[v]^=1u<<u; } }
    else if(mode=='p'){ if(n>=17) continue; int nn=n; int x=nn,y=nn+1; // add adjacent pair x (side A), y (side B); x gets 1..2 nbrs in B, y gets 1..2 nbrs in A
      vector<unsigned> TB,TA; for(unsigned T=B;T;T=(T-1)&B){int c=__builtin_popcount(T); if(c>=1&&c<=2)TB.push_back(T);} for(unsigned T=A;T;T=(T-1)&A){int c=__builtin_popcount(T); if(c>=1&&c<=2)TA.push_back(T);}
      for(unsigned T1:TB)for(unsigned T2:TA){ n=nn+2; adj[x]=T1|(1u<<y); adj[y]=T2|(1u<<x); for(unsigned t=T1;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<x; for(unsigned t=T2;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<y; eval();
        for(unsigned t=T1;t;t&=t-1)adj[__builtin_ctz(t)]&=~(1u<<x); for(unsigned t=T2;t;t&=t-1)adj[__builtin_ctz(t)]&=~(1u<<y); adj[x]=adj[y]=0; n=nn; } }
    else { if(n>=17) continue; int nn=n; for(int side=0;side<2;side++){ unsigned X=side?A:B; int maxk=(mode=='V')?4:3;
        for(unsigned T=X;T;T=(T-1)&X){ int c=__builtin_popcount(T); if(c<2||c>maxk) continue; if(mode=='v' && c==3 && (rng()%4)) continue;
          n=nn+1; adj[nn]=T; for(unsigned t=T;t;t&=t-1) adj[__builtin_ctz(t)]|=1u<<nn; eval(); for(unsigned t=T;t;t&=t-1) adj[__builtin_ctz(t)]&=~(1u<<nn); adj[nn]=0; n=nn; } } }
  }
}
