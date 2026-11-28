// Exhaustive checker for WOWII 40. Reads graph6 on stdin (e.g. from nauty geng -c n).
// For each graph: f, b, p, sc = max_S c(G-S)-|S|, 2-connected?, bipartite?, H2cond.
// Aggregates histogram of slack = 2f-(p+b+1) per class; prints min-slack examples.
// classes: ALL, H1 (2conn bip, p>sc), H2 (2conn nonbip, p>sc, every max bip B has p(G[B])<p(G))
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned char hp[1<<14][14]; static bool ham[1<<14]; static int cov[1<<14]; static unsigned char cc[1<<14]; static bool isb[1<<14], isf[1<<14];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int main(int argc,char**argv){
  int verbose = argc>1? atoi(argv[1]):0;
  map<pair<string,int>,long> hist; map<string,int> mn; long cnt=0; string line;
  while(getline(cin,line)){
    if(line.empty()||line[0]=='>') continue;
    n=line[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1; int f=0,b=0,sc=-99; cc[0]=0;
    for(unsigned S=1;S<=full;S++){int c=__builtin_popcount(S); cc[S]=comps(S); isf[S]=(edges(S)==c-cc[S]); isb[S]=bip(S); if(isf[S]&&c>f)f=c; if(isb[S]&&c>b)b=c;}
    for(unsigned S=0;S<full;S++){ int v=cc[full^S]-__builtin_popcount(S); if(v>sc)sc=v; }
    for(unsigned S=1;S<=full;S++){ ham[S]=false; for(int v=0;v<n;v++){ hp[S][v]=0; if(!((S>>v)&1)) continue; unsigned T=S^(1u<<v); if(!T){hp[S][v]=1;} else { for(unsigned t=adj[v]&T;t;t&=t-1){int u=__builtin_ctz(t); if(hp[T][u]){hp[S][v]=1;break;}} } if(hp[S][v]) ham[S]=true; } }
    cov[0]=0;
    for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(ham[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
    int p=cov[full]; int sl=2*f-(p+b+1);
    bool twoc = n>=3; for(int v=0;v<n&&twoc;v++) if(cc[full^(1u<<v)]!=1) twoc=false;
    bool bp=isb[full];
    vector<string> cls; cls.push_back("ALL");
    if(twoc) cls.push_back(bp?"2C-BIP":"2C-NONBIP");
    if(twoc && bp && p>sc) cls.push_back("H1");
    if(twoc && !bp && p>sc){ bool ok=true; for(unsigned S=1;S<=full&&ok;S++) if(isb[S]&&__builtin_popcount(S)==b && cov[S]>=p) ok=false; if(ok) cls.push_back("H2"); else cls.push_back("2C-NONBIP-p>sc"); }
    cnt++;
    for(auto&c:cls){ hist[{c,sl}]++; if(!mn.count(c)||sl<mn[c]||(verbose&&sl==mn[c]&&c!="ALL"&&c[0]=='H')){ mn[c]=min(sl,mn.count(c)?mn[c]:99); printf("[%s] n=%d slack=%d f=%d b=%d p=%d sc=%d g6=%s\n",c.c_str(),n,sl,f,b,p,sc,line.c_str()); } }
    if(sl<0){printf("COUNTEREXAMPLE %s\n",line.c_str());}
  }
  printf("TOTAL %ld\n",cnt); string last="";
  for(auto&kv:hist){ if(kv.first.first!=last){ if(last!="")printf("\n"); last=kv.first.first; printf("%s:",last.c_str()); } printf(" %d:%ld",kv.first.second,kv.second);} printf("\n");
}
