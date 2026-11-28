// hamlayer_Q m [verbose]: stdin genbg m m graphs (any, with or without -c). For each G with a perfect matching and EVERY PM M:
//   Q: pc(D_M) <= 2(f(G)-m)-1     (pc = min number of vertex-disjoint directed paths covering D_M; = min #M-alternating paths containing M covering G)
// Also checks reducibility of (G,M):
//   (a) contraction of a non-M edge x_i y_j (arc j->i): Gc = G - x_i - y_j + x_j y_i ; reducible if f(Gc) <= f(G)-1
//   (b) deletion of matched pair x_i,y_i with f(G-x_i-y_i) <= f(G)-2
//   (c) deletion of non-M edge e with f(G-e) = f(G)
// counts (G,M) pairs with Q failing, and pairs with no reduction (a),(b),(c)  [irreducible], split by slack = 2(f-m)-1-pc.
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16]; int part[8],ipart[16]; static unsigned char fmax_[1<<14];
int fOf(unsigned*ad,unsigned V){ // max induced forest inside vertex set V: brute over subsets of V (submask enumeration)
  int best=0; for(unsigned S=V;;S=(S-1)&V){ int pc=__builtin_popcount(S); if(pc>best){ unsigned R=S; bool ch=true; while(ch&&R){ch=false; for(unsigned t=R;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=ad[v]&R; if(!(nb&(nb-1))){R^=1u<<v;ch=true;}}} if(!R)best=pc; } if(!S)break; } return best; }
int pcD(unsigned*out,int mm){ // min path cover of digraph on mm vertices: dp over subsets
  static int best[1<<8]; static unsigned ends[1<<8]; unsigned N=1u<<mm; best[0]=0; ends[0]=0;
  for(unsigned S=1;S<N;S++){ int b=99; unsigned e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned U=S^(1u<<v); // v appended last: either extends a path ending at u with u->v, or new path
        bool ext=false; for(unsigned q=ends[U];q;q&=q-1) if((out[__builtin_ctz(q)]>>v)&1){ext=true;break;}
        int d=best[U]+(ext?0:1); if(d<b){b=d;e=1u<<v;} else if(d==b)e|=1u<<v; }
    best[S]=b; ends[S]=e; }
  return best[N-1]; }
// NOTE: ends[] heuristic (set of possible last vertices over optimal orders) is exact for "min paths with last vertex v" DP as in cx_minimal pathcover.
long nPM,failQ,irr; map<int,long> slackHist, irrHist; int fG; int verbose; char buf[512]; long irrPrinted=0;
void rec(int i,unsigned usedY){ if(i==m){ unsigned out[8]; for(int a=0;a<m;a++){out[a]=0; for(int b=0;b<m;b++) if(a!=b && ((adj[part[a]]>>b)&1)) out[a]|=1u<<b;}
    nPM++; int pc=pcD(out,m); int slack=2*(fG-m)-1-pc; slackHist[slack]++; if(slack<0)failQ++;
    for(int a=0;a<m;a++)ipart[part[a]]=a; bool red=false; unsigned ALL=(1u<<n)-1; unsigned ad[16];
    for(int x=0;x<m&&!red;x++)for(unsigned t=adj[x];t&&!red;t&=t-1){int y=__builtin_ctz(t); if(part[x]==y){ // (b)
          if(fOf(adj,ALL&~(1u<<x)&~(1u<<y))<=fG-2)red=true; continue; }
        // (c)
        memcpy(ad,adj,sizeof ad); ad[x]^=1u<<y; ad[y]^=1u<<x; if(fOf(ad,ALL)==fG){red=true;break;}
        // (a) contract: delete x,y ; add edge ipart[y] -- part[x]
        memcpy(ad,adj,sizeof ad); int x1=ipart[y], y1=part[x]; ad[x1]|=1u<<y1; ad[y1]|=1u<<x1; if(fOf(ad,ALL&~(1u<<x)&~(1u<<y))<=fG-1)red=true; }
    if(!red){irr++; irrHist[slack]++; if(verbose&&irrPrinted<verbose){irrPrinted++; buf[strcspn(buf," \n")]=0; printf("IRR %s f=%d pc=%d M=",buf,fG,pc); for(int a=0;a<m;a++)printf("%d-%d ",a,part[a]); printf("\n");} }
    return; }
  for(unsigned t=adj[i]&~usedY;t;t&=t-1){int y=__builtin_ctz(t); part[i]=y; rec(i+1,usedY|(1u<<y));} }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; verbose=argc>2?atoi(argv[2]):0; long G=0;
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    long before=nPM; fG=fOf(adj,(1u<<n)-1); rec(0,0); if(nPM>before)G++; }
  printf("m=%d graphs_with_PM=%ld (G,M)=%ld failQ=%ld irreducible=%ld\n slack hist:",m,G,nPM,failQ,irr); for(auto&h:slackHist)printf(" %d:%ld",h.first,h.second);
  printf("\n irreducible by slack:"); for(auto&h:irrHist)printf(" %d:%ld",h.first,h.second); printf("\n"); }
