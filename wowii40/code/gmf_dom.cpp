// gmf_dom: tests Gallai-Milgram-type forest statements on bipartite graphs with p = 2 (graph6 stdin, n<=16),
// intended for the H1 domain (2-connected bipartite, p > scattering number), where no exhaustive data existed.
// For every minimum path cover {P,Q} (as a vertex partition {S, V-S}, both traceable):
//   GM   : exists induced forest F with |F∩P| >= floor(|P|/2)+1, |F∩Q| >= floor(|Q|/2)+1 and 2|F| >= n+p+1
//   GM3  : the same F can be chosen to contain the 4 ends, for EVERY choice of Hamiltonian paths of G[S], G[V-S]
//   GMst : GM with F an induced STAR forest
// UNIV  : ONE induced forest F, 2|F| >= n+p+1, satisfying the per-path condition for all minimum covers at once.
// Output per graph: n p f st #covers and the number of covers failing GM / GM3 / GMst, and UNIV yes/no.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static unsigned reach[1<<16]; static unsigned Rs[16][1<<16]; static unsigned char isf[1<<16];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool isstar(unsigned S){ for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(__builtin_popcount(nb)>=2){ for(unsigned q=nb;q;q&=q-1){int u=__builtin_ctz(q); if(__builtin_popcount(adj[u]&S)>=2) return false;}}} return true; }
int main(){ char line[128]; long tot=0,bad=0;
  while(fgets(line,128,stdin)){
    n=line[0]-63; if(n>16) continue; for(int i=0;i<n;i++)adj[i]=0; int k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if((byte>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    unsigned full=(1u<<n)-1;
    reach[0]=0; for(unsigned S=1;S<=full;S++){ if(!(S&(S-1))){reach[S]=S;continue;} unsigned r=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&adj[v]) r|=1u<<v;} reach[S]=r; }
    if(reach[full]){ printf("SKIP p=1 %s",line); continue; }
    bool p2=false; for(unsigned S=1;S<full;S+=2) if(reach[S]&&reach[full^S]){p2=true;break;}
    if(!p2){ printf("SKIP p>=3 %s",line); continue; }
    for(int s=0;s<n;s++){ for(unsigned S=0;S<=full;S++){ if(!((S>>s)&1)){Rs[s][S]=0;continue;} if(S==(1u<<s)){Rs[s][S]=S;continue;} unsigned r=0; for(unsigned t=S&~(1u<<s);t;t&=t-1){int v=__builtin_ctz(t); if(Rs[s][S^(1u<<v)]&adj[v]) r|=1u<<v;} Rs[s][S]=r; } }
    int f=0,st=0; vector<unsigned> maxF, maxSt; 
    for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); isf[S]=(S==0||edges(S)==c-comps(S))?1:0; if(isf[S]&&isstar(S)) isf[S]=3; if(isf[S]&&c>f)f=c; if(isf[S]==3&&c>st)st=c; }
    for(unsigned S=1;S<=full;S++){ if(!isf[S]) continue; bool mx=true, mxs=true; for(unsigned t=full&~S;t;t&=t-1){ unsigned T=S|(t&-t); if(isf[T]) mx=false; if(isf[T]==3) mxs=false; } if(mx) maxF.push_back(S); if(isf[S]==3&&mxs) maxSt.push_back(S); }
    int need=(n+2+1+1)/2; // ceil((n+p+1)/2), p=2
    long ncov=0,fGM=0,fGM3=0,fGMst=0; vector<unsigned> covers;
    for(unsigned S=1;S<full;S+=2){ if(!(reach[S]&&reach[full^S])) continue; ncov++; covers.push_back(S); unsigned Q=full^S; int a=__builtin_popcount(S)/2+1, b=__builtin_popcount(Q)/2+1;
      vector<unsigned> ok; for(unsigned F:maxF) if(__builtin_popcount(F&S)>=a&&__builtin_popcount(F&Q)>=b&&__builtin_popcount(F)>=need) ok.push_back(F);
      if(ok.empty()) fGM++;
      bool okst=false; for(unsigned F:maxSt) if(__builtin_popcount(F&S)>=a&&__builtin_popcount(F&Q)>=b&&__builtin_popcount(F)>=need){okst=true;break;} if(!okst) fGMst++;
      bool g3=true; for(int s=0;s<n&&g3;s++){ if(!((S>>s)&1)) continue; for(unsigned tt=Rs[s][S];tt&&g3;tt&=tt-1){ int t=__builtin_ctz(tt); if(t<s) continue;
          for(int s2=0;s2<n&&g3;s2++){ if(!((Q>>s2)&1)) continue; for(unsigned t2=Rs[s2][Q];t2&&g3;t2&=t2-1){ int tq=__builtin_ctz(t2); if(tq<s2) continue; unsigned E=(1u<<s)|(1u<<t)|(1u<<s2)|(1u<<tq); bool found=false; for(unsigned F:ok) if((F&E)==E){found=true;break;} if(!found) g3=false; } } } }
      if(!g3) fGM3++; }
    bool univ=false; for(unsigned F:maxF){ if(__builtin_popcount(F)<need) continue; bool all=true; for(unsigned S:covers){ unsigned Q=full^S; if(__builtin_popcount(F&S)<__builtin_popcount(S)/2+1||__builtin_popcount(F&Q)<__builtin_popcount(Q)/2+1){all=false;break;} } if(all){univ=true;break;} }
    tot++; if(fGM||fGM3||fGMst||!univ) bad++;
    printf("n=%d p=2 f=%d st=%d need=%d covers=%ld failGM=%ld failGM3=%ld failGMst=%ld UNIV=%d %s",n,f,st,need,ncov,fGM,fGM3,fGMst,(int)univ,line);
  }
  printf("TOTAL %ld graphs, %ld with some failure\n",tot,bad);
}
