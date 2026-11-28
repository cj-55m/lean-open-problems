// peel_kt.cpp -- R2 peel-critical: T-structured peeling (*_T).   (owner: peel-critical agent)
// Input: graph6, connected bipartite graphs, n <= 16.  For every minimum FVS T and every vertex v, search a path X = x_1..x_k from v with
//   (i)  no two consecutive vertices of X in T;
//   (ii) tau(G-X) = tau(G) - |T cap X|  (T-X stays a MINIMUM fvs of G-X);
//   (iii) one of: (a) X = V and (last notin T or k==1);
//                 (b) (last notin T or k==1) and |X|-1+c'(G-X) >= 2|T cap X|+1;
//                 (c) last has a neighbour u notin X, u notin T, and |X|+c'(G-X) >= 2|T cap X|+1.
// Such X + Claim KV on the components of G-X gives Claim KV for (G,T,v)  (lemmas/peel_KV_reduction.md).
// With env PEEL_DETACHED=1 additionally allows a DETACHED path Q (v notin Q, both ends notin T, (i),(ii), |Q|+c'(G-Q) >= 2|T cap Q|+2):
//   then l(G,T,v) >= |Q|-1 + l(G-Q,T-Q,v) >= 2tau+1 (Lemma KV7).
// Prints FAIL lines for triples (G,T,v) with no such X; histogram of shortest |X|.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
int n; u32 adj[20], full; vector<signed char> fT; int tau; u32 Tm; int vstart; int found; 
bool readg6(const string&s){ if(s.empty()||s[0]=='>') return false; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=1,bit=5; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int c=s[k]-63; if((c>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;k++;} } full=(1u<<n)-1; return true;}
int ntc(u32 R){ int cc=0; u32 rem=R; while(rem){u32 seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nb=adj[v]&R&~seen; seen|=nb; fr|=nb;} rem&=~seen; if(seen&(seen-1))cc++;} return cc; }
bool check(u32 X,int last,int k){ u32 R=full^X; int kT=__builtin_popcount(X&Tm); bool lastT=(Tm>>last)&1;
  if(!R) return (!lastT||k==1);
  if(fT[R]!=__builtin_popcount(R)-(tau-kT)) return false;
  int c=ntc(R);
  if((!lastT||k==1) && k-1+c>=2*kT+1) return true;
  if((adj[last]&R&~Tm) && k+c>=2*kT+1) return true;
  return false; }
bool dfs(u32 X,int last,int k,int depth){ if(k==depth) return check(X,last,k);
  bool lastT=(Tm>>last)&1; u32 cand=adj[last]&~X; if(lastT) cand&=~Tm;
  for(u32 t=cand;t;t&=t-1){ int y=__builtin_ctz(t); if(dfs(X|(1u<<y),y,k+1,depth)) return true; } return false; }
bool check2(u32 X,int last,int k){ u32 R=full^X; if((Tm>>last)&1) return false; int kT=__builtin_popcount(X&Tm);
  if(fT[R]!=__builtin_popcount(R)-(tau-kT)) return false; return k+ntc(R)>=2*kT+2; }
bool dfs2(u32 X,int last,int k,int depth){ if(k==depth) return check2(X,last,k);
  bool lastT=(Tm>>last)&1; u32 cand=adj[last]&~X&~(1u<<vstart); if(lastT) cand&=~Tm;
  for(u32 t=cand;t;t&=t-1){ int y=__builtin_ctz(t); if(dfs2(X|(1u<<y),y,k+1,depth)) return true; } return false; }
int main(int argc,char**argv){ bool det=getenv("PEEL_DETACHED")!=NULL; long ndet=0; int maxdepth = argc>1?atoi(argv[1]):99; string s; long cnt=0,nT=0,trip=0,fails=0,gv=0,noex=0; map<int,long> hl; int printed=0;
  while(getline(cin,s)){ if(!readg6(s)) continue; size_t N=(size_t)1<<n; fT.assign(N,0);
    for(u32 S=1;S<=full;S++){ int c=__builtin_popcount(S); int f=-1; for(u32 t=S;t;t&=t-1){int x=__builtin_ctz(t); if(__builtin_popcount(adj[x]&S)<=1){ u32 Q=S^(1u<<x); if(fT[Q]==c-1) f=c; break; } }
      if(f<0){ f=0; for(u32 t=S;t;t&=t-1){u32 Q=S^(t&-t); if(fT[Q]>f)f=fT[Q];} } fT[S]=f; }
    tau=n-fT[full]; if(tau==0) continue; cnt++; vector<int> okv(n,0);
    for(Tm=1;Tm<=full;Tm++){ if(__builtin_popcount(Tm)!=tau||fT[full^Tm]!=n-tau) continue; nT++;
      for(int v=0;v<n;v++){ trip++; int got=0; for(int d=1;d<=min(n,maxdepth)&&!got;d++) if(dfs(1u<<v,v,1,d)) got=d;
        if(!got&&det){ vstart=v; for(int d=1;d<n&&!got;d++) for(int s0=0;s0<n&&!got;s0++){ if(s0==v||((Tm>>s0)&1)) continue; if(dfs2(1u<<s0,s0,1,d)){ got=100+d; ndet++; } } }
        if(!got){ fails++; if(printed++<200){ printf("FAIL v=%d inT=%d T=%x tau=%d n=%d %s\n",v,(int)((Tm>>v)&1),Tm,tau,n,s.c_str()); fflush(stdout);} } else { hl[got]++; okv[v]++; } } }
    for(int v=0;v<n;v++){ gv++; if(!okv[v]){ noex++; printf("NOEX v=%d tau=%d n=%d %s\n",v,tau,n,s.c_str()); } }
  }
  fprintf(stderr,"graphs(tau>=1) %ld (G,T) %ld triples %ld FAIL %ld | (G,v) %ld with NO T working %ld | shortest |X|:",cnt,nT,trip,fails,gv,noex); for(auto&kv:hl) fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr," | detached-needed %ld\n",ndet);
}
