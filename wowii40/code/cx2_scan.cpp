// cx2_scan: filter for geng output (n<=16).  Prints every 2-connected graph with p > scat:
//   "D n f b p scat bip h2 slack g6"   and at the end a summary line "SUM total nontraceable dom".
// Fast path: a cheap DFS finds a Hamiltonian path for most graphs (then p=1 <= scat, skip).
#include "cx2_lib.h"
static long budget; static u32 fullm;
static bool dfs(int v,u32 vis){ if(vis==fullm) return true; if(--budget<0) return false; u32 cand=adj[v]&~vis;
  // dead-end pruning: at most one unvisited vertex (other than via v) may have <=1 unvisited/v neighbours ... keep simple: Warnsdorff order
  while(cand){ int best=-1,bd=99; for(u32 t=cand;t;t&=t-1){int u=__builtin_ctz(t); int d=__builtin_popcount(adj[u]&~vis); if(d<bd){bd=d;best=u;}} cand&=~(1u<<best); if(dfs(best,vis|(1u<<best))) return true; if(budget<0) return false; }
  return false; }
int main(){ static char line[256]; long tot=0,nt=0,dom=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; if(!readg6(line)) continue; tot++; fullm=(1u<<n)-1;
    int s=0,sd=99; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<sd){sd=d;s=v;}}
    budget=150; if(dfs(s,1u<<s)) continue;
    evalP(); if(P==1) continue; nt++;
    if(evalScat(P)>=P) continue; if(!twoconn()) continue; dom++;
    evalFB(true); evalH2();
    printf("D %d %d %d %d %d %d %d %d %s\n",n,F,B,P,SC,BIP,H2OK,2*F-B-P-1,line); }
  printf("SUM %ld %ld %ld\n",tot,nt,dom); }
