// cx2_h2min: descend from a graph satisfying ALL H2 hypotheses (2-connected, non-bipartite, p > scat, every maximum induced
// bipartite B has p(G[B]) < p(G)) to smaller ones: BFS over one-step reductions (vertex deletion, edge contraction, and
// "delete vertex + add one edge between two of its neighbours"), keeping only graphs that still satisfy all H2 hypotheses.
// usage: cx2_h2min maxgraphs seed < seeds.g6    prints "H2 n p scat f b slack g6" for every H2 graph reached (labelled, no iso-dedup
//        beyond exact graph6 string), smallest first exploration (priority queue on n).
#include "cx2_lib.h"
static bool isH2(){ u32 full=(1u<<n)-1; if(n<3||comps(full)!=1) return false; if(bipf(full)) return false; if(!twoconn()) return false; evalP(); if(P==1) return false; if(evalScat(P)>=P) return false; evalFB(true); return evalH2(); }
int main(int argc,char**argv){ long maxg=atol(argv[1]); mt19937_64 rng(argc>2?atoll(argv[2]):1); static char line[4096]; set<string> seen; priority_queue<pair<int,string>,vector<pair<int,string>>,greater<pair<int,string>>> pq;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue; if(isH2()){ string s=g6str(); if(seen.insert(s).second){ pq.push({n,s}); printf("H2 %d %d %d %d %d %d %s\n",n,P,SC,F,B,2*F-B-P-1,s.c_str()); } } }
  long done=0; int minn=99;
  while(!pq.empty()&&done<maxg){ auto top=pq.top(); pq.pop(); done++; readg6(top.second.c_str()); int n0=n; u32 a0[32]; for(int i=0;i<n0;i++)a0[i]=adj[i];
    auto tryit=[&](){ string s=g6str(); if(seen.count(s)) return; seen.insert(s); if(isH2()){ pq.push({n,s}); if(n<minn)minn=n; printf("H2 %d %d %d %d %d %d %s\n",n,P,SC,F,B,2*F-B-P-1,s.c_str()); fflush(stdout);} };
    auto build=[&](int del,int mergeInto,int ea,int eb){ // delete vertex del; if mergeInto>=0 its neighbours are added to mergeInto (contraction); optional extra edge ea-eb (old labels)
      int id[32],c=0; for(int i=0;i<n0;i++) id[i]= (i==del)?-1:c++; n=n0-1; for(int i=0;i<n;i++)adj[i]=0;
      for(int i=0;i<n0;i++) if(i!=del) for(u32 t=a0[i];t;t&=t-1){int u=__builtin_ctz(t); if(u!=del) adj[id[i]]|=1u<<id[u]; }
      if(mergeInto>=0) for(u32 t=a0[del];t;t&=t-1){int u=__builtin_ctz(t); if(u!=mergeInto){ adj[id[mergeInto]]|=1u<<id[u]; adj[id[u]]|=1u<<id[mergeInto]; } }
      if(ea>=0){ adj[id[ea]]|=1u<<id[eb]; adj[id[eb]]|=1u<<id[ea]; } };
    for(int v=0;v<n0;v++){ build(v,-1,-1,-1); tryit();
      for(u32 t=a0[v];t;t&=t-1){int u=__builtin_ctz(t); build(v,u,-1,-1); tryit(); }
      for(u32 t=a0[v];t;t&=t-1){int u=__builtin_ctz(t); for(u32 q=t&(t-1);q;q&=q-1){int w=__builtin_ctz(q); if(!((a0[u]>>w)&1)){ build(v,-1,u,w); tryit(); } } } }
  }
  printf("SUM explored=%ld seen=%zu min_n=%d queue_left=%zu\n",done,seen.size(),minn,pq.size()); }
