#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
#define PC __builtin_popcount
int main(){ string s; map<int,int> h; while(getline(cin,s)){ if(s.empty())continue; int n=s[0]-63; u32 adj[24]={0}; int k=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=s[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
  // p assumed 2 (H1-domain file); star forest: every vertex of deg>=2 in mask has all nbrs of deg 1 => then acyclic automatically? (cycle vertices have deg>=2 adjacent to deg>=2) yes.
  int st=0; for(u32 m=1;m<(1u<<n);m++){ if(PC(m)<=st)continue; bool ok=true; for(u32 t=m;t&&ok;t&=t-1){int v=__builtin_ctz(t); u32 nb=adj[v]&m; if(PC(nb)>=2) for(u32 q=nb;q;q&=q-1) if(PC(adj[__builtin_ctz(q)]&m)>=2){ok=false;break;} } if(ok)st=PC(m);} h[2*st-(n+2+1)]++; }
  for(auto&kv:h)printf("2st-(n+p+1)=%d : %d graphs\n",kv.first,kv.second); }
