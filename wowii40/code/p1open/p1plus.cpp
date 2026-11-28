// p1plus.cpp: P1+ (surplus form / Berge form): ANY number k of labels on n points, f(J) >= |J|-1 for all J  ==> rainbow (Berge) Hamiltonian path from every v.
// Also counts systems with no star-subfamily of exactly n-1 labels (where P1+ is not a formal consequence of P1).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16];
long long cstar=0,fail=0,noexact=0;
bool starmask(u32 use){ u32 full=(1u<<n)-1; for(u32 J=1;J<=full;J++){ int s=__builtin_popcount(J); if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(((use>>t)&1)&&__builtin_popcount(A[t]&J)>=2)c++; if(c<s-1) return false;} return true;}
static unsigned char seen[1<<6][6][1<<9];
bool ham(int a){ memset(seen,0,sizeof(seen)); vector<array<int,3>> st; st.push_back({1<<a,a,0}); seen[1<<a][a][0]=1;
  while(!st.empty()){ auto [vis,e,us]=st.back(); st.pop_back(); if(vis==(1<<n)-1) return true;
    for(int t=0;t<k;t++) if(!((us>>t)&1) && ((A[t]>>e)&1)){ u32 m=A[t]&~vis; while(m){int b=__builtin_ctz(m); m&=m-1; int nv=vis|(1<<b), nu=us|(1<<t); if(!seen[nv][b][nu]){seen[nv][b][nu]=1; st.push_back({nv,b,nu});} } } }
  return false; }
void process(){ if(!starmask((1u<<k)-1))return; cstar++;
  for(int v=0;v<n;v++) if(!ham(v)){fail++; printf("P1+FAIL v=%d:",v); for(int t=0;t<k;t++)printf(" %x",A[t]); puts("");}
  bool ex=false; for(u32 m=0;m<(1u<<k)&&!ex;m++) if(__builtin_popcount(m)==n-1&&starmask(m))ex=true; if(!ex)noexact++; }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=atoi(argv[2]); for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d k=%d star(surplus)=%lld P1+fail=%lld no-exact-star-subfamily=%lld\n",n,k,cstar,fail,noexact); }
