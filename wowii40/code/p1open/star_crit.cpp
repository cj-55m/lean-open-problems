// star_crit.cpp: enumerate critical (incidence-minimal) star-systems on n points with n-1 labels, up to isomorphism.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16];
bool star(const u32*X){ u32 full=(1u<<n)-1; for(u32 J=1;J<=full;J++){int s=__builtin_popcount(J); if(s<2)continue; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(X[t]&J)>=2)c++; if(c<s-1)return false;} return true;}
set<vector<u32>> seen;
vector<u32> canon(){ vector<int> p(n); iota(p.begin(),p.end(),0); vector<u32> best;
  do{ vector<u32> c(k); for(int t=0;t<k;t++){u32 m=0; for(int i=0;i<n;i++) if((A[t]>>i)&1) m|=1u<<p[i]; c[t]=m;} sort(c.begin(),c.end()); if(best.empty()||c<best)best=c; }while(next_permutation(p.begin(),p.end()));
  return best; }
long long ncrit=0;
void process(){ if(!star(A))return; u32 X[16]; memcpy(X,A,sizeof(A));
  for(int t=0;t<k;t++){ u32 m=A[t]; while(m){int b=__builtin_ctz(m); m&=m-1; X[t]=A[t]&~(1u<<b); if(star(X))return; X[t]=A[t];} }
  ncrit++; auto c=canon(); if(seen.insert(c).second){ for(u32 x:c){ printf("{"); for(int i=0;i<n;i++) if((x>>i)&1)printf("%d",i); printf("} ");} puts(""); } }
void rec(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; rec(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  rec(0,0); printf("n=%d critical labelled=%lld iso=%zu\n",n,ncrit,seen.size()); }
