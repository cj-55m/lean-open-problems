// konig_l32.cpp (need = ceil(3tau/2); NBevery-fail = some min FVS T whose T-edge-free linear forests have < ceil(3tau/2) edges): all graphs from stdin (g6). tau, oct. For each min FVS T:
//  m_T  = max edges of a linear forest L of G with no edge inside T
//  ms_T = same, with the extra demand: at most oct vertices t of T have deg_L(t) < 2
// NBsome/NBevery: m_T >= 2tau-oct+1 for some/every T ; SATsome/SATevery likewise for ms_T.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n; u32 adj[32]; int ea[64],eb[64],m; u32 Tm; int oc; int best,bestS; int deg[32],par[32];
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 mm=adj[a]&keep&~((2u<<a)-1);
    while(mm){int b=__builtin_ctz(mm); mm&=mm-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
bool bip(u32 keep){int col[32]; for(int i=0;i<n;i++)col[i]=-1; for(int s=0;s<n;s++)if(((keep>>s)&1)&&col[s]<0){col[s]=0; vector<int>q{s}; for(size_t h=0;h<q.size();h++){int a=q[h];u32 mm=adj[a]&keep;while(mm){int b=__builtin_ctz(mm);mm&=mm-1;if(col[b]<0){col[b]=1-col[a];q.push_back(b);}else if(col[b]==col[a])return false;}}} return true;}
int fnd(int x){while(par[x]!=x)x=par[x];return x;}
void rec(int i,int cnt){ if(cnt+(m-i)<=min(best,bestS))return;
  if(i==m){ if(cnt>best)best=cnt; int bad=0; for(int v=0;v<n;v++)if(((Tm>>v)&1)&&deg[v]<2)bad++; if(bad<=oc&&cnt>bestS)bestS=cnt; return;}
  int a=ea[i],b=eb[i];
  if(deg[a]<2&&deg[b]<2){int ra=fnd(a),rb=fnd(b); if(ra!=rb){par[ra]=rb;deg[a]++;deg[b]++; rec(i+1,cnt+1); deg[a]--;deg[b]--;par[ra]=ra;}}
  rec(i+1,cnt);}
int main(){ char buf[256]; long long ng=0,fs=0,fe=0,ss=0,se=0,conj=0; int sh=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; u32 full=(1u<<n)-1; if(acyc(full))continue; ng++;
    int tau=n; oc=n; vector<u32> fv; for(u32 t=0;t<=full;t++){int k=__builtin_popcount(t); if(k<oc&&bip(full&~t))oc=k; if(k<=tau&&acyc(full&~t)){ if(k<tau){tau=k;fv.clear();} fv.push_back(t);} }
    int need=(3*tau+1)/2; bool anyN=false,allN=true,anyS=false,allS=true;
    for(u32 tm:fv){ Tm=tm; m=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(((adj[a]>>b)&1)&&!(((tm>>a)&1)&&((tm>>b)&1))){ea[m]=a;eb[m]=b;m++;}
      best=bestS=-1; for(int v=0;v<n;v++){deg[v]=0;par[v]=v;} rec(0,0);
      if(best>=need)anyN=true; else allN=false; if(bestS>=need)anyS=true; else allS=false; }
    if(!anyN){fs++; if(sh++<4)printf("NBsome-FAIL %s tau=%d oct=%d\n",buf,tau,oc);} if(!allN){fe++; if(sh++<8)printf("NBevery-FAIL %s tau=%d oct=%d\n",buf,tau,oc);}
    if(!anyS)ss++; if(!allS)se++; }
  printf("graphs(tau>=1)=%lld NBsome-fail=%lld NBevery-fail=%lld SATsome-fail=%lld SATevery-fail=%lld\n",ng,fs,fe,ss,se);
}
