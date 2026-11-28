// reroute.cpp (R3): test (i) "cycle opening by single re-routings".
// Input: genbg k m graphs (first k vertices = T). For every HP family: enumerate ALL degree-<=2 systems (2-subset e_t of A_t for each t, deg(b)<=2;
// with option v: additionally deg(v)<=1 for each prescribed v in turn). cyc = number of cycles of (B,{e_t}).
// Move = replace ONE endpoint of ONE e_t (one T-B edge re-routed), result again a valid system.
// GOOD = systems from which a zero-cycle system is reachable by moves that never increase cyc. Reports
// withv=2: v not capped, potential = cyc + [deg(v)=2] (penalty mode)
//   strictLocalMin : systems with cyc>0 and no single move to smaller cyc
//   trapped        : systems with cyc>0 not GOOD (no monotone route to a path system)
// usage: reroute k [withv=0] [maxstates=3000000]
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef unsigned long long u64; typedef long long ll;
int n,k,mB; u32 adj[32]; int capG[32];
vector<pair<int,int>> prs[8]; vector<u64> st; vector<unsigned char> cy; unordered_map<u64,int> id;
int cur[8],dg[32]; int PV=-1;
int cycles(const int*c){ int par[32]; for(int i=0;i<mB;i++)par[i]=i; int cc=0; for(int t=0;t<k;t++){int a=prs[t][c[t]].first,b=prs[t][c[t]].second; while(par[a]!=a)a=par[a]; while(par[b]!=b)b=par[b]; if(a==b)cc++; else par[a]=b;} return cc;}
u64 enc(const int*c){u64 e=0; for(int t=0;t<k;t++)e=e*32+c[t]; return e;}
ll maxst;
bool gen(int t){ if(t==k){ if((ll)st.size()>=maxst)return false; st.push_back(enc(cur)); cy.push_back(cycles(cur)+((PV>=0&&dg[PV]==2)?1:0)); return true;}
  for(int i=0;i<(int)prs[t].size();i++){int a=prs[t][i].first,b=prs[t][i].second; if(dg[a]>=capG[a]||dg[b]>=capG[b])continue; dg[a]++;dg[b]++;cur[t]=i; bool r=gen(t+1); dg[a]--;dg[b]--; if(!r)return false;} return true;}
int main(int argc,char**argv){ k=atoi(argv[1]); int withv=argc>2?atoi(argv[2]):0; maxst=argc>3?atoll(argv[3]):3000000; char buf[256];
  ll ng=0,nh=0,inst=0,skipped=0,totst=0,slm=0,trapped=0,instSLM=0,instTrap=0,noacyc=0; int shown=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; mB=n-k; bool hyp=true; u32 A[8]; for(int t=0;t<k;t++)A[t]=adj[t]>>k;
    for(u32 S=0;S<(1u<<mB)&&hyp;S++){int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~S)<=1)c++; if(c>__builtin_popcount(S))hyp=false;}
    if(!hyp)continue; nh++;
    for(int t=0;t<k;t++){prs[t].clear(); for(int a=0;a<mB;a++)if((A[t]>>a)&1)for(int b=a+1;b<mB;b++)if((A[t]>>b)&1)prs[t].push_back({a,b});}
    for(int v=-1;v<(withv?mB:0);v++){ if(withv&&v<0)continue; for(int b=0;b<mB;b++){capG[b]=2;dg[b]=0;} if(v>=0&&withv==1)capG[v]=1; PV=(withv==2)?v:-1;
      st.clear();cy.clear(); if(!gen(0)){skipped++;continue;} inst++; totst+=st.size(); id.clear(); id.reserve(st.size()*2); for(size_t i=0;i<st.size();i++)id[st[i]]=i;
      int N=st.size(); vector<char> good(N,0); vector<int> q; bool any0=false; for(int i=0;i<N;i++)if(cy[i]==0){good[i]=1;q.push_back(i);any0=true;}
      if(!any0){noacyc++; printf("NO-ACYCLIC %s v=%d\n",buf,v); continue;}
      // neighbours on the fly
      auto nbrs=[&](int i,vector<int>&out){ out.clear(); int c[8]; u64 e=st[i]; for(int t=k-1;t>=0;t--){c[t]=e%32;e/=32;}
        for(int t=0;t<k;t++){ int a=prs[t][c[t]].first,b=prs[t][c[t]].second; int old=c[t]; for(int j=0;j<(int)prs[t].size();j++){ if(j==old)continue; int a2=prs[t][j].first,b2=prs[t][j].second;
            if(!(a2==a||a2==b||b2==a||b2==b))continue; c[t]=j; auto it=id.find(enc(c)); if(it!=id.end())out.push_back(it->second);} c[t]=old; } };
      vector<int> nb; ll s1=0,s2=0;
      for(size_t h=0;h<q.size();h++){int g=q[h]; nbrs(g,nb); for(int j:nb) if(!good[j]&&cy[j]>=cy[g]){good[j]=1;q.push_back(j);} }
      for(int i=0;i<N;i++) if(cy[i]>0){ nbrs(i,nb); bool dn=false; for(int j:nb)if(cy[j]<cy[i]){dn=true;break;} if(!dn)s1++; if(!good[i])s2++; }
      slm+=s1;trapped+=s2; if(s1)instSLM++; if(s2){instTrap++; if(shown++<40){ printf("TRAPPED %s v=%d states=%d trapped=%lld sets:",buf,v,N,s2); for(int t=0;t<k;t++)printf(" %x",A[t]); 
          for(int i=0;i<N;i++) if(cy[i]>0&&!good[i]){ int c[8]; u64 e=st[i]; for(int t=k-1;t>=0;t--){c[t]=e%32;e/=32;} printf(" | example cyc=%d:",cy[i]); for(int t=0;t<k;t++)printf(" %d-%d",prs[t][c[t]].first,prs[t][c[t]].second); break;} printf("\n");} }
    } }
  printf("k=%d m=%d withv=%d graphs=%lld HP=%lld instances=%lld skipped(too many states)=%lld states=%lld noAcyclic=%lld | strictLocalMin states=%lld (instances %lld) | TRAPPED states=%lld (instances %lld)\n",k,n-k,withv,ng,nh,inst,skipped,totst,noacyc,slm,instSLM,trapped,instTrap); }
