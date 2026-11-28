// konig_var.cpp (R2 konig-fvs). Reads graph6 (bipartite graphs) on stdin.
// For every vertex subset T with F=G-T a forest, classifies T:
//   MIN  : |T| = tau(G)
//   PAIR : pairwise hypothesis H_b: every t has 2 nbrs in one tree of F, and for all t!=t', x in F:
//          G[F-x+t+t'] + edge tt' has a cycle   (<=> T is a min FVS of G + clique on T)
//   IMIN : inclusion-minimal FVS
// and tests conclusions (T-T edges never used):
//   RADO : forest in H=G[T,F] with deg 2 at every t   (Rado condition, all T' subset T)
//   K0   : linear forest in H with deg 2 at every t
//   K    : K0 plus one F-edge, still a linear forest
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
int n; u32 adj[32];
int T[32],nt; u32 Tm,Fm;
bool acyc(u32 keep, int ea=-1,int eb=-1){ // induced on keep (+ extra edge ea-eb)
  int p[32]; for(int i=0;i<n;i++)p[i]=i;
  auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  if(ea>=0 && !((adj[ea]>>eb)&1)){int a=f(ea),b=f(eb); if(a==b)return false; p[a]=b;}
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}}
  return true;
}
bool gK0,gK; int degv[32],comp[32]; long long nodes;
bool finalK(){ for(int a=0;a<n;a++) if(((Fm>>a)&1)&&degv[a]<2){u32 m=adj[a]&Fm&~((2u<<a)-1);
   while(m){int b=__builtin_ctz(m);m&=m-1; if(degv[b]<2&&comp[a]!=comp[b])return true;}} return false;}
void rec(int i){
  if(gK) return; nodes++;
  if(i==nt){gK0=true; if(finalK())gK=true; return;}
  // choose t with fewest available nbrs among remaining: simple static order
  int t=T[i]; int nb[32],k=0; u32 m=adj[t]&Fm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<2)nb[k++]=a;}
  for(int x=0;x<k&&!gK;x++)for(int y=x+1;y<k&&!gK;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++;
    rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
void runK(){ gK0=gK=false; for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} 
  // order T by F-degree ascending
  sort(T,T+nt,[&](int a,int b){return __builtin_popcount(adj[a]&Fm)<__builtin_popcount(adj[b]&Fm);});
  rec(0);}
bool rado(){ for(u32 s=1;s<(1u<<nt);s++){ u32 tm=0,nm=0;int k=0; for(int i=0;i<nt;i++)if((s>>i)&1){tm|=1u<<T[i];nm|=adj[T[i]]&Fm;k++;}
    // components of H[tm U nm] using only T-F edges
    int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
    for(int i=0;i<nt;i++)if((s>>i)&1){int t=T[i];u32 m=adj[t]&Fm;while(m){int a=__builtin_ctz(m);m&=m-1;p[f(a)]=f(t);}}
    int c=0; u32 all=tm|nm; for(int v=0;v<n;v++)if(((all>>v)&1)&&f(v)==v)c++;
    if(__builtin_popcount(nm)-c<k)return false;} return true;}
bool pairhyp(){ // H_b
  // tree labels of F
  int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++)if((Fm>>a)&1){u32 m=adj[a]&Fm;while(m){int b=__builtin_ctz(m);m&=m-1;p[f(a)]=f(b);}}
  for(int i=0;i<nt;i++){ if(acyc(Fm|(1u<<T[i])))return false; }
  for(int i=0;i<nt;i++)for(int j=i+1;j<nt;j++){u32 base=Fm|(1u<<T[i])|(1u<<T[j]);
    for(int x=0;x<n;x++)if((Fm>>x)&1){ if(acyc(base&~(1u<<x),T[i],T[j]))return false; }}
  return true;}
int main(int argc,char**argv){
  int mode=argc>1?atoi(argv[1]):0; // 0: only MIN ; 1: all classes
  char buf[256]; long long cnt[3][2]={{0}},fr[3]={0},f0[3]={0},fk[3]={0}; int shown[3][3]={{0}}; long long ng=0;
  const char*cn[3]={"MIN","PAIR","IMIN"};
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    ng++; u32 full=(1u<<n)-1; int tau=n; vector<u32> fvs;
    for(u32 t=1;t<=full;t++){ if(t>full)break; if(acyc(full&~t)){fvs.push_back(t); tau=min(tau,__builtin_popcount(t));}}
    if(acyc(full))continue;
    for(u32 tm:fvs){ int sz=__builtin_popcount(tm); bool cls[3]; cls[0]=(sz==tau);
      if(mode==0&&!cls[0])continue;
      Tm=tm;Fm=full&~tm;nt=0;for(int v=0;v<n;v++)if((tm>>v)&1)T[nt++]=v;
      cls[1]=cls[2]=false;
      if(mode==1){ cls[1]=pairhyp(); cls[2]=true; for(int i=0;i<nt;i++) if(acyc(Fm|(1u<<T[i]))){cls[2]=false;break;} }
      if(!cls[0]&&!cls[1]&&!cls[2])continue;
      bool r=rado(); runK();
      for(int c=0;c<3;c++)if(cls[c]){cnt[c][0]++; 
        if(!r){fr[c]++; if(shown[c][0]++<3){buf[strcspn(buf,"\n")]=0;printf("%s RADO-FAIL %s T=%x\n",cn[c],buf,tm);}}
        if(!gK0){f0[c]++; if(shown[c][1]++<3){buf[strcspn(buf,"\n")]=0;printf("%s K0-FAIL %s T=%x\n",cn[c],buf,tm);}}
        if(!gK){fk[c]++; if(shown[c][2]++<3){buf[strcspn(buf,"\n")]=0;printf("%s K-FAIL %s T=%x\n",cn[c],buf,tm);}}}
    }}
  for(int c=0;c<3;c++)printf("%s pairs=%lld radoFail=%lld K0fail=%lld Kfail=%lld\n",cn[c],cnt[c][0],fr[c],f0[c],fk[c]);
  printf("graphs=%lld\n",ng);
}
