// konig_tight1.cpp (one-sided: T inside one colour class, U inside the other): tight-FVS decomposition test for CAPH.
// For bipartite G, min FVS T, U subset F with HYP(U) (every FVS R: |R&U| <= 2(|R|-tau)+1):
//  tight R: FVS with |R&U| = 2(|R|-tau)+1  (weight tau-1/2). T'=T-R, S=R-T, T''=T&R.
//  ONEPORT(R): exists linear forest L' in H[T' u F]: deg(t)=2 (t in T'), deg(b)<=cap(b) (b in S), total degree outside S == 1.
// Reports, over all (G,T,U) having at least one tight R: #instances where no tight R is ONEPORT, #tight R not ONEPORT.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n; u32 adj[32]; int T[32],nt; u32 Fm,Sm,Um; int outdeg;
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
int degv[32],comp[32]; bool found; int TT[32],ntt;
inline int capv(int b){ if((Sm>>b)&1) return ((Um>>b)&1)?1:2; return 1; }
void rec(int i){ if(found)return; if(i==ntt){ if(outdeg==1)found=true; return;}
  int t=TT[i]; int nb[32],k=0; u32 m=adj[t]&Fm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<capv(a))nb[k++]=a;}
  for(int x=0;x<k&&!found;x++)for(int y=x+1;y<k&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int o=(!((Sm>>a)&1))+(!((Sm>>b)&1)); if(outdeg+o>1)continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++; outdeg+=o; rec(i+1);
    outdeg-=o; degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
int main(int argc,char**argv){ int maxUonly=argc>1; char buf[256]; long long ninst=0,nTight=0,badR=0,instNone=0,instAll=0,noTight=0; int sh=0,sh2=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; u32 full=(1u<<n)-1; if(acyc(full))continue;
    vector<u32> fvs; int tau=n; for(u32 t=1;t<=full;t++) if(acyc(full&~t)){fvs.push_back(t);tau=min(tau,__builtin_popcount(t));}
    int col[32]; for(int i=0;i<n;i++)col[i]=-1; for(int s0=0;s0<n;s0++)if(col[s0]<0){col[s0]=0; vector<int>q{s0}; for(size_t h=0;h<q.size();h++){int a=q[h];u32 m=adj[a];while(m){int b=__builtin_ctz(m);m&=m-1;if(col[b]<0){col[b]=1-col[a];q.push_back(b);}}}}
    u32 c0=0; for(int i=0;i<n;i++)if(col[i]==0)c0|=1u<<i;
    for(u32 tm:fvs) if(__builtin_popcount(tm)==tau && ((tm&c0)==tm||(tm&c0)==0)){ Fm=full&~tm; u32 Bm=((tm&c0)==tm)?(full&~c0):c0; nt=0; for(int v=0;v<n;v++)if((tm>>v)&1)T[nt++]=v;
      for(u32 U=Bm;;U=(U-1)&Bm){ Um=U;
        bool hyp=true; vector<u32> tight; for(u32 R:fvs){ int d=__builtin_popcount(R&U)-2*(__builtin_popcount(R)-tau)-1; if(d>0){hyp=false;break;} if(d==0)tight.push_back(R);}
        if(hyp){
          bool isMax=true; if(maxUonly){ // U maximal: every x in F-U lies in a tight R
            for(int x=0;x<n&&isMax;x++)if(((Bm>>x)&1)&&!((U>>x)&1)){bool in=false; for(u32 R:tight)if((R>>x)&1){in=true;break;} if(!in)isMax=false;} }
          if(isMax && U!=Bm){ ninst++; if(tight.empty())noTight++; else { int good=0;
            for(u32 R:tight){ nTight++; Sm=R&Fm; ntt=0; for(int i=0;i<nt;i++)if(!((R>>T[i])&1))TT[ntt++]=T[i];
              found=false; outdeg=0; for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0);
              if(found)good++; else {badR++; if(sh++<6)printf("R-NOT-ONEPORT %s T=%x U=%x R=%x\n",buf,tm,U,R);} }
            if(!good){instNone++; if(sh2++<8)printf("INST-NONE %s T=%x U=%x ntight=%zu\n",buf,tm,U,tight.size());}
            if(good==(int)tight.size())instAll++; } } }
        if(U==0)break; } }}
  printf("instances=%lld noTight=%lld tightR=%lld notOneport=%lld instNoGoodR=%lld instAllGood=%lld\n",ninst,noTight,nTight,badR,instNone,instAll);
}
