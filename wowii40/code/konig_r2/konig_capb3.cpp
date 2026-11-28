// konig_capb3.cpp : as konig_capb2 but the maximal-U / tight-set statistics only for instances with H=G[T,B] connected on T u N(T).
// bipartite G=(A,B) (g6 stdin, both orientations of the colour classes), T subset A ANY FVS of G (F=G-T forest), U subset B.
//  HYPB(U): every FVS R of G with R subset T u B has 2|R|-|R&U| >= 2|T|-1.     (weights 1/2 on U, 1 elsewhere, >= |T|-1/2)
//  FEAS(U): linear forest L in G[T u B], deg(t)=2 all t in T, deg(u)<=1 all u in U.
//  CAPH_B: HYPB => FEAS.
//  For HYPB-maximal U != B: tight R (equality, R subset T u B); T'=T-R, S=R&B, T''=T&R;
//   ONEPORT(R): L' in G[T' u B]: deg(t)=2 (t in T'), deg(b)<=cap(b) on S, total degree outside S == 1.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n; u32 adj[32]; int T[32],nt; u32 Fm,Sm,Um,Bm; int outdeg;
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
int degv[32],comp[32]; bool found; int TT[32],ntt; vector<char> feas; int mode;
inline int capv(int b){ if((Sm>>b)&1) return ((Um>>b)&1)?1:2; return 1; }
void rec(int i){ if(found)return; if(i==ntt){ if(outdeg==1)found=true; return;}
  int t=TT[i]; int nb[32],k=0; u32 m=adj[t]&Bm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<capv(a))nb[k++]=a;}
  for(int x=0;x<k&&!found;x++)for(int y=x+1;y<k&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int o=(!((Sm>>a)&1))+(!((Sm>>b)&1)); if(outdeg+o>1)continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++; outdeg+=o; rec(i+1);
    outdeg-=o; degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
void recall(int i){ if(i==nt){u32 ni=0; for(int v=0;v<n;v++)if(((Bm>>v)&1)&&degv[v]<=1)ni|=1u<<v; feas[ni]=1; return;}
  int t=T[i]; int nb[32],k=0; u32 m=adj[t]&Bm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<2)nb[k++]=a;}
  for(int x=0;x<k;x++)for(int y=x+1;y<k;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++; recall(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
int main(int argc,char**argv){ char buf[256]; long long nConn=0,nT=0,nHyp=0,capFail=0,nMax=0,nTight=0,badR=0,instNone=0,nonMinT=0,coreInst=0; int sh=0,sh1=0,sh2=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; u32 full=(1u<<n)-1; if(acyc(full))continue;
    int col[32]; for(int i=0;i<n;i++)col[i]=-1; for(int s0=0;s0<n;s0++)if(col[s0]<0){col[s0]=0; vector<int>q{s0}; for(size_t h=0;h<q.size();h++){int a=q[h];u32 m=adj[a];while(m){int b=__builtin_ctz(m);m&=m-1;if(col[b]<0){col[b]=1-col[a];q.push_back(b);}}}}
    u32 c0=0; for(int i=0;i<n;i++)if(col[i]==0)c0|=1u<<i;
    vector<u32> fvs; int tau=n; for(u32 t=1;t<=full;t++) if(acyc(full&~t)){fvs.push_back(t);tau=min(tau,__builtin_popcount(t));}
    for(int side=0;side<2;side++){ u32 Am=side?(full&~c0):c0; Bm=full&~Am;
      for(u32 tm:fvs) if((tm&Am)==tm){ int ts=__builtin_popcount(tm);
        // quick necessary: HYPB(empty): no FVS R subset T u B smaller than T
        vector<u32> rel; bool ok=true; for(u32 R:fvs) if((R&(tm|Bm))==R){ if(__builtin_popcount(R)<ts){ok=false;break;} rel.push_back(R);} if(!ok)continue;
        nT++; if(ts>tau)nonMinT++; Fm=full&~tm; nt=0; for(int v=0;v<n;v++)if((tm>>v)&1)T[nt++]=v;
        feas.assign(1u<<n,0); for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} recall(0);
        for(int v=0;v<n;v++) if((Bm>>v)&1) for(u32 s=Bm;;s=(s-1)&Bm){ if(feas[s]&&((s>>v)&1))feas[s&~(1u<<v)]=1; if(s==0)break;}
        // hyp for all U
        vector<char> hypU(1u<<n,0);
        for(u32 U=Bm;;U=(U-1)&Bm){ bool hyp=true; for(u32 R:rel) if(__builtin_popcount(R&U)>2*(__builtin_popcount(R)-ts)+1){hyp=false;break;} hypU[U]=hyp;
          if(hyp){nHyp++; if(!feas[U]){capFail++; if(sh++<10)printf("CAPHB-FAIL %s T=%x U=%x\n",buf,tm,U);} } if(U==0)break; }
        u32 NT=0; for(int i=0;i<nt;i++)NT|=adj[T[i]]; NT&=Bm;
        { int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
          for(int i=0;i<nt;i++){u32 m=adj[T[i]]&Bm; while(m){int b=__builtin_ctz(m);m&=m-1;p[f(b)]=f(T[i]);}}
          bool conn=true; for(int i=1;i<nt;i++) if(f(T[i])!=f(T[0]))conn=false; if(!conn)continue; nConn++; }
        for(u32 U=NT;;U=(U-1)&NT){ if(hypU[U]&&U!=NT){ bool isMax=true; u32 rest=NT&~U; while(rest){int x=__builtin_ctz(rest);rest&=rest-1; if(hypU[U|(1u<<x)]){isMax=false;break;}}
            if(isMax){ nMax++; Um=U; int good=0,nt2=0; bool core=false;
              for(u32 R:rel) if(__builtin_popcount(R&U)==2*(__builtin_popcount(R)-ts)+1){ nTight++; nt2++; Sm=R&Bm; ntt=0; for(int i=0;i<nt;i++)if(!((R>>T[i])&1))TT[ntt++]=T[i];
                 if(ntt==nt)core=true;
                 found=false; outdeg=0; for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0);
                 if(found)good++; else {badR++; if(sh1++<8)printf("R-NOT-ONEPORT %s T=%x U=%x R=%x\n",buf,tm,U,R);} }
              if(core)coreInst++;
              if(!good){instNone++; if(sh2++<8)printf("INST-NONE %s T=%x U=%x ntight=%d\n",buf,tm,U,nt2);} } }
          if(U==0)break; }
      } }
  }
  printf("Hconn=%lld ",nConn); printf("(G,T)=%lld (nonminT=%lld) hypU=%lld CAPHBfail=%lld | maxU=%lld tightR=%lld notOneport=%lld instNoGoodR=%lld instWithCoreR(T''empty)=%lld\n",nT,nonMinT,nHyp,capFail,nMax,nTight,badR,instNone,coreInst);
}
