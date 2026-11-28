// konig_caph.cpp: test CAPH. Bipartite G (g6 stdin), every min FVS T, F=G-T, every U subset V(F):
//  HYP(U): every FVS R of G has |R cap U| <= 2(|R|-tau)+1
//  FEAS(U): linear forest L in H=G[T,F], deg_L(t)=2 for all t in T, deg_L(u)<=1 for all u in U
// reports U with HYP and not FEAS (counterexamples to CAPH), and counts of FEAS without HYP.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n; u32 adj[32]; int T[32],nt; u32 Fm;
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
int degv[32],comp[32]; vector<char> feas;
void rec(int i){ if(i==nt){u32 ni=0; for(int v=0;v<n;v++)if(((Fm>>v)&1)&&degv[v]<=1)ni|=1u<<v; feas[ni]=1; return;}
  int t=T[i]; int nb[32],k=0; u32 m=adj[t]&Fm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<2)nb[k++]=a;}
  for(int x=0;x<k;x++)for(int y=x+1;y<k;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);} }
int main(){ char buf[256]; long long np=0,nU=0,bad=0,hypU=0,feasNoHyp=0; int sh=0;
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; u32 full=(1u<<n)-1; if(acyc(full))continue;
    vector<u32> fvs,allf; int tau=n; vector<char> isf(1u<<n,0); for(u32 t=1;t<=full;t++) if(acyc(full&~t)){isf[t]=1;allf.push_back(t);tau=min(tau,__builtin_popcount(t));}
    for(u32 t:allf){bool mn=true; for(int v=0;v<n&&mn;v++)if(((t>>v)&1)&&isf[t&~(1u<<v)])mn=false; if(mn)fvs.push_back(t);} /* inclusion-minimal FVS suffice for HYP */
    for(u32 tm:fvs) if(__builtin_popcount(tm)==tau){ np++; Fm=full&~tm; nt=0; for(int v=0;v<n;v++)if((tm>>v)&1)T[nt++]=v;
      feas.assign(1u<<n,0); for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0);
      // downward closure
      for(int v=0;v<n;v++) for(u32 s=full;;s--){ if(feas[s]&&((s>>v)&1))feas[s&~(1u<<v)]=1; if(s==0)break;}
      for(u32 U=Fm;;U=(U-1)&Fm){ nU++;
        bool hyp=true; for(u32 R:fvs){ if(__builtin_popcount(R&U)>2*(__builtin_popcount(R)-tau)+1){hyp=false;break;} }
        if(hyp){hypU++; if(!feas[U]){bad++; if(sh++<12)printf("CAPH-FAIL %s T=%x U=%x\n",buf,tm,U);} }
        else if(feas[U])feasNoHyp++;
        if(U==0)break; }
    }}
  printf("pairs=%lld U=%lld hypU=%lld CAPHfail=%lld feasButNoHyp=%lld\n",np,nU,hypU,bad,feasNoHyp);
}
