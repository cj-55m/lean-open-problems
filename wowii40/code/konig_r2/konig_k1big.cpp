// konig_k1big.cpp: bipartite graphs (g6 stdin, n<=30). For every minimum FVS T (F=G-T):
//  N  : every nonempty monochromatic T' subset T has |N_F(T')| >= |T'|+1            (Lemma N, proved)
//  2M : every monochromatic T' has sum_b min(2,deg_{T'}(b)) >= 2|T'|               (2-matching lemma, proved)
//  K1 : for every v in F: linear forest L in G[T,F], deg_L(t)=2 all t, deg_L(v)<=1   (conjectured)
//  KE : for every F-edge ab: L as above with deg(a)<=1 and deg(b)<=1  (= Claim K with prescribed extra edge)
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32;
int n; u32 adj[32]; int T[32],nt; u32 Fm; int cap[32];
bool acyc(u32 keep){int p[32]; for(int i=0;i<n;i++)p[i]=i; auto f=[&](int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
  for(int a=0;a<n;a++) if((keep>>a)&1){ u32 m=adj[a]&keep&~((2u<<a)-1);
    while(m){int b=__builtin_ctz(m); m&=m-1; int ra=f(a),rb=f(b); if(ra==rb)return false; p[ra]=rb;}} return true;}
int degv[32],comp[32]; bool found;
void rec(int i){ if(found)return; if(i==nt){found=true;return;}
  // pick most constrained remaining t
  int bi=i,bk=99; for(int j=i;j<nt;j++){int k=0;u32 m=adj[T[j]]&Fm;while(m){int a=__builtin_ctz(m);m&=m-1;if(degv[a]<cap[a])k++;} if(k<bk){bk=k;bi=j;}}
  if(bk<2)return; swap(T[i],T[bi]);
  int t=T[i]; int nb[32],k=0; u32 m=adj[t]&Fm; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[k++]=a;}
  for(int x=0;x<k&&!found;x++)for(int y=x+1;y<k&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*n); int ca=comp[a],cb=comp[b];
    for(int v=0;v<n;v++) if(comp[v]==cb)comp[v]=ca; comp[t]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*n);}
  swap(T[i],T[bi]); }
bool run(){found=false; for(int i=0;i<n;i++){degv[i]=0;comp[i]=i;} rec(0); return found;}
int main(int argc,char**argv){ long long lim=argc>1?atoll(argv[1]):-1; char buf[256]; long long ng=0,np=0,fN=0,f2=0,f1=0,fe=0,i1=0,ie=0; int sh=0;
  while(fgets(buf,256,stdin)){ if(lim>=0&&ng>=lim)break; n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; u32 full=(n==32)?~0u:((1u<<n)-1); if(acyc(full))continue; ng++;
    int col[32]; for(int i=0;i<n;i++)col[i]=-1; for(int s=0;s<n;s++)if(col[s]<0){col[s]=0; vector<int>q{s}; for(size_t h=0;h<q.size();h++){int a=q[h];u32 m=adj[a];while(m){int b=__builtin_ctz(m);m&=m-1;if(col[b]<0){col[b]=1-col[a];q.push_back(b);}}}}
    vector<u32> fvs; for(int k=1;k<n&&fvs.empty();k++){ for(u32 t=(1u<<k)-1;t<=full;){ if(acyc(full&~t))fvs.push_back(t); u32 c=t&-t,r=t+c; t=(((r^t)>>2)/c)|r; if(t==0)break;} }
    for(u32 tm:fvs){ np++; Fm=full&~tm;
      for(int c=0;c<2;c++){ int S[32],k=0; for(int v=0;v<n;v++)if(((tm>>v)&1)&&col[v]==c)S[k++]=v;
        for(u32 s=1;s<(1u<<k);s++){ u32 one=0,two=0; for(int i=0;i<k;i++)if((s>>i)&1){u32 a=adj[S[i]]&Fm; two|=one&a; one|=a;}
          int sz=__builtin_popcount(s); if(__builtin_popcount(one)<sz+1)fN++; if(__builtin_popcount(one)+__builtin_popcount(two)<2*sz)f2++; } }
      nt=0; for(int v=0;v<n;v++)if((tm>>v)&1)T[nt++]=v;
      for(int v=0;v<n;v++)cap[v]=2;
      bool ok1[32];
      for(int v=0;v<n;v++)if((Fm>>v)&1){ i1++; cap[v]=1; ok1[v]=run(); if(!ok1[v]){f1++; if(sh++<5)printf("K1-FAIL %s T=%x v=%d\n",buf,tm,v);} cap[v]=2;}
      for(int a=0;a<n;a++)if((Fm>>a)&1){u32 m=adj[a]&Fm&~((2u<<a)-1); while(m){int b=__builtin_ctz(m);m&=m-1; ie++; cap[a]=cap[b]=1; if(!run()){fe++; if(sh++<5)printf("KE-FAIL %s T=%x e=%d-%d\n",buf,tm,a,b);} cap[a]=cap[b]=2;}}
    }}
  printf("graphs(tau>=1)=%lld (G,T)=%lld  N-fail=%lld 2M-fail=%lld  K1 inst=%lld fail=%lld  KE inst=%lld fail=%lld\n",ng,np,fN,f2,i1,f1,ie,fe);
}
