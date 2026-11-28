// graphfam.cpp (R3): families coming from real graphs. Random bipartite graph (a + b vertices, edge prob p%), made tau-EDGE-CRITICAL by deleting edges in random
// order while tau is unchanged; then for EVERY minimum FVS T (cap) the two pure families (N_F(t))_{t in T∩X} on F∩Y and (N_F(t))_{t in T∩Y} on F∩X:
// HP (sanity: proved, Lemma HPF) and P1 for every v. Directly on G (if connected): p + nu <= f and p + n + 1 <= 2f.
// usage: graphfam a b p% trials seed [minside=0: only report/test families with >= minside sets] [crit=1]
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int n,a_,b_; u32 adj[24]; vector<unsigned char> acy;
int tauCalc(){ u32 N=1u<<n; acy.assign(N,0); acy[0]=1; int best=0; for(u32 S=1;S<N;S++){ bool found=false; for(u32 q=S;q;q&=q-1){int v=__builtin_ctz(q); if(__builtin_popcount(adj[v]&S)<=1){acy[S]=acy[S^(1u<<v)];found=true;break;}} if(!found)acy[S]=0; if(acy[S]){int c=__builtin_popcount(S); if(c>best)best=c;} } return n-best; }
int fOnly(){ return n-tauCalc(); }
// pure solver
int k,mB; u32 A[16]; int cap[32],degv[32],comp[32],ord[16]; bool found;
void rec(int i){ if(found)return; if(i==k){found=true;return;}
  int bi=i,bk=99; for(int j=i;j<k;j++){int c=0;u32 m=A[ord[j]];while(m){int x=__builtin_ctz(m);m&=m-1;if(degv[x]<cap[x])c++;} if(c<bk){bk=c;bi=j;}}
  if(bk<2)return; swap(ord[i],ord[bi]); int t=ord[i]; int nb[32],c=0; u32 m=A[t]; while(m){int x=__builtin_ctz(m);m&=m-1; if(degv[x]<cap[x])nb[c++]=x;}
  for(int x=0;x<c&&!found;x++)for(int y=x+1;y<c&&!found;y++){int p=nb[x],q=nb[y]; if(comp[p]==comp[q])continue; int sc[32]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[p],cb=comp[q];
    for(int v=0;v<mB;v++) if(comp[v]==cb)comp[v]=ca; degv[p]++;degv[q]++; rec(i+1); degv[p]--;degv[q]--; memcpy(comp,sc,sizeof(int)*mB);}
  swap(ord[i],ord[bi]); }
bool run(int v){found=false; for(int i=0;i<mB;i++){degv[i]=0;comp[i]=i;cap[i]=2;} if(v>=0)cap[v]=1; for(int i=0;i<k;i++)ord[i]=i; rec(0); return found;}
bool hp(){ for(u32 s=0;s<(1u<<mB);s++){int c=0,ps=__builtin_popcount(s); for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&~s)<=1) if(++c>ps)return false;} return true;}
string g6(){ string s; s+=(char)(n+63); int bit=5,cur=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if((adj[i]>>j)&1)cur|=1<<bit; if(--bit<0){s+=(char)(cur+63);cur=0;bit=5;} } if(bit!=5)s+=(char)(cur+63); return s; }
int main(int argc,char**argv){ a_=atoi(argv[1]); b_=atoi(argv[2]); int p=atoi(argv[3]); ll trials=atoll(argv[4]); mt19937 rng(atoi(argv[5])); int minside=argc>6?atoi(argv[6]):0; int crit=argc>7?atoi(argv[7]):1; n=a_+b_;
  u32 X=(1u<<a_)-1, full=(1u<<n)-1; ll graphs=0,pairs=0,fams=0,hpfail=0,p1fail=0,pnufail=0,c40fail=0,conn=0,big=0; map<int,ll> sideHist,tauHist;
  vector<unsigned char> dp; vector<unsigned char> hmin; 
  for(ll it=0;it<trials;it++){ for(int i=0;i<n;i++)adj[i]=0; for(int i=0;i<a_;i++)for(int j=a_;j<n;j++) if((int)(rng()%100)<p){adj[i]|=1u<<j;adj[j]|=1u<<i;}
    int tau=tauCalc(); if(tau==0)continue;
    if(crit){ vector<pair<int,int>> es; for(int i=0;i<a_;i++)for(int j=a_;j<n;j++)if((adj[i]>>j)&1)es.push_back({i,j}); shuffle(es.begin(),es.end(),rng);
      for(auto&e:es){ adj[e.first]^=1u<<e.second; adj[e.second]^=1u<<e.first; if(tauCalc()<tau){adj[e.first]^=1u<<e.second; adj[e.second]^=1u<<e.first;} } tauCalc(); }
    graphs++; tauHist[tau]++;
    // connectivity
    u32 seen=1,fr=1; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; u32 nw=adj[v]&~seen; seen|=nw; fr|=nw;} bool con=(seen==full);
    if(con){ conn++; // p (path cover) and nu
      size_t N=(size_t)1<<n; dp.assign(N*n,255); hmin.assign(N,255); hmin[0]=0;
      for(u32 S=0;S<N;S++){ if(S){ int h=255; for(u32 q=S;q;q&=q-1){int v=__builtin_ctz(q); if(dp[(size_t)S*n+v]<h)h=dp[(size_t)S*n+v];} hmin[S]=h; }
        int h=hmin[S]; for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); unsigned char&x=dp[(size_t)(S|(1u<<u))*n+u]; if(h+1<x)x=h+1; }
        for(u32 q=S;q;q&=q-1){int v=__builtin_ctz(q); int c=dp[(size_t)S*n+v]; if(c==255)continue; for(u32 e=adj[v]&~S;e;e&=e-1){int u=__builtin_ctz(e); unsigned char&x=dp[(size_t)(S|(1u<<u))*n+u]; if(c<x)x=c;} } }
      int pc=hmin[full];
      // nu by augmenting (simple Kuhn)
      int mt[24]; for(int i=0;i<n;i++)mt[i]=-1; int nu=0; function<bool(int,u32&)> tr=[&](int u,u32&vis)->bool{ for(u32 e=adj[u];e;e&=e-1){int w=__builtin_ctz(e); if((vis>>w)&1)continue; vis|=1u<<w; if(mt[w]<0||tr(mt[w],vis)){mt[w]=u;return true;} } return false; };
      for(int u=0;u<a_;u++){u32 vis=0; if(tr(u,vis))nu++;}
      int f=n-tau; if(pc+nu>f){pnufail++; printf("PNU-FAIL %s p=%d nu=%d f=%d\n",g6().c_str(),pc,nu,f);} if(pc+n+1>2*f){c40fail++; printf("CONJ40-FAIL %s p=%d f=%d\n",g6().c_str(),pc,f);} }
    // all minimum FVS
    int cnt=0; u32 T=(1u<<tau)-1; while(T<=full){ if(acy[full^T]){ if(++cnt>3000)break; pairs++; u32 F=full^T;
        for(int side=0;side<2;side++){ u32 TS=side?(T&~X):(T&X); u32 FS=side?(F&X):(F&~X); k=__builtin_popcount(TS); if(k==0||k>16)continue; sideHist[k]++; if(k<minside)continue; mB=__builtin_popcount(FS); if(mB>22)continue;
          int idx[24],c=0; for(u32 q=FS;q;q&=q-1)idx[__builtin_ctz(q)]=c++; int t=0; for(u32 q=TS;q;q&=q-1){int v=__builtin_ctz(q); A[t]=0; for(u32 e=adj[v]&FS;e;e&=e-1)A[t]|=1u<<idx[__builtin_ctz(e)]; t++;}
          fams++; if(k>=7)big++; if(!hp()){hpfail++; printf("HPF-VIOLATION?! %s T=%x\n",g6().c_str(),T);} 
          for(int v=-1;v<mB;v++) if(!run(v)){p1fail++; printf("P1-FAIL-GRAPH %s T=%x side=%d v=%d\n",g6().c_str(),T,side,v);} } }
      u32 c2=T&-T,r=T+c2; T=(((r^T)>>2)/c2)|r; if(tau==n)break; } }
  printf("graphfam a=%d b=%d p=%d crit=%d graphs=%lld connected=%lld (G,T) pairs=%lld families tested=%lld (with >=7 sets: %lld) HPviol=%lld P1fail=%lld | p+nu<=f fail=%lld conj40 fail=%lld | tau hist:",a_,b_,p,crit,graphs,conn,pairs,fams,big,hpfail,p1fail,pnufail,c40fail);
  for(auto&h:tauHist)printf(" %d:%lld",h.first,h.second); printf(" | one-sided |T| hist:"); for(auto&h:sideHist)printf(" %d:%lld",h.first,h.second); printf("\n"); }
