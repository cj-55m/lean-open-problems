// Random deep test of HP+ heredity along reachable trajectories.
// Random inclusion-minimal HP families (k sets on nb elements), optional pendant pair (P1 start: v paired with a dummy element nb-1 in no set).
// From each state compute ALL good moves (move after which HP+ holds); none => report NOMOVE. Else take a random good move.
#include <bits/stdc++.h>
using namespace std;
static inline int pc(unsigned x){return __builtin_popcount(x);}
int nb; int MODE=0; // 0: HP+ ; 2: partner of the dummy (nb-1) not counted in U ; 3: partners of dead ends (ends in no set) not counted
struct St{ vector<unsigned> f; int par[20]; unsigned alive; };
bool hplus(const St&s){
  unsigned pm[20],U=0; for(int i=0;i<nb;i++){ pm[i]= s.par[i]>=0 ? ((1u<<i)|(1u<<s.par[i])) : 0; if(s.par[i]>=0) U|=1u<<i; }
  unsigned S=0,alive=s.alive;
  if(MODE==2){ int d=nb-1; if(s.par[d]>=0){ U&=~(1u<<d); U&=~(1u<<s.par[d]); } }
  if(MODE==3){ unsigned UA=0; for(unsigned a:s.f) UA|=a; unsigned dead=U&~UA; for(int i=0;i<nb;i++) if(dead>>i&1){ U&=~(1u<<i); U&=~(1u<<s.par[i]); } }
  do{ int c=0; int rhs=pc(S)-pc(S&U)/2;
    for(unsigned a:s.f){ unsigned r=a&~S; if(!(r&(r-1))) c++; else if(pc(r)==2){ int x=__builtin_ctz(r); if(pm[x]==r) c++; } if(c>rhs) return false; }
    S=(S-alive)&alive; }while(S);
  return true;
}
void show(const St&s){ for(unsigned a:s.f){printf(" {");for(int b=0;b<nb;b++)if(a>>b&1)printf("%x",b);printf("}");} printf(" M="); for(int i=0;i<nb;i++) if(s.par[i]>i) printf("(%x %x)",i,s.par[i]); printf("\n"); }
St mv(const St&s,int t,int x,int y){ St g; g.alive=s.alive; memcpy(g.par,s.par,sizeof g.par); int ex=x,ey=y;
  if(g.par[x]>=0){ex=g.par[x]; g.alive&=~(1u<<x); g.par[x]=-1;} if(g.par[y]>=0){ey=g.par[y]; g.alive&=~(1u<<y); g.par[y]=-1;}
  g.par[ex]=ey; g.par[ey]=ex; for(size_t q=0;q<s.f.size();q++) if((int)q!=t) g.f.push_back(s.f[q]&g.alive); return g; }
int main(int argc,char**argv){
  int k=atoi(argv[1]); nb=atoi(argv[2]); long long iters=atoll(argv[3]); unsigned seed=atoi(argv[4]); int pend=argc>5?atoi(argv[5]):0; int walks=argc>6?atoi(argv[6]):3; MODE=argc>7?atoi(argv[7]):0;
  mt19937 rng(seed); long long nfam=0,nstates=0,nomove=0,forcedbad=0; int nreal=pend?nb-1:nb;
  for(long long it=0;it<iters;it++){
    St s; s.alive=(1u<<nb)-1; for(int i=0;i<nb;i++) s.par[i]=-1;
    double dens=0.25+0.5*(rng()%1000)/1000.0;
    for(int t=0;t<k;t++){ unsigned a=0; for(int b=0;b<nreal;b++) if((rng()%1000)<dens*1000) a|=1u<<b; s.f.push_back(a); }
    if(!hplus(s)) continue;   // with M empty this is HP
    // inclusion-minimalise in random order
    vector<pair<int,int>> pos; for(int t=0;t<k;t++) for(int b=0;b<nreal;b++) if(s.f[t]>>b&1) pos.push_back({t,b}); shuffle(pos.begin(),pos.end(),rng);
    if(rng()%4) for(auto&p:pos){ s.f[p.first]&=~(1u<<p.second); if(!hplus(s)) s.f[p.first]|=1u<<p.second; }
    if(pend){ unsigned UA=0; for(unsigned a:s.f) UA|=a; vector<int> c; for(int b=0;b<nreal;b++) if(UA>>b&1) c.push_back(b); int v=c[rng()%c.size()]; s.par[v]=nb-1; s.par[nb-1]=v; if(!hplus(s)){ printf("INITFAIL:"); show(s); continue; } }
    nfam++;
    if(walks<0){ // exhaustive exploration of all states reachable by HP+-preserving moves
      set<vector<unsigned>> seen; vector<St> stack; stack.push_back(s); long long dead=0,reach=0;
      auto key=[&](const St&a){ vector<unsigned> k2=a.f; sort(k2.begin(),k2.end()); k2.push_back(0xffffffffu); for(int i=0;i<nb;i++) k2.push_back((unsigned)(a.par[i]+1)); k2.push_back(a.alive); return k2; };
      seen.insert(key(s));
      while(!stack.empty()){ St cur=stack.back(); stack.pop_back(); reach++; if(cur.f.empty()) continue; int kk=cur.f.size(); bool any=false;
        for(int t=0;t<kk;t++) for(int x=0;x<nb;x++) if(cur.f[t]>>x&1) for(int y=x+1;y<nb;y++) if((cur.f[t]>>y&1)&&cur.par[x]!=y){ St g=mv(cur,t,x,y); auto kg=key(g); if(seen.count(kg)){any=true;continue;} if(hplus(g)){ any=true; seen.insert(kg); stack.push_back(g);} }
        if(!any){ dead++; if(dead<=2){ printf("REACHABLE DEAD END:"); show(cur); printf("   from:"); show(s);} } }
      nstates+=reach; nomove+=dead; continue; }
    for(int w=0;w<walks;w++){ St cur=s;
      while(!cur.f.empty()){ nstates++;
        vector<St> good; int kk=cur.f.size();
        for(int t=0;t<kk;t++) for(int x=0;x<nb;x++) if(cur.f[t]>>x&1) for(int y=x+1;y<nb;y++) if((cur.f[t]>>y&1)&&cur.par[x]!=y){ St g=mv(cur,t,x,y); if(hplus(g)) good.push_back(g); else if(pc(cur.f[t])==2) forcedbad++; }
        if(good.empty()){ nomove++; printf("NOMOVE:"); show(cur); printf("   from:"); show(s); fflush(stdout); break; }
        cur=good[rng()%good.size()];
      } }
  }
  printf("MODE=%d ",MODE); printf("k=%d nb=%d pend=%d seed=%u: families=%lld states=%lld NOMOVE=%lld (forced-move-bad events %lld)\n",k,nb,pend,seed,nfam,nstates,nomove,forcedbad);
}
