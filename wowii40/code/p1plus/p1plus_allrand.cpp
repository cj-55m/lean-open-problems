// Random ALL-STATES test of HP+ : random (family, matching) states; if HP+ holds: (a) solvable? (TRUTH) (b) a move preserving HP+ exists? (HEREDITY)
// NOMOVE states are classified: dead = number of U-elements lying in no set; hamtight = (k == #components-1).
#include <bits/stdc++.h>
using namespace std;
static inline int pc(unsigned x){return __builtin_popcount(x);}
int nb; int CT=1; // CT=2: refined count c*: far ends of segments whose near end lies in S form ONE class
struct St{ vector<unsigned> f; int par[20]; unsigned alive; };
bool hplus(const St&s){
  unsigned pm[20],U=0; for(int i=0;i<nb;i++){ pm[i]= s.par[i]>=0 ? ((1u<<i)|(1u<<s.par[i])) : 0; if(s.par[i]>=0) U|=1u<<i; }
  unsigned S=0,alive=s.alive;
  do{ int c=0; int rhs=pc(S)-pc(S&U)/2;
    unsigned FS=0; if(CT==2){ for(int i=0;i<nb;i++) if((S>>i&1)&&s.par[i]>=0&&!(S>>s.par[i]&1)) FS|=1u<<s.par[i]; }
    for(unsigned a:s.f){ unsigned r=a&~S; if(!(r&(r-1))) c++; else if(pc(r)==2&&pm[__builtin_ctz(r)]==r) c++; else if(CT==2&&(r&~FS)==0) c++; if(c>rhs) return false; }
    S=(S-alive)&alive; }while(S);
  return true;
}
St mv(const St&s,int t,int x,int y){ St g; g.alive=s.alive; memcpy(g.par,s.par,sizeof g.par); int ex=x,ey=y;
  if(g.par[x]>=0){ex=g.par[x]; g.alive&=~(1u<<x); g.par[x]=-1;} if(g.par[y]>=0){ey=g.par[y]; g.alive&=~(1u<<y); g.par[y]=-1;}
  g.par[ex]=ey; g.par[ey]=ex; for(size_t q=0;q<s.f.size();q++) if((int)q!=t) g.f.push_back(s.f[q]&g.alive); return g; }
bool solv(const St&s){ if(s.f.empty()) return true; // brute force, branch on first set
  for(int x=0;x<nb;x++) if(s.f[0]>>x&1) for(int y=x+1;y<nb;y++) if((s.f[0]>>y&1)&&s.par[x]!=y){ St g=mv(s,0,x,y); bool ok=true; for(unsigned a:g.f) if(pc(a)<2) ok=false; if(ok&&solv(g)) return true; }
  return false; }
void show(const St&s){ for(unsigned a:s.f){printf(" {");for(int b=0;b<nb;b++)if(a>>b&1)printf("%x",b);printf("}");} printf(" M="); for(int i=0;i<nb;i++) if(s.par[i]>i) printf("(%x %x)",i,s.par[i]); }
int main(int argc,char**argv){
  int k=atoi(argv[1]); nb=atoi(argv[2]); long long iters=atoll(argv[3]); unsigned seed=atoi(argv[4]); int maxpairs=atoi(argv[5]); CT=argc>6?atoi(argv[6]):1;
  mt19937 rng(seed); long long nH=0,nFalse=0,nNo=0,nNoDead0=0,nNoHam=0;
  for(long long it=0;it<iters;it++){
    St s; s.alive=(1u<<nb)-1; for(int i=0;i<nb;i++) s.par[i]=-1;
    int np=rng()%(maxpairs+1); vector<int> perm(nb); iota(perm.begin(),perm.end(),0); shuffle(perm.begin(),perm.end(),rng);
    for(int i=0;i<np&&2*i+1<nb;i++){ s.par[perm[2*i]]=perm[2*i+1]; s.par[perm[2*i+1]]=perm[2*i]; }
    double dens=0.3+0.5*(rng()%1000)/1000.0;
    for(int t=0;t<k;t++){ unsigned a=0; for(int b=0;b<nb;b++) if((rng()%1000)<dens*1000) a|=1u<<b; s.f.push_back(a); }
    if(!hplus(s)) continue;
    // random inclusion-minimalisation (keeps HP+)
    if(rng()%3){ vector<pair<int,int>> pos; for(int t=0;t<k;t++) for(int b=0;b<nb;b++) if(s.f[t]>>b&1) pos.push_back({t,b}); shuffle(pos.begin(),pos.end(),rng);
      for(auto&p:pos){ s.f[p.first]&=~(1u<<p.second); if(!hplus(s)) s.f[p.first]|=1u<<p.second; } }
    nH++;
    bool has=false;
    for(int t=0;t<k&&!has;t++) for(int x=0;x<nb&&!has;x++) if(s.f[t]>>x&1) for(int y=x+1;y<nb&&!has;y++) if((s.f[t]>>y&1)&&s.par[x]!=y) if(hplus(mv(s,t,x,y))) has=true;
    if(!has){ bool sv=solv(s); unsigned UA=0,U=0; for(unsigned a:s.f) UA|=a; int pairs=0; for(int i=0;i<nb;i++) if(s.par[i]>=0){U|=1u<<i; if(s.par[i]>i) pairs++;}
      int dead=pc(U&~UA); int comp=pc((UA|U))-pairs; bool ham=(k==comp-1);
      if(!sv) nFalse++; else { nNo++; if(dead==0) nNoDead0++; if(ham) nNoHam++; }
      printf("%s dead=%d hamtight=%d:",sv?"NOMOVE":"FALSE",dead,(int)ham); show(s); printf("\n"); fflush(stdout); }
  }
  printf("CT=%d ",CT); printf("k=%d nb=%d maxpairs=%d seed=%u: HP+ states=%lld FALSE=%lld NOMOVE=%lld (with no dead end: %lld; hamtight: %lld)\n",k,nb,maxpairs,seed,nH,nFalse,nNo,nNoDead0,nNoHam);
}
