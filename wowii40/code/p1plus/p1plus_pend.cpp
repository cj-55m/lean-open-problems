// Exhaustive first-move test: all HP families of k sets on nreal elements; start states: M empty (P) and one pendant pair (v,dummy) for every v (P1).
// Reports start states with NO move preserving HP+ :  c_M(S) <= |S| - floor(|S∩U|/2).
#include <bits/stdc++.h>
using namespace std;
static inline int pc(unsigned x){return __builtin_popcount(x);}
int nb;
struct St{ vector<unsigned> f; int par[12]; unsigned alive; };
bool hplus(const St&s){
  unsigned pm[12],U=0; for(int i=0;i<nb;i++){ pm[i]= s.par[i]>=0 ? ((1u<<i)|(1u<<s.par[i])) : 0; if(s.par[i]>=0) U|=1u<<i; }
  unsigned S=0,alive=s.alive;
  do{ int c=0; int rhs=pc(S)-pc(S&U)/2;
    for(unsigned a:s.f){ unsigned r=a&~S; if(!(r&(r-1))) c++; else if(pc(r)==2){ int x=__builtin_ctz(r); if(pm[x]==r) c++; } if(c>rhs) return false; }
    S=(S-alive)&alive; }while(S);
  return true;
}
St mv(const St&s,int t,int x,int y){ St g; g.alive=s.alive; memcpy(g.par,s.par,sizeof g.par); int ex=x,ey=y;
  if(g.par[x]>=0){ex=g.par[x]; g.alive&=~(1u<<x); g.par[x]=-1;} if(g.par[y]>=0){ey=g.par[y]; g.alive&=~(1u<<y); g.par[y]=-1;}
  g.par[ex]=ey; g.par[ey]=ex; for(size_t q=0;q<s.f.size();q++) if((int)q!=t) g.f.push_back(s.f[q]&g.alive); return g; }
bool hasmove(const St&cur){ int kk=cur.f.size();
  for(int t=0;t<kk;t++) for(int x=0;x<nb;x++) if(cur.f[t]>>x&1) for(int y=x+1;y<nb;y++) if((cur.f[t]>>y&1)&&cur.par[x]!=y){ if(hplus(mv(cur,t,x,y))) return true; }
  return false; }
int main(int argc,char**argv){
  int k=atoi(argv[1]), nreal=atoi(argv[2]); int jobs=argc>3?atoi(argv[3]):1, job=argc>4?atoi(argv[4]):0; int verbose=argc>5?atoi(argv[5]):5;
  nb=nreal+1; vector<unsigned> masks; for(unsigned m=0;m<(1u<<nreal);m++) if(pc(m)>=2) masks.push_back(m);
  long long nhp=0,nP=0,nP1=0,badP=0,badP1=0; int shown=0;
  vector<unsigned> f; unsigned fullr=(1u<<nreal)-1;
  // incremental pruning: partial family must satisfy HP on subsets (HP is hereditary to subfamilies)
  auto HPpart=[&](const vector<unsigned>&g){ unsigned S=0; do{ int c=0; for(unsigned a:g) if(!((a&~S)&((a&~S)-1))) c++; if(c>pc(S)) return false; S=(S-fullr)&fullr; }while(S); return true; };
  function<void(int,int)> rec=[&](int pos,int start){
    if(pos>=2&&!HPpart(f)) return;
    if(pos==k){
      if(k<2&&!HPpart(f)) return;
      unsigned UA=0; for(unsigned a:f) UA|=a; if(UA!=fullr) return;   // all real elements used (smaller unions are covered by smaller nreal)
      nhp++;
      St s; s.f=f; s.alive=(1u<<nb)-1; for(int i=0;i<nb;i++) s.par[i]=-1;
      nP++; if(!hasmove(s)){ badP++; if(shown<verbose){shown++; printf("NOMOVE(P):"); for(unsigned a:f){printf(" {");for(int b=0;b<nreal;b++)if(a>>b&1)printf("%d",b);printf("}");} printf("\n");} }
      for(int v=0;v<nreal;v++){ St p=s; p.par[v]=nreal; p.par[nreal]=v; nP1++;
        if(!hasmove(p)){ badP1++; if(shown<verbose){shown++; printf("NOMOVE(P1,v=%d):",v); for(unsigned a:f){printf(" {");for(int b=0;b<nreal;b++)if(a>>b&1)printf("%d",b);printf("}");} printf("\n"); fflush(stdout);} } }
      return;
    }
    for(int i=start;i<(int)masks.size();i++){ if(pos==(k>=2?1:0)&&(i%jobs)!=job) continue; f.push_back(masks[i]); rec(pos+1,i); f.pop_back(); }
  };
  rec(0,0);
  printf("k=%d nreal=%d job %d/%d: HP families(full union)=%lld  P-starts=%lld NOMOVE=%lld  P1-starts=%lld NOMOVE=%lld\n",k,nreal,job,jobs,nhp,nP,badP,nP1,badP1);
}
