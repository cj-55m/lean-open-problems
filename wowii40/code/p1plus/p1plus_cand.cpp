// P1+ candidate-hypothesis tester. State = (family of k sets A_t on B=[nb], matching M on B = pairs of segment ends).
// Goal: 2-subsets e_t of A_t, M + {e_t} a linear forest (elements of V(M) have capacity 1; e_t may not be an M-pair; no cycles).
// Candidate hypothesis (ct, a2, d):  for all S: 2*count_ct(S) <= 2|S| - 2 m_in(S) - a2*m_bd(S) + d
//   ct=0: count t with |A_t-S|<=1 ; ct=1: count t with no admissible pair in A_t-S (|A_t-S|<=1 or A_t-S is an M-pair)
// Tests: TRUTH (hyp => solvable), HEREDITY (hyp & k>=1 => some move (t0,x,y) leads to a state with hyp), INIT (M empty or
// one pendant pair {v,v'} with v' in no set, HP => hyp).
#include <bits/stdc++.h>
using namespace std;
static inline int pc(unsigned x){return __builtin_popcount(x);}
struct Cand{int ct,a2,d;};
vector<Cand> cands;
int nb;
struct St{ vector<unsigned> f; int par[8]; };
unsigned evalAll(const St&s, unsigned alive){ // bitmask of satisfied candidates; alive = elements still present
  unsigned ok=(1u<<cands.size())-1;
  unsigned pm[8]; for(int i=0;i<nb;i++) pm[i]= s.par[i]>=0 ? ((1u<<i)|(1u<<s.par[i])) : 0;
  unsigned S=0;
  do{
    int c0=0,c1=0;
    for(unsigned a:s.f){ unsigned r=a&~S; int p=pc(r); if(p<=1){c0++;c1++;} else if(p==2){ int x=__builtin_ctz(r); if(pm[x]==r) c1++; } }
    int min_=0,mbd=0; for(int i=0;i<nb;i++) if((S>>i&1)&&s.par[i]>=0){ if(S>>s.par[i]&1){ if(s.par[i]>i) min_++; } else mbd++; }
    int base=2*pc(S)-2*min_;
    for(size_t q=0;q<cands.size();q++) if(ok>>q&1){ int c=cands[q].ct?c1:c0; if(2*c>base-cands[q].a2*mbd+cands[q].d) ok&=~(1u<<q); }
    S=(S-alive)&alive;
  }while(S&&ok);
  return ok;
}
bool solv(const vector<unsigned>&f,size_t i,int*deg,int*comp){
  if(i==f.size()) return true;
  for(int x=0;x<nb;x++) if((f[i]>>x&1)&&deg[x]<2) for(int y=x+1;y<nb;y++) if((f[i]>>y&1)&&deg[y]<2&&comp[x]!=comp[y]){
    int c2[8]; memcpy(c2,comp,sizeof c2); for(int z=0;z<nb;z++) if(c2[z]==comp[y]) c2[z]=comp[x];
    deg[x]++;deg[y]++; bool r=solv(f,i+1,deg,c2); deg[x]--;deg[y]--; if(r) return true;
  }
  return false;
}
bool solvable(const St&s){ int deg[8],comp[8]; for(int i=0;i<nb;i++){deg[i]=s.par[i]>=0?1:0; comp[i]=(s.par[i]>=0&&s.par[i]<i)?s.par[i]:i;} return solv(s.f,0,deg,comp); }
bool HP0(const vector<unsigned>&f,unsigned alive){ unsigned S=0; do{ int c=0; for(unsigned a:f) if(pc(a&~S)<=1)c++; if(c>pc(S)) return false; S=(S-alive)&alive;}while(S); return true; }
void show(const St&s){ for(unsigned a:s.f){printf(" {");for(int b=0;b<nb;b++)if(a>>b&1)printf("%d",b);printf("}");} printf(" M="); for(int i=0;i<nb;i++) if(s.par[i]>i) printf("(%d%d)",i,s.par[i]); printf("\n"); }
int main(int argc,char**argv){
  int k=atoi(argv[1]); nb=atoi(argv[2]); int verbose=argc>3?atoi(argv[3]):2;
  int jobs=argc>4?atoi(argv[4]):1, job=argc>5?atoi(argv[5]):0;
  if(argc>6){ for(int i=6;i+2<argc+0;i+=3) cands.push_back({atoi(argv[i]),atoi(argv[i+1]),atoi(argv[i+2])}); } else
  for(int ct=0;ct<2;ct++) for(int a2=0;a2<=2;a2++) for(int d=0;d<=2;d++) cands.push_back({ct,a2,d});
  int nc=cands.size();
  vector<long long> nH(nc),nFalse(nc),nNoMove(nc),nInitFail(nc); vector<int> shownF(nc),shownN(nc); long long nstates=0,ninit=0;
  vector<unsigned> masks; for(unsigned m=0;m<(1u<<nb);m++) if(pc(m)>=2) masks.push_back(m);
  // matchings
  vector<array<int,8>> Ms; { array<int,8> p; p.fill(-1); function<void(int)> rec=[&](int i){ if(i==nb){Ms.push_back(p);return;} if(p[i]>=0){rec(i+1);return;} rec(i+1); for(int j=i+1;j<nb;j++) if(p[j]<0){p[i]=j;p[j]=i;rec(i+1);p[i]=p[j]=-1;} }; rec(0);} 
  unsigned full=(1u<<nb)-1;
  vector<unsigned> f;
  function<void(int,int)> rec=[&](int pos,int start){
    if(pos==k){
      unsigned U=0; for(unsigned a:f) U|=a;
      for(auto&M:Ms){
        St s; s.f=f; for(int i=0;i<nb;i++) s.par[i]=M[i];
        // every element must be in a set or matched (else irrelevant duplicate)
        bool skip=false; for(int i=0;i<nb;i++) if(!(U>>i&1)&&M[i]<0) skip=true; 
        // pairs with both ends outside all sets are irrelevant
        for(int i=0;i<nb;i++) if(M[i]>i&&!(U>>i&1)&&!(U>>M[i]&1)) skip=true;
        if(skip) continue;
        nstates++;
        unsigned h=evalAll(s,full);
        // INIT test
        int npairs=0,pend=0; for(int i=0;i<nb;i++) if(M[i]>i){npairs++; if(!(U>>i&1)||!(U>>M[i]&1)) pend++;}
        if(npairs==pend&&npairs<=1){ if(HP0(f,U)){ ninit++; for(int q=0;q<nc;q++) if(!(h>>q&1)) nInitFail[q]++; } }
        if(!h) continue;
        bool sv=solvable(s);
        unsigned reach=0;
        if(sv&&k>=1){
          for(size_t t=0;t<f.size();t++) for(int x=0;x<nb;x++) if(f[t]>>x&1) for(int y=x+1;y<nb;y++) if((f[t]>>y&1)&&M[x]!=y){
            St g; memcpy(g.par,s.par,sizeof g.par); unsigned alive=full; 
            int ex=x,ey=y;
            if(g.par[x]>=0){ex=g.par[x]; alive&=~(1u<<x); g.par[x]=-1;}
            if(g.par[y]>=0){ey=g.par[y]; alive&=~(1u<<y); g.par[y]=-1;}
            g.par[ex]=ey; g.par[ey]=ex;
            for(size_t q=0;q<f.size();q++) if(q!=t) g.f.push_back(f[q]&alive);
            reach|=evalAll(g,alive);
            if((reach&h)==h) goto done;
          }
          done:;
        }
        for(int q=0;q<nc;q++) if(h>>q&1){ nH[q]++;
          if(!sv){ nFalse[q]++; if(shownF[q]<verbose){shownF[q]++; printf("FALSE ct=%d a2=%d d=%d:",cands[q].ct,cands[q].a2,cands[q].d); show(s);} }
          else if(k>=1&&!(reach>>q&1)){ nNoMove[q]++; if(shownN[q]<verbose){shownN[q]++; printf("NOMOVE ct=%d a2=%d d=%d:",cands[q].ct,cands[q].a2,cands[q].d); show(s);} }
        }
      }
      return;
    }
    for(int i=start;i<(int)masks.size();i++){ if(pos==1&&k>=2&&(i%jobs)!=job) continue; if(k==1&&(i%jobs)!=job) continue; f.push_back(masks[i]); rec(pos+1,i); f.pop_back(); }
  };
  rec(0,0);
  printf("k=%d nb=%d states=%lld init(HP, M empty or one pendant pair)=%lld\n",k,nb,nstates,ninit);
  for(int q=0;q<nc;q++) printf("ct=%d a2=%d d=%d : hyp=%lld FALSE=%lld NOMOVE=%lld INITFAIL=%lld\n",cands[q].ct,cands[q].a2,cands[q].d,nH[q],nFalse[q],nNoMove[q],nInitFail[q]);
}
