// P1+ heredity test for hypothesis HP* = "normalise chains of 2-sets, then HP".
// Enumerates all families (multisets) of k subsets (size>=2) of [nb]; for every HP family having a set of size>=3
// looks for a move (shrink to a 2-subset [HC2] / delete one element [HC1]) after which normalised family is HP.
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned> Fam;
static inline int pc(unsigned x){return __builtin_popcount(x);}
bool normalise(Fam&f){
  for(;;){
    for(unsigned a:f) if(pc(a)<2) return false;
    bool ch=false;
    for(size_t i=0;i<f.size()&&!ch;i++) if(pc(f[i])==2)
      for(size_t j=i+1;j<f.size()&&!ch;j++) if(pc(f[j])==2 && (f[i]&f[j])){
        if(f[i]==f[j]) return false;
        unsigned x=f[i]&f[j], m=f[i]^f[j];
        f[i]=m; f.erase(f.begin()+j);
        for(size_t q=0;q<f.size();q++) if(q!=i) f[q]&=~x;
        ch=true;
      }
    if(!ch) return true;
  }
}
bool HP(const Fam&f){
  unsigned U=0; for(unsigned a:f) U|=a;
  // iterate subsets S of U
  unsigned S=0;
  do{
    int c=0; for(unsigned a:f) if(pc(a&~S)<=1) c++;
    if(c>pc(S)) return false;
    S=(S-U)&U;
  }while(S);
  return true;
}
// solvable: path system exists (brute force) 
bool solv(const Fam&f,int i,vector<int>&deg,vector<int>&comp){
  if(i==(int)f.size()) return true;
  for(int x=0;x<16;x++) if(f[i]>>x&1) if(deg[x]<2) for(int y=x+1;y<16;y++) if(f[i]>>y&1) if(deg[y]<2){
    if(comp[x]==comp[y]) continue;
    vector<int> c2=comp; int cy=comp[y],cx=comp[x]; for(int&z:c2) if(z==cy) z=cx;
    deg[x]++;deg[y]++;
    bool r=solv(f,i+1,deg,c2);
    deg[x]--;deg[y]--;
    if(r) return true;
  }
  return false;
}
bool solvable(const Fam&f){vector<int>deg(16,0),comp(16);iota(comp.begin(),comp.end(),0);return solv(f,0,deg,comp);}
int main(int argc,char**argv){
  int k=atoi(argv[1]), nb=atoi(argv[2]); int verbose=argc>3?atoi(argv[3]):3;
  vector<unsigned> masks; for(unsigned m=0;m<(1u<<nb);m++) if(pc(m)>=2) masks.push_back(m);
  long long nfam=0,nhp=0,nbig=0,f1=0,f2=0,fboth=0,shown=0,unsol=0;
  vector<int> idx(k,0);
  // nondecreasing index tuples
  function<void(int,int,Fam&)> rec=[&](int pos,int start,Fam&f){
    if(pos==k){
      nfam++;
      // canonical-ish filter: require union to be a prefix [0..u) to cut symmetric copies
      unsigned U=0; for(unsigned a:f) U|=a; if(U&(U+1)) return;
      if(!HP(f)) return; nhp++;
      bool big=false; for(unsigned a:f) if(pc(a)>=3) big=true;
      if(!big) return; nbig++;
      bool ok1=false,ok2=false;
      for(size_t t=0;t<f.size()&&!(ok1&&ok2);t++) if(pc(f[t])>=3){
        if(!ok1) for(int b=0;b<nb&&!ok1;b++) if(f[t]>>b&1){ Fam g=f; g[t]&=~(1u<<b); if(normalise(g)&&HP(g)) ok1=true; }
        if(!ok2) for(int x=0;x<nb&&!ok2;x++) if(f[t]>>x&1) for(int y=x+1;y<nb&&!ok2;y++) if(f[t]>>y&1){ Fam g=f; g[t]=(1u<<x)|(1u<<y); if(normalise(g)&&HP(g)) ok2=true; }
      }
      if(!ok1) f1++; if(!ok2) f2++;
      if(!ok1&&!ok2){ fboth++; bool s=solvable(f); if(!s) unsol++; if(shown<verbose){shown++; printf("NO MOVE (solvable=%d):",(int)s); for(unsigned a:f){printf(" {");for(int b=0;b<nb;b++)if(a>>b&1)printf("%d",b);printf("}");} printf("\n");} }
      else if(!ok1||!ok2){ if(shown<verbose){shown++; printf("ok1=%d ok2=%d:",ok1,ok2); for(unsigned a:f){printf(" {");for(int b=0;b<nb;b++)if(a>>b&1)printf("%d",b);printf("}");} printf("\n");} }
      return;
    }
    for(int i=start;i<(int)masks.size();i++){ f.push_back(masks[i]); rec(pos+1,i,f); f.pop_back(); }
  };
  Fam f; rec(0,0,f);
  printf("k=%d nb=%d families=%lld HP(prefix-union)=%lld with_big_set=%lld noHC1=%lld noHC2=%lld noMove=%lld (unsolvable among them %lld)\n",k,nb,nfam,nhp,nbig,f1,f2,fboth,unsol);
}
