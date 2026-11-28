// Statistics on WHICH moves preserve HP+ :  c_M(S) <= |S| - floor(|S∩U|/2)  for all S.
#include <bits/stdc++.h>
using namespace std;
static inline int pc(unsigned x){return __builtin_popcount(x);}
int nb;
struct St{ vector<unsigned> f; int par[8]; };
// returns: -1 violated, else number of nonempty tight sets (and fills tight list)
int evalH(const St&s, unsigned alive, vector<unsigned>*tight=nullptr){
  unsigned pm[8],U=0; for(int i=0;i<nb;i++){ pm[i]= s.par[i]>=0 ? ((1u<<i)|(1u<<s.par[i])) : 0; if(s.par[i]>=0) U|=1u<<i; }
  int nt=0; unsigned S=0;
  do{
    int c=0;
    for(unsigned a:s.f){ unsigned r=a&~S; int p=pc(r); if(p<=1) c++; else if(p==2){ int x=__builtin_ctz(r); if(pm[x]==r) c++; } }
    int rhs=pc(S)-pc(S&U)/2;
    if(c>rhs) return -1;
    if(c==rhs&&S){ nt++; if(tight) tight->push_back(S);} 
    S=(S-alive)&alive;
  }while(S);
  return nt;
}
void show(const St&s){ for(unsigned a:s.f){printf(" {");for(int b=0;b<nb;b++)if(a>>b&1)printf("%d",b);printf("}");} printf(" M="); for(int i=0;i<nb;i++) if(s.par[i]>i) printf("(%d%d)",i,s.par[i]); printf("\n"); }
int main(int argc,char**argv){
  int k=atoi(argv[1]); nb=atoi(argv[2]); int verbose=argc>3?atoi(argv[3]):2; int jobs=argc>4?atoi(argv[4]):1, job=argc>5?atoi(argv[5]):0;
  const int NR=17; const char*names[NR]={"every t has a good move","every min-size t has a good move","forced pair good","no tight set => all admissible moves good","usable U-end exists => good move with an end in U","every usable U-end x has a good move at x","every t meeting U has good move using an end in U","some max-size t has good move","some min tight S0 has good move with t0 in C(S0)","every min tight S0 has good move with t0 in C(S0)","every min tight S0: every t0 in C(S0) has good move","every tight S has good move with t0 in C(S)","every min tight S0 has good move t0 in C(S0), x,y both in S0 or closure","every min tight S0 has good move with t0 in C(S0) and an end in S0","every min tight S0 has a good move with t0 NOT in C(S0) (if any such t)","Q3: k>=2, every FREE v has a good move avoiding v","Q3end: k>=2, every v in U has a good move avoiding v"};
  long long fail[NR]={0},app[NR]={0}; int shown[NR]={0}; long long nH=0;
  vector<unsigned> masks; for(unsigned m=0;m<(1u<<nb);m++) if(pc(m)>=2) masks.push_back(m);
  vector<array<int,8>> Ms; { array<int,8> p; p.fill(-1); function<void(int)> rec=[&](int i){ if(i==nb){Ms.push_back(p);return;} if(p[i]>=0){rec(i+1);return;} rec(i+1); for(int j=i+1;j<nb;j++) if(p[j]<0){p[i]=j;p[j]=i;rec(i+1);p[i]=p[j]=-1;} }; rec(0);} 
  unsigned full=(1u<<nb)-1;
  vector<unsigned> f;
  function<void(int,int)> rec=[&](int pos,int start){
    if(pos==k){
      unsigned UA=0; for(unsigned a:f) UA|=a;
      for(auto&M:Ms){
        St s; s.f=f; for(int i=0;i<nb;i++) s.par[i]=M[i];
        bool skip=false; for(int i=0;i<nb;i++) if(!(UA>>i&1)&&M[i]<0) skip=true;
        for(int i=0;i<nb;i++) if(M[i]>i&&!(UA>>i&1)&&!(UA>>M[i]&1)) skip=true;
        if(skip) continue;
        vector<unsigned> tight; int nt=evalH(s,full,&tight); if(nt<0) continue; nH++;
        unsigned U=0; for(int i=0;i<nb;i++) if(M[i]>=0) U|=1u<<i;
        // good moves
        vector<vector<pair<int,int>>> good(k); vector<int> nadm(k,0);
        for(int t=0;t<k;t++) for(int x=0;x<nb;x++) if(f[t]>>x&1) for(int y=x+1;y<nb;y++) if((f[t]>>y&1)&&M[x]!=y){
          nadm[t]++;
          St g; memcpy(g.par,s.par,sizeof g.par); unsigned alive=full; int ex=x,ey=y;
          if(g.par[x]>=0){ex=g.par[x]; alive&=~(1u<<x); g.par[x]=-1;}
          if(g.par[y]>=0){ey=g.par[y]; alive&=~(1u<<y); g.par[y]=-1;}
          g.par[ex]=ey; g.par[ey]=ex;
          for(int q=0;q<k;q++) if(q!=t) g.f.push_back(f[q]&alive);
          if(evalH(g,alive)>=0) good[t].push_back({x,y});
        }
        bool bad[NR]={0}, ap[NR]={0}; unsigned UU=0; (void)UU;
        int mn=99,mx=0; for(int t=0;t<k;t++){mn=min(mn,pc(f[t]));mx=max(mx,pc(f[t]));}
        ap[0]=ap[1]=ap[7]=true; bool anymax=false;
        for(int t=0;t<k;t++){ if(good[t].empty()){bad[0]=true; if(pc(f[t])==mn) bad[1]=true;} else if(pc(f[t])==mx) anymax=true;
          if(pc(f[t])==2){ap[2]=true; if(good[t].empty()) bad[2]=true;} }
        if(!anymax) bad[7]=true;
        if(nt==0){ap[3]=true; for(int t=0;t<k;t++) if((int)good[t].size()!=nadm[t]) bad[3]=true;}
        if(U&UA){ ap[4]=ap[5]=true; unsigned usedEnds=0; for(int t=0;t<k;t++) for(auto&p:good[t]){ if(U>>p.first&1) usedEnds|=1u<<p.first; if(U>>p.second&1) usedEnds|=1u<<p.second; }
          if(!usedEnds) bad[4]=true; if((usedEnds&(U&UA))!=(U&UA)) bad[5]=true;
          for(int t=0;t<k;t++) if(f[t]&U){ ap[6]=true; bool g2=false; for(auto&p:good[t]) if((U>>p.first&1)||(U>>p.second&1)) g2=true; if(!g2) bad[6]=true; } }
        if(k>=2){ ap[15]=true; ap[16]=(U&UA)!=0;
          for(int v=0;v<nb;v++) if(UA>>v&1){ bool g2=false; for(int t=0;t<k&&!g2;t++) for(auto&p:good[t]) if(p.first!=v&&p.second!=v){g2=true;break;}
            if(!g2){ if(U>>v&1) bad[16]=true; else bad[15]=true; } } }
        if(nt>0){
          unsigned pm[8]; for(int i=0;i<nb;i++) pm[i]= M[i]>=0 ? ((1u<<i)|(1u<<M[i])) : 0;
          auto counted=[&](int t,unsigned S){ unsigned r=f[t]&~S; int p=pc(r); if(p<=1) return true; if(p==2){int x=__builtin_ctz(r); return pm[x]==r;} return false; };
          for(int r=8;r<15;r++) ap[r]=true;
          bool some8=false;
          for(unsigned S:tight){
            bool minimal=true; for(unsigned S2:tight) if(S2!=S&&(S2&S)==S2) minimal=false;
            bool anyC=false,allC=true,in12=false,in13=false,out14=false,existsOut=false;
            for(int t=0;t<k;t++){ if(counted(t,S)){ if(!good[t].empty()) anyC=true; else allC=false;
                for(auto&p:good[t]){ bool xi=S>>p.first&1, yi=S>>p.second&1; if(xi&&yi) in12=true; if(xi||yi) in13=true; } }
              else { existsOut=true; if(!good[t].empty()) out14=true; } }
            if(!anyC) bad[11]=true;
            if(minimal){ if(anyC) some8=true; else bad[9]=true; if(!allC) bad[10]=true; if(!in12) bad[12]=true; if(!in13) bad[13]=true; if(existsOut&&!out14) bad[14]=true; }
          }
          if(!some8) bad[8]=true;
        }
        for(int r=0;r<NR;r++){ if(ap[r]) app[r]++; if(bad[r]){ fail[r]++; if(shown[r]<verbose){shown[r]++; printf("RULE %d fails:",r); show(s);} } }
      }
      return;
    }
    for(int i=start;i<(int)masks.size();i++){ if(pos==(k>=2?1:0)&&(i%jobs)!=job) continue; f.push_back(masks[i]); rec(pos+1,i); f.pop_back(); }
  };
  rec(0,0);
  printf("k=%d nb=%d HP+ states=%lld\n",k,nb,nH);
  for(int r=0;r<NR;r++) printf("rule %d [%s]: applicable=%lld fail=%lld\n",r,names[r],app[r],fail[r]);
}
