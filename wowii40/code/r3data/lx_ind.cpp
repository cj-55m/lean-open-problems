// lx_ind.cpp (R3 p1-counterexample-data, round 3): the unified hypothesis LX and whether it is an INDUCTIVE invariant.
// State: sets A_t (t in T), a linear forest L0 on B, U subset B; w(b) = deg_L0(b) + [b in U] (must be <= 2).
// c*(S) = #{ t : A_t - S meets at most one L0-component }   (components of (B, L0); isolated elements are singleton components)
// LX(state):  2 c*(S) <= 2|S| - w(S) + 1  for all S subset B.          (L0 = U = empty: LX = HP.  L0 = empty: LX = PCAP hypothesis.)
// Goal(state): 2-subsets e_t subset A_t with L0 + {e_t} a linear forest and final degree <= 2 - [b in U].
// STEP(state): exists t and {a,b} subset A_t, a,b in different components, w(a),w(b) <= 1, such that the state (T - t, L0 + ab, U) satisfies LX.
// If STEP holds for every LX state with T nonempty, Goal follows for every LX state by induction (hence P1, PCAP and the L0-version).
// usage: genbg -q -d2:1 k m | lx_ind k maxU [sample_mod sample_res]   (all linear forests L0 on B; all U with |U| <= maxU)
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int k,mB; u32 A[8];
struct LF{ int deg[12]; int comp[12]; vector<pair<int,int>> e; };
vector<LF> forests;
void genLF(int m){ // all linear forests on m labelled vertices, by edge subsets in lex order with deg<=2 and acyclic
  vector<pair<int,int>> E; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)E.push_back({i,j});
  function<void(int,LF&)> rec=[&](int i,LF&f){ if(i==(int)E.size()){forests.push_back(f);return;} rec(i+1,f);
    int a=E[i].first,b=E[i].second; if(f.deg[a]<2&&f.deg[b]<2&&f.comp[a]!=f.comp[b]){ LF g=f; g.deg[a]++;g.deg[b]++; int cb=g.comp[b]; for(int v=0;v<m;v++)if(g.comp[v]==cb)g.comp[v]=g.comp[a]; g.e.push_back(E[i]); rec(i+1,g);} };
  LF f; for(int v=0;v<12;v++){f.deg[v]=0;f.comp[v]=v;} rec(0,f); }
// LX test for sets in mask tm, given w[], comp[]
bool LX(int tm,const int*w,const int*comp){ u32 full=1u<<mB;
  for(u32 S=0;S<full;S++){ int ws=0,s=__builtin_popcount(S); for(int i=0;i<mB;i++) if((S>>i)&1) ws+=w[i]; int c=0;
    for(int t=0;t<k;t++) if((tm>>t)&1){ u32 X=A[t]&~S; u32 cm=0; while(X){int a=__builtin_ctz(X);X&=X-1; cm|=1u<<comp[a];} if(__builtin_popcount(cm)<=1)c++; }
    if(2*c>2*s-ws+1) return false; }
  return true; }
// goal solver
int capv[12],dg[12],cp[12],ordv[8]; bool found;
void rec(int i,int tm){ if(found)return; if(!tm){found=true;return;}
  int bt=-1,bk=99; for(int t=0;t<k;t++) if((tm>>t)&1){int c=0; for(int a=0;a<mB;a++) if(((A[t]>>a)&1)&&dg[a]<capv[a])c++; if(c<bk){bk=c;bt=t;}}
  if(bk<2)return; int t=bt;
  for(int a=0;a<mB&&!found;a++) if(((A[t]>>a)&1)&&dg[a]<capv[a]) for(int b=a+1;b<mB&&!found;b++) if(((A[t]>>b)&1)&&dg[b]<capv[b]&&cp[a]!=cp[b]){
    int sc[12]; memcpy(sc,cp,sizeof sc); int cb=cp[b]; for(int v=0;v<mB;v++)if(cp[v]==cb)cp[v]=cp[a]; dg[a]++;dg[b]++; rec(i+1,tm&~(1<<t)); dg[a]--;dg[b]--; memcpy(cp,sc,sizeof sc);} }
char buf[256]; ll nstate=0,nlx=0,nstepfail=0,ngoalfail=0,ngraphs=0,shown=0; ll byL[8][2];
void show(const char*tag,int tm,const LF&f,u32 U){ printf("%s %s sets:",tag,buf); for(int t=0;t<k;t++) if((tm>>t)&1){printf(" {");for(int b=0;b<mB;b++)if((A[t]>>b)&1)printf("%d",b);printf("}");}
  printf(" L0:"); for(auto&e:f.e)printf(" %d-%d",e.first,e.second); printf(" U=%x\n",U); fflush(stdout);}
int main(int argc,char**argv){ k=atoi(argv[1]); int maxU=atoi(argv[2]); int smod=argc>4?atoi(argv[3]):1, sres=argc>4?atoi(argv[4]):0; u32 adj[32]; ll gi=0;
  while(fgets(buf,256,stdin)){ int n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; if((gi++)%smod!=sres) continue; mB=n-k; if(forests.empty()) genLF(mB); ngraphs++; for(int t=0;t<k;t++)A[t]=adj[t]>>k;
    int tm=(1<<k)-1;
    for(auto&f:forests) for(u32 U=0;U<(1u<<mB);U++){ if(__builtin_popcount(U)>maxU)continue; int w[12]; bool ok=true; for(int i=0;i<mB;i++){w[i]=f.deg[i]+((U>>i)&1); if(w[i]>2)ok=false;} if(!ok)continue;
      nstate++; if(!LX(tm,w,f.comp)) continue; nlx++; byL[min<int>(f.e.size(),7)][0]++;
      // STEP
      bool step=false;
      for(int t=0;t<k&&!step;t++) for(int a=0;a<mB&&!step;a++) if(((A[t]>>a)&1)&&w[a]<=1) for(int b=a+1;b<mB&&!step;b++) if(((A[t]>>b)&1)&&w[b]<=1&&f.comp[a]!=f.comp[b]){
        int w2[12],c2[12]; memcpy(w2,w,sizeof w2); memcpy(c2,f.comp,sizeof c2); w2[a]++;w2[b]++; int cb=c2[b]; for(int v=0;v<mB;v++)if(c2[v]==cb)c2[v]=c2[a];
        if(LX(tm&~(1<<t),w2,c2)) step=true; }
      // GOAL
      for(int i=0;i<mB;i++){capv[i]=2-((U>>i)&1); dg[i]=f.deg[i]; cp[i]=f.comp[i];} found=false; rec(0,tm);
      if(!found){ ngoalfail++; show("GOAL-FAIL",tm,f,U); }
      if(!step){ nstepfail++; byL[min<int>(f.e.size(),7)][1]++; if(shown++<40) show(found?"STEP-FAIL(goal ok)":"STEP-FAIL(goal FAIL)",tm,f,U); }
    } }
  printf("k=%d m=%d maxU=%d graphs=%lld forests=%zu states=%lld LX=%lld goal-fail=%lld step-fail=%lld | by |L0|: ",k,mB,maxU,ngraphs,forests.size(),nstate,nlx,ngoalfail,nstepfail);
  for(int l=0;l<8;l++) if(byL[l][0]) printf(" %d:%lld/%lld",l,byL[l][1],byL[l][0]); printf("\n"); }
