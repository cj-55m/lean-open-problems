#include "lib.h"
// General connected graphs (stdin g6). Checks: C1,C2,C3,C4, R2 monotonicity + vertex/edge step + M5, series Lemma S, (E)=>(A), conj40.
long long cnt=0,crit=0,fail=0,nC3=0,nC4=0,nS=0,nVstep=0,nEstep=0,nEA=0,tight=0;
void F(const char*w,const G&g){ fail++; printf("FAIL %s %s\n",w,tog6(g).c_str()); }
int main(){ string s; while(getline(cin,s)){ G g; readg6(s,g); int n=g.n; u32 all=(1u<<n)-1; cnt++;
  int f=fnum(g), b=bnum(g), p=pnum(g); int tau=n-f;
  if(p+b+1>2*f) F("CONJ40",g); if(p+b+1==2*f) tight++;
  bool twoconn = n>=3; for(int v=0;v<n;v++) if(!connected(g,all&~(1u<<v))) twoconn=false;
  // per vertex
  vector<int> fv(n),bv(n),pv(n);
  for(int v=0;v<n;v++){ u32 m=all&~(1u<<v); fv[v]=fnum(g,m); bv[v]=bnum(g,m); pv[v]=pnum(g,m);
    if(fv[v]>f||fv[v]<f-1) F("M1",g); if(b>bv[v]+1||bv[v]>b) F("M2",g); if(p>pv[v]+1) F("M3",g);
    bool conjv = (n-1<2)|| !connected(g,m) ? false : (pv[v]+bv[v]+1<=2*fv[v]);
    if(connected(g,m)&&n-1>=2){ if(pv[v]+bv[v]+1<=2*fv[v] && (fv[v]<f || p+b<=pv[v]+bv[v])){ nVstep++; if(p+b+1>2*f) F("VSTEP",g);} }
  }
  // subsets: f(G[S])<=f(G) trivial by definition of brute force; check b and p monotone for D? skip
  bool allcrit=true; int ne=0;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++) if(g.a[x]>>y&1){ ne++; G h=dele(g,x,y); int fe=fnum(h), be=bnum(h), pe=pnum(h);
    if(pe<p) F("M4p",g); if(be<b) F("M4b",g); if(fe<f||fe>f+1) F("Efrange",g);
    if(twoconn && !connected(h,all)) F("M5",g);
    if(connected(h,all) && pe+be+1<=2*fe && fe<=f){ nEstep++; if(p+b+1>2*f) F("ESTEP",g); }
    if(fe==f+1){ nEA++; if(fv[x]!=f||fv[y]!=f) F("E=>A",g);
      // C2(i): every FVS of G-e of size tau-1 avoids x,y; G-T_e has exactly one cycle, through e
      bool found=false; for(u32 U=0;U<=all;U++) if(pc(U)==f+1 && acyclic(h,U)){ found=true; if(!(U>>x&1)||!(U>>y&1)) F("C2i-avoid",g);
        if(nedges(g,U)-pc(U)+ncomp(g,U)!=1) F("C2i-onecycle",g);
        // T_e+x, T_e+y FVS of G
        if(!acyclic(g,U&~(1u<<x))||!acyclic(g,U&~(1u<<y))) F("C2ii",g); }
      if(!found) F("C2found",g);
    } else allcrit=false;
    // C4
    if(pc(g.a[x])==2||pc(g.a[y])==2){ nC4++; if(fnum(g,all&~(1u<<x)&~(1u<<y))>f-1) F("C4",g); }
    // C3: subdivide xy by new vertex z=n
    if(n<=8){ G s2=h; s2.n=n+1; s2.a[n]=(1u<<x)|(1u<<y); s2.a[x]|=1u<<n; s2.a[y]|=1u<<n; nC3++;
      int f2=fnum(s2); if((n+1)-f2!=tau) F("C3tau",g);
      // tau(G'-xz)=tau(G'-zy)=tau(G-xy)
      if((n+1)-fnum(dele(s2,x,n))!=n-fe || (n+1)-fnum(dele(s2,y,n))!=n-fe) F("C3xz",g);
      if(n<=7) for(int u=0;u<n;u++)for(int w=u+1;w<n;w++) if((g.a[u]>>w&1)&&!(u==x&&w==y)){ if((n+1)-fnum(dele(s2,u,w))!=n-fnum(dele(g,u,w))) F("C3e'",g); }
    }
  }
  if(allcrit&&ne>0){ crit++; if(!twoconn) F("C1",g); for(int v=0;v<n;v++){ if(fv[v]!=f) F("C2f",g); if(pc(g.a[v])==1) F("C2iii",g);} }
  // series lemma S
  for(int x=0;x<n;x++)for(int y=0;y<n;y++) if(x<y&&(g.a[x]>>y&1)&&pc(g.a[x])==2&&pc(g.a[y])==2){ int a=__builtin_ctz(g.a[x]&~(1u<<y)), bb=__builtin_ctz(g.a[y]&~(1u<<x)); if(a==bb||(g.a[a]>>bb&1)) continue;
    nS++; G h=g; h.a[a]|=1u<<bb; h.a[bb]|=1u<<a; G gp=delv(h,(1u<<x)|(1u<<y)); u32 allp=(1u<<gp.n)-1;
    if(gp.n<2||!connected(gp,allp)) F("S1",g); if(bipartite(g,all)&&!bipartite(gp,allp)) F("S1bip",g);
    int fp=fnum(gp),bp=bnum(gp),pp=pnum(gp); if(p>pp+1) F("S2",g); if(b>bp+2) F("S3",g); if(f<fp+2) F("S4",g);
    if((2*f-p-b-1)<(2*fp-pp-bp-1)+1) F("S5",g); }
 }
 printf("graphs=%lld critical=%lld tight=%lld C3=%lld C4=%lld S=%lld vstep=%lld estep=%lld EA=%lld FAIL=%lld\n",cnt,crit,tight,nC3,nC4,nS,nVstep,nEstep,nEA,fail); }
