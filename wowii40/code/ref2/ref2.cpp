// Referee 2 independent checker. Reads graph6 (n<=10) on stdin; tests every R1 lemma inequality.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned int u32;
#define PC __builtin_popcount
map<string,long long> cnt, fail; map<string,string> firstfail;
string curg6;
static inline void chk(const char*name,bool ok,int extra=-1){ cnt[name]++; if(!ok){ if(!fail[name]++) firstfail[name]=curg6+" x="+to_string(extra);} }
const int MX=10;
struct GR{
  int n; u32 adj[MX]; u32 full;
  vector<char> isF,isB,isSt,isI; vector<signed char> fs,bs,sts,al,ncomp,ntc,p,mm; vector<array<signed char,MX>> pv; vector<array<unsigned short,MX>> ends; vector<unsigned short> endset;
  u32 compOf(u32 mask,int v){ u32 c=1u<<v,fr=c; while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 nb=adj[x]&mask&~c;c|=nb;fr|=nb;} return c;}
  void build(bool light){
    full=(1u<<n)-1; int N=1<<n;
    isF.assign(N,0);isB.assign(N,0);isSt.assign(N,0);isI.assign(N,0);fs.assign(N,0);bs.assign(N,0);sts.assign(N,0);al.assign(N,0);ncomp.assign(N,0);ntc.assign(N,0);p.assign(N,0);mm.assign(N,0);
    ends.assign(N,array<unsigned short,MX>());endset.assign(N,0);
    for(u32 m=0;m<(u32)N;m++){
      // components, edges
      int e=0,c=0,nt=0; u32 rem=m; bool bip=true; 
      for(int v=0;v<n;v++) if(m>>v&1) e+=PC(adj[v]&m); e/=2;
      while(rem){int v=__builtin_ctz(rem); u32 cm=compOf(m,v); rem&=~cm; c++; if(PC(cm)>=2)nt++;
        // 2-colour comp
        u32 A=1u<<v,Bc=0,fr=A; bool side=0; u32 seen=A;
        while(fr){ u32 nx=0; for(u32 t=fr;t;t&=t-1){int x=__builtin_ctz(t); nx|=adj[x]&cm;} if(nx&fr)bip=false; if(side==0){ if(nx&A)bip=false; Bc|=nx;} else { if(nx&Bc)bip=false; A|=nx;} nx&=~seen; seen|=nx; fr=nx; side=!side; if(!bip)break;}
      }
      ncomp[m]=c; ntc[m]=nt; isF[m]=(e==PC(m)-c); isB[m]=bip; isI[m]=(e==0);
      bool st=isF[m]; if(st) for(int v=0;v<n&&st;v++) if(m>>v&1){ if(PC(adj[v]&m)>=2){ for(u32 t=adj[v]&m;t;t&=t-1){int w=__builtin_ctz(t); if(PC(adj[w]&m)>=2){st=false;break;}} } }
      isSt[m]=st;
      int bf=isF[m]?PC(m):0,bb=isB[m]?PC(m):0,bst=isSt[m]?PC(m):0,ba=isI[m]?PC(m):0;
      for(u32 t=m;t;t&=t-1){u32 s=m&~(t&-t); bf=max(bf,(int)fs[s]);bb=max(bb,(int)bs[s]);bst=max(bst,(int)sts[s]);ba=max(ba,(int)al[s]);}
      fs[m]=bf;bs[m]=bb;sts[m]=bst;al[m]=ba;
      if(m){int lo=__builtin_ctz(m); u32 r=m&~(1u<<lo); int best=mm[r]; for(u32 t=adj[lo]&r;t;t&=t-1){int w=__builtin_ctz(t); best=max(best,1+mm[r&~(1u<<w)]);} mm[m]=best;}
      // ham path ends
      unsigned short es=0;
      for(u32 t=m;t;t&=t-1){int u=__builtin_ctz(t); unsigned short r=0; u32 rest=m&~(1u<<u); if(!rest) r=1u<<u; else for(u32 q=adj[u]&rest;q;q&=q-1){int w=__builtin_ctz(q); r|=ends[rest][w];} ends[m][u]=r; if(r)es|=1u<<u;}
      endset[m]=es;
    }
    // p
    p[0]=0; for(u32 m=1;m<(u32)N;m++){ u32 lo=m&-m, rest=m^lo; int best=100; for(u32 s=rest;;s=(s-1)&rest){ if(endset[s|lo]) best=min(best,1+p[rest^s]); if(!s)break;} p[m]=best; }
    pv.assign(light?1:N,array<signed char,MX>());
    for(u32 m=(light?full:1);m<(u32)N;m++){ auto&a=pv[light?0:m]; for(int v=0;v<n;v++)a[v]=100; for(u32 s=m;s;s=(s-1)&m){ unsigned short es=endset[s]; if(!es)continue; int val=1+p[m^s]; for(u32 t=es;t;t&=t-1){int v=__builtin_ctz(t); if(val<a[v])a[v]=val;} } }
  }
  int PV(u32 m,int v){return pv[m][v];}
};
int scat(GR&g){int b=-100; for(u32 S=0;S<g.full;S++) b=max(b,(int)g.ncomp[g.full&~S]-PC(S)); return b;}
void testgraph(GR&g){
  int n=g.n; u32 F=g.full; int f=g.fs[F],b=g.bs[F],p=g.p[F];
  chk("conj40",p+b+1<=2*f);
  auto Phi=[&](u32 m){return 2*g.fs[m]-g.bs[m]-g.p[m];};
  auto PhiV=[&](u32 m,int v){return 2*g.fs[m]-g.bs[m]-g.PV(m,v);};
  for(int v=0;v<n;v++){ chk("S_endpoint",PhiV(F,v)>=1,v); chk("pv_range",g.PV(F,v)>=p&&g.PV(F,v)<=p+1,v);}
  // Fact 0 on all induced subgraphs (S verified on smaller connected graphs by this same run)
  for(u32 m=1;m<=F;m++){ chk("Fact0_Phi",Phi(m)>=g.ntc[m]); for(u32 t=m;t;t&=t-1){int u=__builtin_ctz(t); chk("Fact0_PhiU",PhiV(m,u)>=g.ntc[m]);} 
    // additivity sanity
    int v=__builtin_ctz(m); u32 c=g.compOf(m,v); if(c!=m){ chk("additive_f",g.fs[m]==g.fs[c]+g.fs[m^c]); chk("additive_b",g.bs[m]==g.bs[c]+g.bs[m^c]); chk("additive_p",g.p[m]==g.p[c]+g.p[m^c]); } }
  // Lemma P, (*) existence
  for(int v=0;v<n;v++){ bool star=false; 
    if(g.ends[F][v]) star=true;
    for(u32 X=1;X<F;X++) if(X>>v&1){ unsigned short es=g.ends[X][v]; if(!es)continue; u32 R=F^X; int df=f-g.fs[R],db=b-g.bs[R],cp=g.ntc[R];
      chk("P_b",PhiV(F,v)>=2*df-db-1+Phi(R)); chk("P_pv_b",g.PV(F,v)<=1+g.p[R]);
      if(2*df+cp>=db+2) star=true;
      for(u32 t=es;t;t&=t-1){int x=__builtin_ctz(t); u32 out=g.adj[x]&R; if(out&&2*df+cp>=db+1)star=true; for(u32 q=out;q;q&=q-1){int u=__builtin_ctz(q); chk("P_c",PhiV(F,v)>=2*df-db+PhiV(R,u)); chk("P_pv_c",g.PV(F,v)<=g.PV(R,u));}}
      if(PC(X)==2){ int a=__builtin_ctz(X^(1u<<v)); if(g.fs[R]<=f-1 && (g.adj[a]&R) && g.ntc[R]>=1) chk("pair_removal",PhiV(F,v)>=1); }
    }
    chk("STAR_peelable",star,v);
    // v-step
    {u32 R=F^(1u<<v); chk("v_step",PhiV(F,v)>=g.ntc[R]+2*(f-g.fs[R])-(b-g.bs[R]));}
  }
  // E2, E3
  for(int w=0;w<n;w++){ u32 R=F^(1u<<w); int df=f-g.fs[R],db=b-g.bs[R]; chk("onevertex_ranges",df>=0&&df<=1&&db>=0&&db<=1&&g.p[R]>=p-1&&g.p[R]<=p+1);
    for(int v=0;v<n;v++) if(v!=w){ int dp=g.PV(F,v)-g.PV(R,v); chk("E2_pv_le",dp<=1); chk("E2_identity",PhiV(F,v)==PhiV(R,v)+2*df-db-dp);
      if(df==1) chk("E2_i",PhiV(F,v)>=PhiV(R,v)); if(g.PV(R,v)>=g.PV(F,v)+1) chk("E2_ii",PhiV(F,v)>=PhiV(R,v)); if(db==0&&g.PV(R,v)>=g.PV(F,v)) chk("E2_iii",PhiV(F,v)>=PhiV(R,v)); }
    if(g.ncomp[R]>=2){ for(int v=0;v<n;v++) if(v!=w){ u32 C1=g.compOf(R,v); u32 rest=R^C1; 
        for(u32 t=rest;t;){ int x=__builtin_ctz(t); u32 C2=g.compOf(R,x); t&=~C2; u32 oth=rest^C2; int sumoth=0; for(u32 q=oth;q;){int y=__builtin_ctz(q); u32 C=g.compOf(R,y); q&=~C; sumoth+=Phi(C);} 
          for(u32 q=g.adj[w]&C2;q;q&=q-1){int u2=__builtin_ctz(q); chk("E3",PhiV(F,v)>=PhiV(C1,v)+PhiV(C2,u2)+sumoth-1);} } } }
  }
  // Lemma D / A / T1' / splitting / hub
  int sc=scat(g);
  chk("scat_le_p",sc<=p);
  int minBcap_cache=-1;(void)minBcap_cache;
  vector<u32> maxB; for(u32 m=1;m<=F;m++) if(g.isB[m]&&PC(m)==b) maxB.push_back(m);
  bool anyNT=false; for(u32 B:maxB){ chk("ntB_ge1",g.ntc[B]>=1); if(g.p[B]+g.ntc[B]>=p+1) anyNT=true; }
  bool hasSVR=false; bool twoconn=true;
  for(int v=0;v<n;v++){u32 R=F^(1u<<v); if(n>=3&&g.ncomp[R]!=1){twoconn=false;continue;} if(g.fs[R]==f-1||(g.bs[R]==b&&g.p[R]>=p)||g.p[R]==p+1)hasSVR=true;
     if(n>=3){ int val=(g.p[R]-p)+(g.bs[R]-b)+g.ntc[R]+2*(f-g.fs[R])-1; if(g.fs[R]==f-1) chk("D_A",val>=0); if(g.bs[R]==b&&g.ntc[R]>=1&&g.p[R]>=p) chk("D_B1",val>=0); if(g.p[R]==p+1) chk("D_B2",val>=0);
       if(val>=0) chk("validred_implies_conj",p+b+1<=2*f); } }
  if(n>=3&&p>=2) chk("SVR_claim_connected_p_ge2",hasSVR);
  for(u32 S=1;S<F;S++){ u32 R=F^S; 
    chk("D_main",g.p[R]+g.bs[R]+g.ntc[R]<=2*g.fs[R]);
    chk("split_bound",g.p[R]<=p+PC(S));
    chk("A_b_bound",b<=PC(S)+g.bs[R]); chk("A_f_bound",f>=g.fs[R]);
    int mn=100; for(u32 B:maxB) mn=min(mn,PC(S&B));
    chk("T1_sharp",2*f>=g.p[R]+b-mn+g.ntc[R]);
    for(u32 m=1;m<=F;m++) if(g.isB[m]&&0){}
    if(g.p[R]+g.ntc[R]>=p+PC(S)+1) chk("LemmaA_concl",p+b+1<=2*f);
    if(g.p[R]==p+PC(S)) for(u32 t=S;t;t&=t-1){int s=__builtin_ctz(t); chk("hub_cor",g.p[F^(1u<<s)]==p+1);}
    if(g.ncomp[R]-PC(S)==p) for(u32 t=S;t;t&=t-1){int s=__builtin_ctz(t); chk("scat_tight_hub",g.p[F^(1u<<s)]==p+1);}
    chk("scattering_bound_lean",g.ncomp[R]+b+1<=2*f+PC(S));
    chk("R3_noBonus_Sform(conj only)",2*f>=g.p[R]+b-PC(S)+g.ntc[R]+1);
  }
  // any induced bipartite B (not nec. max): 2f >= p(G-S)+|B|-|S∩B|+cnt  (follows from b(G-S)>=|B\S|)
  // sufficient conditions
  int al=g.al[F],mu=g.mm[F]; int kap=n-1; for(u32 S=0;S<F;S++) if(g.ncomp[F^S]>=2) kap=min(kap,PC(S));
  chk("suff_a",f>=al+1); chk("suff_b",p>=n-2*mu); chk("suff_e",p<=max(1,al-kap)); if(p+b<=2*al+1) chk("suff_c",p+b+1<=2*f); if(b<=al+kap+1) chk("suff_f",p+b+1<=2*f);
  // K_{1,1,n-2}
  // bipartite part
  if(g.isB[F]){
    // classes
    u32 A=1,fr=1,seen=1; bool side=0; u32 Bc=0; while(fr){u32 nx=0; for(u32 t=fr;t;t&=t-1) nx|=g.adj[__builtin_ctz(t)]; nx&=~seen; if(side==0)Bc|=nx; else A|=nx; seen|=nx; fr=nx; side=!side;}
    if(PC(A)<PC(Bc)) swap(A,Bc); int a=PC(A),bb=PC(Bc);
    chk("koenig",al==n-mu);
    chk("X1_p_ge_diff",p>=a-bb); int d=p-(a-bb); chk("X2_f_ge_a1",f>=a+1);
    chk("X1_equiv",(p+n+1<=2*f)==(f>=a+(d+2)/2));
    int q=p-(n-2*mu); chk("suff_d_equiv",(p+n+1<=2*f)==(f>=al+(q+2)/2));
    if(f==a+1) chk("ClaimT(open)",p<=a-bb+1);
    auto N2=[&](u32 U,u32 other){u32 r=0; for(u32 t=other;t;t&=t-1){int v=__builtin_ctz(t); if(PC(g.adj[v]&U)>=2) r|=1u<<v;} return r;};
    int st=g.sts[F]; chk("st_le_f",st<=f);
    for(int sidei=0;sidei<2;sidei++){ u32 P=sidei?A:Bc,O=sidei?Bc:A; for(u32 U=P;;U=(U-1)&P){ u32 n2=N2(U,O); u32 set=U|(O&~n2); chk("X3_starforest",g.isSt[set]); chk("X3_bound",st>=PC(U)+PC(O)-PC(n2));
        if(f==a+1&&bb>=2){ if(sidei==0) chk("X4_iii_B",PC(n2)>=PC(U)-1); else chk("X4_iii_A",PC(n2)+(a-bb)>=PC(U)-1); }
        if(a==bb&&a>=2&&f==a+1&&U&&U!=P){ u32 NU=0; for(u32 t=U;t;t&=t-1) NU|=g.adj[__builtin_ctz(t)]; chk("X4_iv_hall",PC(NU)>=PC(U)+1); }
        if(!U)break; } }
    if(f==a+1&&bb>=2){ for(u32 t=Bc;t;t&=t-1) for(u32 s=t&(t-1);s;s&=s-1){int u=__builtin_ctz(t),w=__builtin_ctz(s); chk("X4_i",PC(g.adj[u]&g.adj[w])>=2);} 
      if(a==bb) for(u32 t=A;t;t&=t-1) for(u32 s=t&(t-1);s;s&=s-1){int u=__builtin_ctz(t),w=__builtin_ctz(s); chk("X4_ii",PC(g.adj[u]&g.adj[w])>=2);} }
    if(a==bb&&a>=2&&f==a+1){ chk("p2shape_P2_alpha",al==a); chk("p2shape_P2_pm",mu==a); chk("p2shape_P3_scat",sc<=1);
      if(p>=2) chk("p2shape_violates",!(p+n+1<=2*f)); chk("TIGHT_BALANCED_TRACEABLE(open)",p==1); }
    if(p==2) chk("p2shape_1",(!(p+n+1<=2*f))==(a==bb&&f==a+1));
    // star-forest
    if(p<=sc) chk("ST1",2*st>=n+p+1); if(p<=a-bb+1) chk("ST3",2*st>=n+p+1); chk("ST_general(conj)",2*st>=n+p+1); chk("ST3_st_ge",st>=a+1);
    for(u32 S=1;S<F;S++){u32 R=F^S; chk("ST2_union",st>=g.sts[R]);} 
    for(int v=0;v<n;v++) chk("ST2_v",g.sts[F^(1u<<v)]>=st-1);
    // one-sided forest claim R1 (refuted at n=10)
    { int best=0; for(u32 m=1;m<=F;m++) if(g.isF[m]&&((m&A)==A||(m&Bc)==Bc)) best=max(best,PC(m)); chk("R1_onesided_claim(refuted n=10)",2*best>=n+p+1); }
  }
  // edge deletions
  for(int u=0;u<n;u++) for(int w=u+1;w<n;w++) if(g.adj[u]>>w&1){ GR h; h.n=n; for(int i=0;i<n;i++)h.adj[i]=g.adj[i]; h.adj[u]&=~(1u<<w); h.adj[w]&=~(1u<<u); h.build(true); u32 HF=h.full; int hf=h.fs[HF],hb=h.bs[HF],hp=h.p[HF];
      chk("edge_f_range",hf>=f&&hf<=f+1); chk("edge_b_mono",hb>=b); chk("edge_p_mono",hp>=p);
      if(g.isB[F]){ chk("ST2_edge",h.sts[HF]>=g.sts[F]); }
      if(hf==f){ for(int v=0;v<n;v++){ chk("E1",2*f-b-g.PV(F,v)>=2*hf-hb-h.pv[0][v],v);} chk("E1_plain",2*f-b-p>=2*hf-hb-hp); if(h.ncomp[HF]==1) chk("LemmaE",(2*f-b-p)>=(2*hf-hb-hp)); 
         if(h.ncomp[HF]>1) chk("bridge_f_equal",true); }
      if(h.ncomp[HF]>1) chk("bridge_keeps_f",hf==f);
  }
  // non-edges: P4 for balanced bipartite f=m+1
  if(g.isB[F]&&n%2==0&&n>=4&&f==n/2+1){ u32 A=1,fr=1,seen=1; bool side=0; u32 Bc=0; while(fr){u32 nx=0; for(u32 t=fr;t;t&=t-1) nx|=g.adj[__builtin_ctz(t)]; nx&=~seen; if(side==0)Bc|=nx; else A|=nx; seen|=nx; fr=nx; side=!side;}
    if(PC(A)==PC(Bc)) for(u32 t=A;t;t&=t-1) for(u32 s=Bc;s;s&=s-1){int u=__builtin_ctz(t),w=__builtin_ctz(s); if(!(g.adj[u]>>w&1)){ GR h; h.n=n; for(int i=0;i<n;i++)h.adj[i]=g.adj[i]; h.adj[u]|=1u<<w; h.adj[w]|=1u<<u; h.build(true); chk("p2shape_P4",h.fs[h.full]==f); } } }
}
// disconnected test for P0
void testdisc(GR&g){ int n=g.n; u32 F=g.full; if(g.ncomp[F]==1||!g.isB[F]||n%2||n<4) return; int m=n/2; 
  // possible |X| sums
  set<int> sums={0}; for(u32 rem=F;rem;){int v=__builtin_ctz(rem); u32 c=g.compOf(F,v); rem&=~c; u32 A=1u<<v,fr=A,seen=A,Bc=0; bool side=0; while(fr){u32 nx=0; for(u32 t=fr;t;t&=t-1) nx|=g.adj[__builtin_ctz(t)]&c; nx&=~seen; if(side==0)Bc|=nx; else A|=nx; seen|=nx; fr=nx; side=!side;} set<int> ns; for(int s:sums){ns.insert(s+PC(A));ns.insert(s+PC(Bc));} sums=ns; }
  if(sums.count(m)) chk("p2shape_P0_disconnected_balanced_has_f_ge_m2",g.fs[F]>=m+2); }
int main(int argc,char**argv){ int mode=argc>1?atoi(argv[1]):0; string s; long long ng=0;
  while(getline(cin,s)){ if(s.empty())continue; curg6=s; GR g; g.n=s[0]-63; int n=g.n; for(int i=0;i<n;i++)g.adj[i]=0; int k=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int byte=s[1+k/6]-63; if(byte>>(5-k%6)&1){g.adj[i]|=1u<<j;g.adj[j]|=1u<<i;} k++; }
    if(mode==1){ g.build(true); testdisc(g);} else { g.build(false); if(g.ncomp[g.full]!=1){cerr<<"disconnected input\n";continue;} testgraph(g);} ng++; }
  printf("graphs %lld\n",ng); for(auto&kv:cnt) printf("%-50s checked %12lld fail %lld %s\n",kv.first.c_str(),kv.second,fail[kv.first],fail[kv.first]?firstfail[kv.first].c_str():"");
}
