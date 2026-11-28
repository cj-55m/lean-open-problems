#include "lib.h"
// Referee 2 (R2): connected bipartite graphs from stdin (g6). argv[1] = level bitmask:
// 1: basic (p+nu<=f, L32, D3, Lemma N, HPF, 2M, K1, KE)   2: KV exact   4: KV6/KV7 inequalities   8: HL3 + Claim Z over all matchings
int n; G g; u32 ALL; vector<unsigned char> acy, fm, cpr; int col[20]; u32 X,Y;
long long noW6=0,noW67=0; bool w6,w7; long long cG=0,cGT=0,cK1=0,cKE=0,cKV=0,cKV6=0,cKV7=0,cZ=0,cN=0,cHPF=0,fail=0,eqPnu=0,tight40=0,cL32tight=0;
void FAIL(const char*w,u32 T=0,int v=-1){ fail++; printf("FAIL %s %s T=%u v=%d\n",w,tog6(g).c_str(),T,v); fflush(stdout);} 
// path system search: each t in list ts needs 2 nbrs within mask allowed[t]; deg cap 2; cap1 = mask of vertices with deg<=1; initial edges given
struct PS{ int deg[20], comp[20]; vector<int> ts; u32 nb[20]; u32 cap1;
  bool dfs(size_t i){ if(i==ts.size()) return true; int t=ts[i]; int c[20],k=0; u32 x=nb[t]; while(x){int e=__builtin_ctz(x);x&=x-1; if(deg[e]>=2)continue; if((cap1>>e&1)&&deg[e]>=1)continue; c[k++]=e;}
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){ int u=c[a],w=c[b]; if(comp[u]==comp[w])continue; int sv[20]; memcpy(sv,comp,sizeof sv); int cu=comp[u],cw=comp[w]; for(int j=0;j<n;j++) if(comp[j]==cw)comp[j]=cu; deg[u]++;deg[w]++; if(dfs(i+1))return true; deg[u]--;deg[w]--; memcpy(comp,sv,sizeof sv);} return false; }
  void init(){ for(int i=0;i<n;i++){deg[i]=0;comp[i]=i;} cap1=0; }
  void addedge(int a,int b){ deg[a]++;deg[b]++; int ca=comp[a],cb=comp[b]; for(int j=0;j<n;j++) if(comp[j]==cb)comp[j]=ca; }
};
int tauOf(u32 m){ return pc(m)-fm[m]; }
int main(int argc,char**argv){ int level=atoi(argv[1]); string s;
 while(getline(cin,s)){ readg6(s,g); n=g.n; ALL=(1u<<n)-1; u32 N=1u<<n; cG++;
  // bipartition
  { for(int i=0;i<n;i++)col[i]=-1; col[0]=0; vector<int> st{0}; while(!st.empty()){int v=st.back();st.pop_back(); u32 x=g.a[v]; while(x){int w=__builtin_ctz(x);x&=x-1; if(col[w]<0){col[w]=1-col[v];st.push_back(w);} else if(col[w]==col[v]){printf("NOTBIP\n");return 1;}}} X=Y=0; for(int i=0;i<n;i++) (col[i]?Y:X)|=1u<<i; }
  acy.assign(N,0); fm.assign(N,0); cpr.assign(N,0); acy[0]=1;
  for(u32 m=1;m<N;m++){ // acyclic iff exists v of deg<=1 in m with acy[m-v]
    bool ok=false; u32 x=m; while(x){int v=__builtin_ctz(x);x&=x-1; if(pc(g.a[v]&m)<=1){ ok=acy[m^(1u<<v)]; break; } } acy[m]=ok;
    int b=ok?pc(m):0; if(!ok){ x=m; while(x){int v=__builtin_ctz(x);x&=x-1; b=max(b,(int)fm[m^(1u<<v)]);} } fm[m]=b; }
  int f=fm[ALL], tau=n-f; int p=pnum(g);
  // matching number by DP over masks
  int nu; { vector<unsigned char> mm(N,0); for(u32 m=1;m<N;m++){ int v=__builtin_ctz(m); u32 r=m^(1u<<v); int b=mm[r]; u32 x=g.a[v]&r; while(x){int w=__builtin_ctz(x);x&=x-1; b=max(b,1+mm[r^(1u<<w)]);} mm[m]=b;} nu=mm[ALL]; }
  if(p+nu>f) FAIL("p+nu<=f"); if(p+nu==f) eqPnu++; if(p+n+1>2*f) FAIL("conj40bip"); if(p+n+1==2*f) tight40++; if(f<n-nu+1) FAIL("f>=alpha+1");
  if(n-p < (3*tau+1)/2) FAIL("L32"); if(n-p<2*tau+1) FAIL("l>=2tau+1");
  if(tau==0) continue;
  if(level&6){ for(u32 m=0;m<N;m++){ int c=0; u32 rem=m; while(rem){ u32 fr=rem&-rem, comp=0; while(fr){comp|=fr; u32 nf=0,x=fr; while(x){int v=__builtin_ctz(x);x&=x-1;nf|=g.a[v];} fr=nf&m&~comp;} if(pc(comp)>=2)c++; rem&=~comp;} cpr[m]=c; } }
  for(u32 T=0;T<N;T++){ if(pc(T)!=tau||!acy[ALL^T]) continue; cGT++; u32 Fm=ALL^T; u32 TX=T&X, TY=T&Y;
   if(level&1){
    if(tauOf(ALL^TY)!=pc(TX)||tauOf(ALL^TX)!=pc(TY)) FAIL("D3",T);
    for(int side=0;side<2;side++){ u32 Ts=side?TY:TX; if(!Ts)continue;
      for(u32 Tp=Ts;Tp;Tp=(Tp-1)&Ts){ u32 NF=0,x=Tp; while(x){int t=__builtin_ctz(x);x&=x-1;NF|=g.a[t]&Fm;} cN++; if(pc(NF)<pc(Tp)+1) FAIL("LemmaN",T); }
      for(u32 Sx=Fm;;Sx=(Sx-1)&Fm){ int c=0; u32 x=Ts; while(x){int t=__builtin_ctz(x);x&=x-1; if(pc(g.a[t]&Fm&~Sx)<=1)c++;} cHPF++; if(c>pc(Sx)) FAIL("HPF",T); if(!Sx)break; }
    }
    // 2M: subgraph Q of T-F edges, deg 2 at T, deg<=2 at F (cycles allowed): brute backtracking without acyclicity
    { int d[20]={0}; vector<int> ts; for(int t=0;t<n;t++) if(T>>t&1)ts.push_back(t); function<bool(size_t)> rec=[&](size_t i){ if(i==ts.size())return true; int t=ts[i]; u32 x=g.a[t]&Fm; for(u32 a=x;a;a&=a-1)for(u32 b=a&(a-1);b;b&=b-1){int u=__builtin_ctz(a),w=__builtin_ctz(b); if(d[u]>=2||d[w]>=2)continue; d[u]++;d[w]++; if(rec(i+1))return true; d[u]--;d[w]--;} return false;}; if(!rec(0)) FAIL("2M",T); }
    // K1: every v in F: path system in H (T-F edges only) with deg v<=1.  KE: every F-edge ab prescribed.
    { PS ps; ps.ts.clear(); for(int t=0;t<n;t++) if(T>>t&1){ps.ts.push_back(t); ps.nb[t]=g.a[t]&Fm;}
      // heuristic: first find one system, record non-interior set
      ps.init(); if(!ps.dfs(0)) FAIL("ClaimK-system",T); u32 nonint=0; for(int v=0;v<n;v++) if((Fm>>v&1)&&ps.deg[v]<=1) nonint|=1u<<v;
      for(int v=0;v<n;v++) if(Fm>>v&1){ cK1++; if(nonint>>v&1)continue; ps.init(); ps.cap1=1u<<v; if(!ps.dfs(0)) FAIL("K1",T,v); else for(int w=0;w<n;w++) if((Fm>>w&1)&&ps.deg[w]<=1) nonint|=1u<<w; }
      for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if((Fm>>a&1)&&(Fm>>b&1)&&(g.a[a]>>b&1)){ cKE++; ps.init(); ps.addedge(a,b); if(!ps.dfs(0)) FAIL("KE",T,a*100+b); }
    }
   }
   if(level&6){ // exact l(G,T,v)
    static vector<u32> R[16]; for(int s0=0;s0<n;s0++){ auto&r=R[s0]; r.assign(N,0); r[1u<<s0]=1u<<s0; for(u32 m=1;m<N;m++){ if(!r[m])continue; u32 e=r[m]; while(e){int v=__builtin_ctz(e);e&=e-1; u32 x=g.a[v]&~m; if(T>>v&1)x&=~T; while(x){int w=__builtin_ctz(x);x&=x-1; r[m|1u<<w]|=1u<<w;}} } }
    for(int v=0;v<n;v++){ u32 bad=T&~(1u<<v); static vector<unsigned char> good,cov; good.assign(N,0); cov.assign(N,200);
      for(u32 m=1;m<N;m++){ bool ok=false; u32 ss=m&~bad; while(ss&&!ok){int s0=__builtin_ctz(ss);ss&=ss-1; u32 e=R[s0][m]&~bad; if(!e)continue; if(!(m>>v&1)||s0==v||(e>>v&1)) ok=true; } good[m]=ok; }
      cov[0]=0; for(u32 m=1;m<N;m++){ u32 low=m&-m,rest=m^low; int b=200; for(u32 q=rest;;q=(q-1)&rest){ if(good[q|low]&&cov[rest^q]+1<b)b=cov[rest^q]+1; if(!q)break;} cov[m]=b; }
      int l = cov[ALL]>=200 ? -1000 : n-cov[ALL]; cKV++; if(l<2*tau+1) FAIL("KV",T,v);
      if(level&4){
        // KV6: paths from v
        int path[20]; function<void(int,u32)> dfs=[&](int k,u32 Xm){ int last=path[k-1];
          if(Xm==ALL && (!(T>>last&1)||k==1)) w6=true;
          if(Xm!=ALL && tauOf(ALL^Xm)==tau-pc(T&Xm)){ int base=2*(tau-pc(T&Xm))+cpr[ALL^Xm]; int tx=pc(T&Xm),cp=cpr[ALL^Xm];
            if((!(T>>last&1)||k==1) && k-1+cp>=2*tx+1) w6=true; if((g.a[last]&~Xm&~T) && k+cp>=2*tx+1) w6=true;
            if(!(T>>last&1)||k==1){ cKV6++; if(l<k-1+base) FAIL("KV6b",T,v); }
            if(g.a[last]&~Xm&~T){ cKV6++; if(l<k+base) FAIL("KV6c",T,v); } }
          u32 x=g.a[last]&~Xm; if(T>>last&1)x&=~T; while(x){int w=__builtin_ctz(x);x&=x-1; path[k]=w; dfs(k+1,Xm|1u<<w);} };
        w6=w7=false; path[0]=v; dfs(1,1u<<v);
        // KV7: detached paths Q avoiding v, ends outside T
        function<void(int,u32,int)> dq=[&](int k,u32 Q,int first){ int last=path[k-1];
          if(!(T>>last&1) && first<=last && tauOf(ALL^Q)==tau-pc(T&Q)){ cKV7++; if(l<k-1+2*(tau-pc(T&Q))+cpr[ALL^Q]) FAIL("KV7",T,v); if(k+cpr[ALL^Q]>=2*pc(T&Q)+2) w7=true; }
          u32 x=g.a[last]&~Q&~(1u<<v); if(T>>last&1)x&=~T; while(x){int w=__builtin_ctz(x);x&=x-1; path[k]=w; dq(k+1,Q|1u<<w,first);} };
        for(int a=0;a<n;a++) if(a!=v&&!(T>>a&1)){ path[0]=a; dq(1,1u<<a,a); }
        if(!w6){ noW6++; if(n<=9) printf("noKV6witness %s T=%u v=%d\n",tog6(g).c_str(),T,v); } if(!w6&&!w7) noW67++;
      }
    }
   }
   if(level&8){ // all matchings M: HL3 (Hall) and Claim Z
    int mate[20]; for(int i=0;i<n;i++)mate[i]=-1; vector<int> ts; for(int t=0;t<n;t++) if(T>>t&1)ts.push_back(t);
    function<void(int)> em=[&](int v){ if(v==n){ cZ++;
        // HL3: matching N saturating T in E(T,F)\M
        { u32 used=0; function<bool(size_t)> h=[&](size_t i){ if(i==ts.size())return true; int t=ts[i]; u32 x=g.a[t]&Fm&~used; if(mate[t]>=0)x&=~(1u<<mate[t]); while(x){int u=__builtin_ctz(x);x&=x-1; used|=1u<<u; if(h(i+1))return true; used&=~(1u<<u);} return false;}; if(!h(0)) FAIL("HL3",T); }
        { int comp[20]; for(int i=0;i<n;i++)comp[i]=i; for(int i=0;i<n;i++) if(mate[i]>i){ comp[mate[i]]=i; }
          u32 used=0; function<bool(size_t)> h=[&](size_t i){ if(i==ts.size())return true; int t=ts[i]; u32 x=g.a[t]&Fm&~used; if(mate[t]>=0)x&=~(1u<<mate[t]); while(x){int u=__builtin_ctz(x);x&=x-1; if(comp[u]==comp[t])continue; int sv[20]; memcpy(sv,comp,sizeof sv); int cu=comp[u],ct=comp[t]; for(int j=0;j<n;j++) if(comp[j]==cu)comp[j]=ct; used|=1u<<u; if(h(i+1))return true; used&=~(1u<<u); memcpy(comp,sv,sizeof sv);} return false;}; if(!h(0)) FAIL("ClaimZ",T); }
        return; }
      if(mate[v]>=0){ em(v+1); return; } em(v+1); u32 x=g.a[v]>>(v+1)<<(v+1); while(x){int w=__builtin_ctz(x);x&=x-1; if(mate[w]>=0)continue; mate[v]=w;mate[w]=v; em(v+1); mate[v]=mate[w]=-1; } };
    em(0); }
  }
 }
 printf("noKV6wit=%lld noKV6or7wit=%lld ",noW6,noW67); printf("graphs=%lld GT=%lld eq(p+nu=f)=%lld tight40=%lld N=%lld HPF=%lld K1=%lld KE=%lld KV=%lld KV6=%lld KV7=%lld Z=%lld FAIL=%lld\n",cG,cGT,eqPnu,tight40,cN,cHPF,cK1,cKE,cKV,cKV6,cKV7,cZ,fail); }
