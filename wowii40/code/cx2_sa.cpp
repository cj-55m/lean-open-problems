// cx2_sa: seeded simulated annealing inside / towards the residual domain (2-connected, p > scat), minimising slack = 2f-b-p-1.
// usage: cx2_sa mode n iters seed seedfile [T0]
//   mode 1: bipartite (bipartition of the seed kept; new vertices get a random side)       -> H1 domain
//   mode 0: arbitrary graphs                                                              -> full domain
//   mode 2: non-bipartite with penalty unless every max induced bipartite B has p(G[B])<p -> H2 domain
// seedfile: graph6 as last token of each line, only seeds with <= n vertices are used; a seed is extended to n vertices by
//   adding vertices one at a time with 2-3 random neighbours (other side in mode 1).
// objective = slack + 10[p=1] + 6[not 2-connected] + 6[scat>=p] (+ mode 2: 5[bipartite] + 3[not H2OK])
// output: "DOM mode n p scat f b slack h2 g6" every time a graph IN the domain (mode 2: in the H2 domain) is accepted whose
//   (slack, p-scat) record improves;   "CX ..." if slack < 0 anywhere (must be re-verified independently).
#include "cx2_lib.h"
int mode; int side[32];
int INDOM, SLACK;
int evalObj(){ u32 full=(1u<<n)-1; evalP(); evalFB(mode==2); SLACK=2*F-B-P-1; int obj=SLACK; INDOM=0; SC=-99; H2OK=0;
  if(P==1) return obj+10+12;
  bool tc=twoconn(); int sc=evalScat(P); bool scok= sc<P;
  if(!tc) obj+=6; if(!scok) obj+=6;
  INDOM = tc&&scok;
  if(mode==2){ if(BIP) obj+=5; else { evalH2(); if(!H2OK) obj+=3; } INDOM = INDOM && !BIP && H2OK; }
  (void)full; return obj; }
int main(int argc,char**argv){ mode=atoi(argv[1]); int N=atoi(argv[2]); long iters=atol(argv[3]); mt19937_64 rng(atoll(argv[4])); double T0=argc>6?atof(argv[6]):1.2;
  vector<string> seeds; { ifstream in(argv[5]); string l; while(getline(in,l)){ if(l.empty()||l[0]=='>') continue; size_t q=l.rfind(' '); string g=(q==string::npos)?l:l.substr(q+1); int sn=g[0]-63; if(sn>=3&&sn<=N) seeds.push_back(g);} }
  if(seeds.empty()){ fprintf(stderr,"no seeds\n"); return 1; }
  uniform_real_distribution<double> U(0,1); map<int,int> rec; // p-scat -> best slack in domain
  for(int restart=0;restart<1000000;restart++){
    string g=seeds[rng()%seeds.size()]; readg6(g.c_str()); u32 fullS=(1u<<n)-1;
    if(mode==1&&!bipf(fullS)) continue; // (fix 20:45: a non-bipartite seed used to leak non-bipartite graphs into mode 1; mode-1 output must be re-checked with cx2_eval, bip=1)
    // 2-colour seed
    for(int i=0;i<32;i++)side[i]=-1; for(int s=0;s<n;s++) if(side[s]<0){ side[s]=0; vector<int> st{s}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 t=adj[v];t;t&=t-1){int u=__builtin_ctz(t); if(side[u]<0){side[u]=1-side[v];st.push_back(u);} } } }
    (void)fullS;
    while(n<N){ int v=n; side[v]=rng()%2; vector<int> cand; for(int u=0;u<n;u++) if(mode!=1||side[u]!=side[v]) cand.push_back(u); if(cand.size()<2){side[v]=1-side[v]; continue;}
      shuffle(cand.begin(),cand.end(),rng); int k=2+rng()%2; adj[v]=0; for(int i=0;i<k&&i<(int)cand.size();i++){adj[v]|=1u<<cand[i]; adj[cand[i]]|=1u<<v;} n++; }
    u32 full=(1u<<n)-1; int cur=evalObj(); double T=T0;
    auto report=[&](){ if(SLACK<0){ printf("CX mode=%d n=%d p=%d f=%d b=%d slack=%d %s\n",mode,n,P,F,B,SLACK,g6str().c_str()); fflush(stdout);}
      if(INDOM){ if(SC<=-99||SC>=P) return; int key=P-SC; if(!rec.count(key)||SLACK<rec[key]){ rec[key]=SLACK; printf("DOM %d %d %d %d %d %d %d %d %s\n",mode,n,P,SC,F,B,SLACK,H2OK,g6str().c_str()); fflush(stdout);} } };
    report();
    for(long it=0;it<iters;it++,T=max(0.12,T*0.999)){
      int nf=1+(U(rng)<0.3)+(U(rng)<0.1); int fi[3],fj[3]; bool ok=true;
      for(int q=0;q<nf;q++){ int i=rng()%n,j=rng()%n; if(i==j||(mode==1&&side[i]==side[j])){ok=false;nf=q;break;} fi[q]=i;fj[q]=j; adj[i]^=1u<<j; adj[j]^=1u<<i; }
      auto undo=[&](){ for(int q=nf-1;q>=0;q--){adj[fi[q]]^=1u<<fj[q]; adj[fj[q]]^=1u<<fi[q];} };
      if(!ok||comps(full)!=1){ undo(); continue; }
      int nw=evalObj();
      if(nw<=cur||U(rng)<exp((cur-nw)/T)){ cur=nw; report(); } else undo();
    }
    printf("END mode=%d n=%d restart=%d cur=%d\n",mode,n,restart,cur); fflush(stdout);
    if(argc>7 && restart+1>=atoi(argv[7])) break;
  }
}
