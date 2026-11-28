// cx2_hub: structured generator of domain graphs "K_{h,h} + gadget".
//   G(Gamma, A, h): hubs H (h vertices), free vertices I' (h vertices, each adjacent to all hubs and nothing else),
//   gadget Gamma (connected, from stdin as graph6), attachment set A subset V(Gamma), every vertex of A adjacent to all hubs.
//   Fact (easy): G is traceable iff Gamma has a Hamiltonian path with an end in A (one free vertex must be a path end and the hubs
//   have exactly one spare path-slot), so we enumerate all A (|A|>=2) inside the set of NON-ends of Hamiltonian paths of Gamma.
//   n = 2h + |Gamma|.   Generalises the slack-2 graph J??EDER~Fw? (h=2, Gamma = K_4 with three pendant vertices, A = pendants + one K_4 vertex).
// usage: geng -c g | cx2_hub h [thr]     prints "HUB n p scat f b slack bip h2 g6" for domain graphs with slack <= thr (default 2),
//   and "SUM gadgets candidates domain hist..." at the end.  optional extra free vertices: env FREE (default h)
#include "cx2_lib.h"
int main(int argc,char**argv){ int h=atoi(argv[1]); int thr=argc>2?atoi(argv[2]):2; int nfree=getenv("FREE")?atoi(getenv("FREE")):h; static char line[256]; long ng=0,nc=0,nd=0; map<int,long> hist; map<int,long> histH2;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; if(!readg6(line)) continue; ng++; int g=n; u32 ga[32]; for(int i=0;i<g;i++)ga[i]=adj[i]; u32 fg=(1u<<g)-1;
    // Hamiltonian-path ends of Gamma
    static vector<u32> reach; if(reach.size()<((size_t)1<<g)) reach.resize((size_t)1<<g); reach[0]=0;
    for(u32 S=1;;S++){ if(!(S&(S-1))) reach[S]=S; else { u32 r=0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&ga[v]) r|=1u<<v;} reach[S]=r; } if(S==fg)break; }
    u32 allowed=fg&~reach[fg]; if(__builtin_popcount(allowed)<2) continue;
    for(u32 A=allowed;A;A=(A-1)&allowed){ if(__builtin_popcount(A)<2) continue; nc++;
      n=g+h+nfree; for(int i=0;i<g;i++)adj[i]=ga[i]; for(int i=g;i<n;i++)adj[i]=0;
      for(int j=0;j<h;j++){ int hub=g+j; for(u32 t=A;t;t&=t-1){int v=__builtin_ctz(t); adj[hub]|=1u<<v; adj[v]|=1u<<hub;} for(int k=0;k<nfree;k++){int fr=g+h+k; adj[hub]|=1u<<fr; adj[fr]|=1u<<hub;} }
      if(!twoconn()) continue; evalP(); if(P==1){ fprintf(stderr,"UNEXPECTED traceable %s\n",g6str().c_str()); continue; }
      if(evalScat(P)>=P) continue; nd++; evalFB(true); evalH2(); int slack=2*F-B-P-1; hist[slack]++; if(H2OK) histH2[slack]++;
      if(slack<=thr||H2OK){ printf("HUB %d %d %d %d %d %d %d %d %s\n",n,P,SC,F,B,slack,BIP,H2OK,g6str().c_str()); fflush(stdout);} } }
  printf("SUM gadgets=%ld candidates=%ld domain=%ld slackhist:",ng,nc,nd); for(auto&kv:hist) printf(" %d:%ld",kv.first,kv.second); printf(" | H2 slackhist:"); for(auto&kv:histH2) printf(" %d:%ld",kv.first,kv.second); printf("\n"); }
