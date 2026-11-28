// cx2_hubcrit_test: exhaustive test of Lemma CX2.0 (hub criterion): G(Gamma,A,h) traceable  <=>  Gamma has a Hamiltonian path with an end in A.
// usage: geng g | cx2_hubcrit_test h    (all graphs Gamma on g vertices incl. disconnected, all nonempty A)
#include "cx2_lib.h"
int main(int argc,char**argv){ int h=atoi(argv[1]); static char line[256]; long tested=0,bad=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; if(!readg6(line)) continue; int g=n; u32 ga[32]; for(int i=0;i<g;i++)ga[i]=adj[i]; u32 fg=(1u<<g)-1;
    vector<u32> reach((size_t)1<<g); reach[0]=0; for(u32 S=1;;S++){ if(!(S&(S-1))) reach[S]=S; else { u32 r=0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(reach[S^(1u<<v)]&ga[v]) r|=1u<<v;} reach[S]=r; } if(S==fg)break; }
    for(u32 A=1;A<=fg;A++){ n=g+2*h; for(int i=0;i<g;i++)adj[i]=ga[i]; for(int i=g;i<n;i++)adj[i]=0;
      for(int j=0;j<h;j++){ int hub=g+j; for(u32 t=A;t;t&=t-1){int v=__builtin_ctz(t); adj[hub]|=1u<<v; adj[v]|=1u<<hub;} for(int k=0;k<h;k++){int fr=g+h+k; adj[hub]|=1u<<fr; adj[fr]|=1u<<hub;} }
      evalP(); bool lhs=(P==1), rhs=(reach[fg]&A)!=0; tested++; if(lhs!=rhs){ bad++; if(bad<5) printf("BAD %s A=%x h=%d\n",line,A,h); } } }
  printf("hubcrit h=%d tested=%ld bad=%ld\n",h,tested,bad); }
