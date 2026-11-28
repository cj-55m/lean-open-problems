// cx2_eval: graph6 on stdin (optionally "... g6" as LAST whitespace token of the line) ->
//   n f b p scat 2c bip dom h2 slack pmsc(=p-scat) Sviol st stslack g6
// Sviol = 1 iff the endpoint form S fails (some v with 2f-b-p_v < 1).  st = max induced star forest (only if arg1=1 and bipartite; else -1)
#include "cx2_lib.h"
static bool isStar(u32 S){ for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=adj[v]&S; if(nb&(nb-1)){ for(u32 q=nb;q;q&=q-1){int u=__builtin_ctz(q); u32 nu=adj[u]&S; if(nu&(nu-1)) return false; } } } return true; }
int main(int argc,char**argv){ int dost=argc>1?atoi(argv[1]):0; static char line[1<<16];
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*g=strrchr(line,' '); g=g?g+1:line;
    if(!readg6(g)) continue; evalP(); evalFB(true); TC=twoconn(); evalScat(); evalH2(); u32 full=(1u<<n)-1;
    int slack=2*F-B-P-1; int sviol = (slack<0) || (slack==0 && ENDS!=full);
    int st=-1; if(dost&&BIP){ st=0; for(u32 S=1;;S++){ int c=__builtin_popcount(S); if(c>st&&acyc_[S]&&isStar(S)) st=c; if(S==full)break; } }
    printf("n=%d f=%d b=%d p=%d scat=%d 2c=%d bip=%d dom=%d h2=%d slack=%d pmsc=%d Sviol=%d st=%d stslack=%d %s\n",n,F,B,P,SC,TC,BIP,(int)(TC&&SC<P),H2OK&&TC&&SC<P,slack,P-SC,sviol,st,st<0?-99:2*st-n-P-1,g); fflush(stdout); } }
