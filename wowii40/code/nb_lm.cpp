// nb_lm.cpp -- R3 "nonbipartite-KB-bridge": l_M for an explicit matching.  Input lines: "<g6> <a-b,c-d,...|-> [v]"
// prints n, bip, connected, tau, l (= n - p), A2 = l_M, and if v given: A1 (deg_L(v)<=1), A0 (deg_L(v)=0; -1 if v saturated).
#include "cx2_lib.h"
static vector<uint8_t> dp; static int mate[32]; static int PV=-1;
static int lM(){ u32 full=(1u<<n)-1; size_t N=(size_t)1<<n; if(dp.size()<N*n)dp.resize(N*n); memset(dp.data(),255,N*n); int res=255;
  for(u32 S=0;;S++){ uint8_t*d=&dp[(size_t)S*n]; int hs=S?255:0; for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); if(d[v]<hs)hs=d[v];}
    if(S==full){res=hs;break;} if(hs==255) continue;
    for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int c=d[v]; if(c==255)continue; for(u32 q=adj[v]&~S;q;q&=q-1){int u=__builtin_ctz(q); if(PV>=0&&(u==PV||mate[u]==PV)) continue; u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(c<x)x=c;} }
    for(u32 q=full&~S;q;q&=q-1){int u=__builtin_ctz(q); if(PV>=0&&mate[u]==PV) continue; u32 S2=S|(1u<<u); int e=u; if(mate[u]>=0){e=mate[u];S2|=1u<<e;} uint8_t&x=dp[(size_t)S2*n+e]; if(hs+1<x)x=hs+1;} }
  return n-res; }
int main(){ static char line[1<<16]; while(fgets(line,sizeof line,stdin)){ char g6[4096], ms[8192]; int v=-1; int k=sscanf(line,"%s %s %d",g6,ms,&v); if(k<2) continue; if(!readg6(g6)) continue;
    for(int i=0;i<n;i++)mate[i]=-1; bool ok=true; if(strcmp(ms,"-")){ for(char*t=strtok(ms,",");t;t=strtok(NULL,",")){ int a,b; sscanf(t,"%d-%d",&a,&b); if(!(adj[a]>>b&1)||mate[a]>=0||mate[b]>=0) ok=false; mate[a]=b; mate[b]=a; } }
    if(!ok){ printf("BADMATCHING %s\n",g6); continue; }
    u32 full=(1u<<n)-1; evalFB(false); evalP(); int tau=n-F; PV=-1; int A2=lM(); printf("n=%d bip=%d conn=%d tau=%d l=%d lM=%d need=%d",n,BIP,comps(full)==1,tau,n-P,A2,2*tau+1);
    if(v>=0){ PV=v; int A1=lM(); PV=-1; int A0=-1; if(mate[v]<0){ u32 sv[32]; memcpy(sv,adj,sizeof sv); for(int a=0;a<n;a++) adj[a]&=~(1u<<v); adj[v]=0; A0=lM(); memcpy(adj,sv,sizeof sv);} printf(" A1=%d A0=%d",A1,A0); }
    printf(" %s\n",g6); } }
