// nb_exch.cpp -- R3 "nonbipartite-KB-bridge": exchange inequality for a minimum FVS T in a GENERAL connected graph.
// For S subset V(F) (F = G - T):  c(S) = {t in T : |N_F(t) - S| <= 1},  c0(S) = {t : N_F(t) subset S}.
// phi(S) = max |T''|, T'' subset c(S), G[(F-S) u T''] a forest   (<= |S| by minimality of T).
// Checks/maximises over all (G, min FVS T, S):  alpha(G[c(S)]) <= |S| (Lemma EX(a)),  f(G[c0(S)]) <= |S| (EX(b)),
//   and D_g = |c(S)| - |S| - g(G[c(S)]) for g = vc, nu (matching number), tau, oct, #edges, and the split form (EX(c))
//   |c(S)| - |S| - tau(K_S) where tau(K_S) = |c(S)| - phi(S)  (must be <= 0).
#include "cx2_lib.h"
int main(){ static char line[1<<16]; long ng=0,np=0,ns=0, failA=0, failB=0; int mx[6]; for(int i=0;i<6;i++)mx[i]=-99; string exg[6]; 
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(comps(full)!=1) continue; evalFB(true); int tau=n-F; if(tau==0) continue; ng++;
    u32 T=(1u<<tau)-1; while(T<=full){ if(acyc_[full^T]){ np++; u32 Fm=full^T;
        for(u32 S=Fm;;S=(S-1)&Fm){ ns++; u32 c=0,c0=0; for(u32 t=T;t;t&=t-1){int v=__builtin_ctz(t); u32 nb=adj[v]&Fm&~S; if(!nb)c0|=1u<<v; if(!(nb&(nb-1)))c|=1u<<v;}
          int s=__builtin_popcount(S), cs=__builtin_popcount(c); int alpha=0,phi=0,fc=0,bc=0,nu=0,ed=0,f0=0;
          for(u32 X=c;;X=(X-1)&c){ int k=__builtin_popcount(X); bool ind=true; for(u32 t=X;t;t&=t-1){int v=__builtin_ctz(t); if(adj[v]&X){ind=false;break;}} if(ind&&k>alpha)alpha=k; if(acyc_[X]&&k>fc)fc=k; if(bp_[X]&&k>bc)bc=k; if(acyc_[X|(Fm&~S)]&&k>phi)phi=k; if(!(X&~c0)&&acyc_[X]&&k>f0)f0=k; if(!X)break; }
          for(u32 t=c;t;t&=t-1){int v=__builtin_ctz(t); ed+=__builtin_popcount(adj[v]&c);} ed/=2;
          { // matching number of G[c] by brute force over subsets: nu = max matching; simple recursion
            function<int(u32)> mm=[&](u32 R)->int{ if(!R) return 0; int v=__builtin_ctz(R); u32 R2=R&~(1u<<v); int best=mm(R2); for(u32 q=adj[v]&R2;q;q&=q-1){int u=__builtin_ctz(q); int x=1+mm(R2&~(1u<<u)); if(x>best)best=x;} return best; }; nu=mm(c); }
          if(alpha>s) failA++; if(f0>s) failB++; if(phi>s) {printf("IMPOSSIBLE %s\n",gg);}
          int d[6]={cs-s-(cs-alpha), cs-s-nu, cs-s-(cs-fc), cs-s-(cs-bc), cs-s-ed, cs-s-(cs-phi)};
          for(int i=0;i<6;i++) if(d[i]>mx[i]){mx[i]=d[i]; char b[200]; sprintf(b,"%s T=%x S=%x c=%x",gg,T,S,c); exg[i]=b;}
          if(!S)break; } }
      u32 c=T&-T, r=T+c; T=(((r^T)>>2)/c)|r; if(tau==n)break; } }
  printf("SUM graphs=%ld pairs=%ld triples=%ld failEXa=%ld failEXb=%ld\n",ng,np,ns,failA,failB); const char*nm[6]={"vc","nu","tau","oct","edges","tauK"};
  for(int i=0;i<6;i++) printf("max |c(S)|-|S|-%s(G[c(S)]) = %d   e.g. %s\n",nm[i],mx[i],exg[i].c_str()); }
