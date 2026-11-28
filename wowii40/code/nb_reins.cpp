// nb_reins.cpp -- R3 agent "nonbipartite-KB-bridge". Re-insertion / bridge statements for connected NON-bipartite graphs.
// For an induced bipartite S = V - O (O an odd cycle transversal):
//   gain(O) = l(G) - l(G-O),  dtau(O) = tau(G) - tau(G-O) in [0,|O|],  nt(O) = # components of G-O with >= 2 vertices
//   BR(O):  gain >= 2 dtau - oct + 1 - nt     [bipartite Conj40 in component form on G-O  + BR(O)  =>  Conj40 for G]
//   RI(O):  gain >= |O|            RIc(O): gain >= |O| + 1 - nt          (the dtau-free forms; O minimum)
// Per graph flags: BRall/BRsome over minimum O; BRany over ALL O (any induced bipartite S != V); RIall/RIsome; RIcall/RIcsome.
// output: one line "X ..." per graph where some statement fails (flags), final SUM line.
#include "cx2_lib.h"
static vector<uint8_t> fm;
static int ntc(u32 S){int c=0; u32 rem=S; while(rem){u32 seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; if(seen&(seen-1))c++;} return c;}
int main(int argc,char**argv){ int doAny=argc>1?atoi(argv[1]):1; static char line[1<<16]; long ng=0,c[8]={0}; long hist[64]={0};
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; char*gg=strrchr(line,' '); gg=gg?gg+1:line; if(!readg6(gg)) continue;
    u32 full=(1u<<n)-1; if(comps(full)!=1) continue; evalFB(true); if(BIP) continue; evalP(); size_t N=(size_t)1<<n; if(fm.size()<N)fm.resize(N);
    fm[0]=0; for(u32 S=1;S<=full;S++){ int b=0; if(acyc_[S]) b=__builtin_popcount(S); else for(u32 t=S;t;t&=t-1){int v=__builtin_ctz(t); int x=fm[S^(1u<<v)]; if(x>b)b=x;} fm[S]=b; if(S==full)break; }
    int tau=n-F, oct=n-B, l=n-P; ng++;
    bool BRall=true,BRsome=false,BRany=false,RIall=true,RIsome=false,RIcall=true,RIcsome=false; int bestmargin=-99;
    for(u32 S=1;S<full;S++){ if(!bp_[S]) continue; int sz=__builtin_popcount(S); bool mn=(sz==B); if(!mn&&(!doAny)) continue; 
      int gain=l-(sz-m_[S]); int dt=tau-(sz-fm[S]); int nt=ntc(S); int margin=gain-(2*dt-oct+1-nt);
      if(margin>=0) BRany=true;
      if(mn){ if(margin>bestmargin)bestmargin=margin; if(margin>=0)BRsome=true; else BRall=false; int o=n-sz; if(gain>=o)RIsome=true; else RIall=false; if(gain>=o+1-nt)RIcsome=true; else RIcall=false; } }
    if(!doAny) BRany=BRsome;
    bool fl[7]={BRall,BRsome,BRany,RIall,RIsome,RIcall,RIcsome}; bool pr=false; for(int i=0;i<7;i++) if(!fl[i]){c[i]++; if(i!=0&&i!=3&&i!=5)pr=true;}
    hist[min(63,max(0,bestmargin+20))]++;
    if(pr||!BRall){ printf("X n=%d tau=%d oct=%d p=%d f=%d BRall=%d BRsome=%d BRany=%d RIall=%d RIsome=%d RIcall=%d RIcsome=%d best=%d %s\n",n,tau,oct,P,F,BRall,BRsome,BRany,RIall,RIsome,RIcall,RIcsome,bestmargin,gg); }
  }
  printf("SUM nonbip=%ld fail: BRall=%ld BRsome=%ld BRany=%ld RIall=%ld RIsome=%ld RIcall=%ld RIcsome=%ld\n",ng,c[0],c[1],c[2],c[3],c[4],c[5],c[6]);
  printf("HIST bestmargin(minO):"); for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%ld",i-20,hist[i]); printf("\n"); }
