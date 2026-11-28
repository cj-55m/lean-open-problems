// Referee 2 (R2): pure set families (A_t), t<k, A_t ⊆ B, |B|=nb. All multisets of sets. Checks:
// HP(def) <=> RM <=> Lemma H ; HP => Lovasz cond ; HP => P1 (every v) and PCAP(all U) ; 5.2 tight split ; 5.4 contraction.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; static inline int pc(u32 x){return __builtin_popcount(x);}
int k,nb; u32 A[8]; long long fam=0,hp=0,fail=0,pcap=0,c52=0,c54=0;
int cfun(const u32*a,int kk,u32 S){ int c=0; for(int t=0;t<kk;t++) if(pc(a[t]&~S)<=1)c++; return c; }
bool HPdef(const u32*a,int kk,u32 Bm){ for(u32 S=Bm;;S=(S-1)&Bm){ if(cfun(a,kk,S)>pc(S))return false; if(!S)break;} return true; }
bool satur(const u32*a,int kk){ u32 used=0; function<bool(int)> h=[&](int t){ if(t==kk)return true; u32 x=a[t]&~used; while(x){u32 b=x&-x;x^=b; used|=b; if(h(t+1))return true; used^=b;} return false;}; return h(0); }
bool RM(){ u32 a[8]; function<bool(int)> rec=[&](int t)->bool{ if(t==k) return satur(a,k); a[t]=A[t]; if(!rec(t+1))return false; u32 x=A[t]; while(x){u32 b=x&-x;x^=b; a[t]=A[t]^b; if(!rec(t+1))return false;} return true;}; return rec(0); }
bool LemH(){ for(u32 Tp=1;Tp<(1u<<k);Tp++){ u32 U=0; for(int t=0;t<k;t++) if(Tp>>t&1)U|=A[t]; int nu=0; for(u32 Xs=U;;Xs=(Xs-1)&U){ bool ok=true; for(int t=0;t<k;t++) if((Tp>>t&1)&&pc(Xs&A[t])>1)ok=false; if(ok)nu=max(nu,pc(Xs)); if(!Xs)break;} if(pc(U)-nu<pc(Tp))return false;} return true; }
bool pathsys(u32 capU){ int deg[12]={0},comp[12]; for(int i=0;i<nb;i++)comp[i]=i; function<bool(int)> h=[&](int t){ if(t==k)return true; for(int a=0;a<nb;a++) if((A[t]>>a&1)&&deg[a]<((capU>>a&1)?1:2)) for(int b=a+1;b<nb;b++) if((A[t]>>b&1)&&deg[b]<((capU>>b&1)?1:2)&&comp[a]!=comp[b]){ int sv[12]; memcpy(sv,comp,sizeof sv); int ca=comp[a],cb=comp[b]; for(int j=0;j<nb;j++) if(comp[j]==cb)comp[j]=ca; deg[a]++;deg[b]++; if(h(t+1))return true; deg[a]--;deg[b]--; memcpy(comp,sv,sizeof sv);} return false;}; return h(0); }
void test(){ fam++; u32 Bm=(1u<<nb)-1; bool h=HPdef(A,k,Bm); bool r=RM(), lh=LemH(); if(h!=r){fail++;printf("FAIL RM");for(int t=0;t<k;t++)printf(" %u",A[t]);puts("");} if(h!=lh){fail++;printf("FAIL LemH");for(int t=0;t<k;t++)printf(" %u",A[t]);puts("");}
  if(!h){ return; } hp++;
  for(u32 Tp=1;Tp<(1u<<k);Tp++){ u32 U=0; for(int t=0;t<k;t++) if(Tp>>t&1)U|=A[t]; if(pc(U)<pc(Tp)+1){fail++;puts("FAIL Lovasz");} }
  for(int v=0;v<nb;v++) if(!pathsys(1u<<v)){fail++;printf("FAIL P1 v=%d:",v);for(int t=0;t<k;t++)printf(" %u",A[t]);puts("");}
  // PCAP all U
  for(u32 U=0;U<=Bm;U++){ bool hyp=true; for(u32 S2=Bm;;S2=(S2-1)&Bm){ if(2*cfun(A,k,S2)>2*pc(S2)-pc(S2&U)+1){hyp=false;break;} if(!S2)break;} if(!hyp)continue; pcap++; if(!pathsys(U)){fail++;printf("FAIL PCAP U=%u:",U);for(int t=0;t<k;t++)printf(" %u",A[t]);puts("");} }
  // 5.2: tight S => outside family HP
  for(u32 S2=1;S2<=Bm;S2++) if(cfun(A,k,S2)==pc(S2)){ u32 o[8]; int ko=0; for(int t=0;t<k;t++) if(pc(A[t]&~S2)>1) o[ko++]=A[t]&~S2; c52++; if(!HPdef(o,ko,Bm&~S2)){fail++;puts("FAIL 5.2");} }
  // 5.4: A_t={b,b'} => delete t, merge b,b' (into b)
  for(int t=0;t<k;t++) if(pc(A[t])==2){ int b=__builtin_ctz(A[t]); u32 bp=A[t]^(1u<<b); u32 o[8]; int ko=0; for(int s=0;s<k;s++) if(s!=t){ u32 x=A[s]; if(x&bp){x&=~bp; x|=1u<<b;} o[ko++]=x; } c54++; if(!HPdef(o,ko,Bm&~bp)){fail++;puts("FAIL 5.4");} }
}
void gen(int t,u32 lo){ if(t==k){test();return;} for(u32 a=lo;a<(1u<<nb);a++){A[t]=a;gen(t+1,a);} }
int main(int argc,char**argv){ k=atoi(argv[1]); nb=atoi(argv[2]); gen(0,0); printf("k=%d |B|=%d families=%lld HP=%lld PCAPinst=%lld tight(5.2)=%lld contr(5.4)=%lld FAIL=%lld\n",k,nb,fam,hp,pcap,c52,c54,fail); }
