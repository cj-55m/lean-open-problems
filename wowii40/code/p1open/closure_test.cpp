// closure_test.cpp: families with n points, n-1 labels (sizes>=2), root v. "Structure" = choice of pairs e_t in A_t with all degrees<=2, deg(v)<=1
// (=> one path with end v, plus cycles). For (family,v) with NO rainbow Ham path from v but at least one structure:
// take all cycle-minimal structures; Z = set of far ends r of the path; CYC = union of cycle vertices; 
// candidates: J1=Z, J2=Z|CYC, J3=CYC, J4 = Z | CYC | {v}; check whether candidate violates star: f(J) <= |J|-2.
// also: does ANY violating J exist (it must, if P1 is true), and is some violating J a superset of Z / subset of Z|CYC.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n,k; vector<u32> sub; u32 A[16]; int deg[8]; int ea[16],eb[16];
int best; u32 Z,CYC,PATHV; long long nstruct;
int fJ(u32 J){int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(A[t]&J)>=2)c++; return c;}
void evalstruct(int v){ // compute components
  int adj[8][2]; int d[8]={0}; for(int t=0;t<k;t++){adj[ea[t]][d[ea[t]]++]=eb[t]; adj[eb[t]][d[eb[t]]++]=ea[t];}
  // path from v
  u32 pm=1u<<v; int prev=-1,cur=v; while(true){int nx=-1; for(int i=0;i<d[cur];i++) if(adj[cur][i]!=prev||(d[cur]==2&&adj[cur][0]==adj[cur][1]&&i==1&&false)) {nx=adj[cur][i];break;} if(nx<0)break; prev=cur;cur=nx; pm|=1u<<cur;}
  u32 rest=((1u<<n)-1)&~pm; int cyc=0; u32 r2=rest; bool seen[8]={0};
  for(int i=0;i<n;i++) if((rest>>i)&1 && !seen[i]){cyc++; int p=-1,c=i; do{seen[c]=1; int nx=(adj[c][0]!=p)?adj[c][0]:adj[c][1]; p=c;c=nx;}while(c!=i&&!seen[c]);}
  nstruct++;
  if(cyc<best){best=cyc;Z=0;CYC=0;PATHV=0;} if(cyc==best){Z|=1u<<cur; CYC|=rest; PATHV|=pm;} (void)r2; }
void rec(int t,int v){ if(t==k){evalstruct(v);return;}
  for(int a=0;a<n;a++) if((A[t]>>a)&1) for(int b=a+1;b<n;b++) if((A[t]>>b)&1){ if(deg[a]>=2||deg[b]>=2)continue; if((a==v||b==v)&&deg[v]>=1)continue;
     // forbid double edge a-b (2-cycle) : allowed? a 2-cycle uses two labels on same pair -> it's a cycle of length 2 (multigraph). allow.
     deg[a]++;deg[b]++; ea[t]=a;eb[t]=b; rec(t+1,v); deg[a]--;deg[b]--; } }
long long inst=0,c1=0,c2=0,c3=0,c4=0,anyv=0,supZ=0,subZC=0,nostruct=0,hamfree=0; int shown=0;
void process(){ for(int v=0;v<n;v++){ best=99; nstruct=0; memset(deg,0,sizeof(deg)); rec(0,v);
    if(nstruct==0){nostruct++;continue;} if(best==0)continue; hamfree++; inst++;
    u32 full=(1u<<n)-1; auto viol=[&](u32 J){return __builtin_popcount(J)>=2 && fJ(J)<=__builtin_popcount(J)-2;};
    bool v1=viol(Z),v2=viol(Z|CYC),v3=viol(CYC),v4=viol(Z|CYC|(1u<<v)); c1+=v1;c2+=v2;c3+=v3;c4+=v4;
    bool any=false,sz=false,sc=false; for(u32 J=1;J<=full;J++) if(viol(J)){any=true; if((J&Z)==Z)sz=true; if((J&~(Z|CYC))==0)sc=true;}
    anyv+=any; supZ+=sz; subZC+=sc;
    if(!v2&&!v1&&shown++<12){printf("EX n=%d v=%d mincyc=%d Z=%x CYC=%x :",n,v,best,Z,CYC); for(int t=0;t<k;t++)printf(" %x",A[t]); printf(" | viol:"); for(u32 J=1;J<=full;J++) if(viol(J))printf(" %x",J); puts("");}
  } }
void recf(int i,int from){ if(i==k){process();return;} for(int j=from;j<(int)sub.size();j++){A[i]=sub[j]; recf(i+1,j);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=n-1; for(u32 s=1;s<(1u<<n);s++) if(__builtin_popcount(s)>=2) sub.push_back(s);
  recf(0,0);
  printf("n=%d stuck instances (structure exists, min cycles>0)=%lld | viol: Z=%lld Z|CYC=%lld CYC=%lld Z|CYC|v=%lld | any violating J=%lld, some viol J contains Z=%lld, some viol J inside Z|CYC=%lld | (no structure at all: %lld)\n",n,inst,c1,c2,c3,c4,anyv,supZ,subZC,nostruct); }
