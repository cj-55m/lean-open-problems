// test23.cpp (R3): strengthenings (ii) and (iii) of P1 on all genbg k m families with HP.
// mode 2: all U subset B with |U|>=2 (argv[3] = max |U|). Hypotheses
//    PCAP(U): 2c(S) <= 2|S| - |S∩U| + 1 for all S;      NEC(U): 2c0(S) + c1(S) <= 2|S| - |S∩U| for all S  (c0 = #{A_t ⊆ S}, c1 = #{|A_t-S| = 1})
//    conclusion: path system with deg(u) <= 1 for all u in U.   Counts by (PCAP?, NEC?, solvable?).  NEC is NECESSARY (counting), PCAP => NEC.
// mode 3: all matchings L0 on B (pairs of elements). Conclusion: 2-subsets e_t with (B, L0 ∪ {e_t}) a linear forest.
//    HYPC : the contracted family (each L0-edge ab merged into one element) satisfies HP
//    HYPW : 2c(S) <= 2|S| - w(S) + 1 for all S, w(b) = deg_L0(b)
// mode 5 (test_l0.cpp, R3 round-3 addition): as mode 3, plus HCU := contracted family satisfies the PCAP hypothesis with U = the merged elements
//    (2c(S) <= 2|S| - |S∩U| + 1).  HCU => solvable follows from PCAP (lift: each merged element gets <= 1 new edge). Counts (HYPC,HYPW,HCU,solvable).
// usage: test23 k mode [maxU]
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef long long ll;
int n,k,mB; u32 A[8]; int cap[32],degv[32],comp[32],ord[8]; bool found;
void rec(int i){ if(found)return; if(i==k){found=true;return;}
  int bi=i,bk=99; for(int j=i;j<k;j++){int c=0;u32 m=A[ord[j]];while(m){int a=__builtin_ctz(m);m&=m-1;if(degv[a]<cap[a])c++;} if(c<bk){bk=c;bi=j;}}
  if(bk<2)return; swap(ord[i],ord[bi]); int t=ord[i];
  int nb[32],c=0; u32 m=A[t]; while(m){int a=__builtin_ctz(m);m&=m-1; if(degv[a]<cap[a])nb[c++]=a;}
  for(int x=0;x<c&&!found;x++)for(int y=x+1;y<c&&!found;y++){int a=nb[x],b=nb[y]; if(comp[a]==comp[b])continue;
    int sc[32]; memcpy(sc,comp,sizeof(int)*mB); int ca=comp[a],cb=comp[b];
    for(int v=0;v<mB;v++) if(comp[v]==cb)comp[v]=ca; degv[a]++;degv[b]++; rec(i+1);
    degv[a]--;degv[b]--; memcpy(comp,sc,sizeof(int)*mB);}
  swap(ord[i],ord[bi]); }
bool run(){found=false; for(int i=0;i<k;i++)ord[i]=i; rec(0); return found;}
int c0[1<<12],c1[1<<12];
void show(const char*tag,const char*g6,const char*extra){ printf("%s %s sets:",tag,g6); for(int t=0;t<k;t++){printf(" {");for(int b=0;b<mB;b++)if((A[t]>>b)&1)printf("%d",b);printf("}");} printf(" %s\n",extra); }
ll cntm[2][2][2]; ll c3[2][2][2]; int shown[8]; int MODE=0; ll z_inst=0,z_fail=0,z_plain_fail=0; ll byp[4][2][2]; int MAXP=99;
ll c7[3]; int MAXU7=2; ll c5[2][2][2][2],c6[2][2][2][2]; int MPG[32]; u32 cmask(u32 X){u32 r=0; while(X){int a=__builtin_ctz(X);X&=X-1;r|=1u<<MPG[a];} return r;} vector<pair<int,int>> L0; char buf[256];
void matchings(int b,u32 used){ if(b==mB){ if((MODE!=7&&L0.empty())||(int)L0.size()>MAXP)return;
    // conclusion
    for(int i=0;i<mB;i++){cap[i]=2;degv[i]=0;comp[i]=i;} for(auto&e:L0){degv[e.first]++;degv[e.second]++;comp[e.second]=comp[e.first];}
    bool sol=run();
    // HYPW
    bool hw=true; for(u32 S=0;S<(1u<<mB)&&hw;S++){int w=0; for(auto&e:L0){w+=(S>>e.first)&1; w+=(S>>e.second)&1;} if(2*(c0[S]+c1[S])>2*__builtin_popcount(S)-w+1)hw=false;}
    // HYPC: contract
    int mp[32],m2=0; for(int i=0;i<mB;i++)mp[i]=-1; for(auto&e:L0){mp[e.first]=mp[e.second]=m2++;} for(int i=0;i<mB;i++)if(mp[i]<0)mp[i]=m2++;
    for(int i=0;i<mB;i++)MPG[i]=mp[i];
    u32 C[8]; for(int t=0;t<k;t++){C[t]=0; for(int i=0;i<mB;i++)if((A[t]>>i)&1)C[t]|=1u<<mp[i];}
    bool hc=true; for(u32 S=0;S<(1u<<m2)&&hc;S++){int c=0; for(int t=0;t<k;t++)if(__builtin_popcount(C[t]&~S)<=1)c++; if(c>__builtin_popcount(S))hc=false;}
    if(MODE==7){ // unified LX: L0 matching + U (|U| <= MAXU7), w = deg_L0 + [U]; hyp 2c*(S) <= 2|S| - w(S) + 1; concl: extra degree <= 2 - w
      for(u32 U=0;U<(1u<<mB);U++){ int pu=__builtin_popcount(U); if(pu>MAXU7) continue; int w[32]; bool okw=true; for(int i=0;i<mB;i++){w[i]=((U>>i)&1);} for(auto&e:L0){w[e.first]++;w[e.second]++;} for(int i=0;i<mB;i++) if(w[i]>2) okw=false; if(!okw) continue;
        bool hx=true; for(u32 S=0;S<(1u<<mB)&&hx;S++){int ws=0; for(int i=0;i<mB;i++) if((S>>i)&1) ws+=w[i]; int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(cmask(A[t]&~S))<=1)c++; if(2*c>2*__builtin_popcount(S)-ws+1)hx=false;}
        if(!hx){ c7[0]++; continue; }
        for(int i=0;i<mB;i++){cap[i]=2-((U>>i)&1);degv[i]=0;comp[i]=i;} for(auto&e:L0){degv[e.first]++;degv[e.second]++;comp[e.second]=comp[e.first];}
        bool s7=run(); c7[1+s7]++; if(!s7&&shown[6]++<30){ char ex[256]; int p=sprintf(ex,"U=%x L0:",U); for(auto&e:L0)p+=sprintf(ex+p," %d-%d",e.first,e.second); show("LX-FAIL",buf,ex);} }
      return; }
    if(MODE==6){ // HYPX1: 2c*(S) <= 2|S| - w(S) + 1, c*(S) = #{t : A_t - S meets <= 1 L0-component}
      bool hx=true; for(u32 S=0;S<(1u<<mB)&&hx;S++){int w=0; for(auto&e:L0){w+=(S>>e.first)&1; w+=(S>>e.second)&1;} int c=0; for(int t=0;t<k;t++) if(__builtin_popcount(cmask(A[t]&~S))<=1)c++; if(2*c>2*__builtin_popcount(S)-w+1)hx=false;}
      c6[hc][hw][hx][sol]++; if(hx&&hc&&!sol&&shown[5]++<30){ char ex[256]; int p=sprintf(ex,"HYPX-FAIL L0:"); for(auto&e:L0)p+=sprintf(ex+p," %d-%d",e.first,e.second); show("HYPX-FAIL",buf,ex);} }
    bool hu=true; if(MODE==5){ u32 Um=0; for(int z=0;z<(int)L0.size();z++)Um|=1u<<z; for(u32 S=0;S<(1u<<m2)&&hu;S++){int c=0; for(int t=0;t<k;t++)if(__builtin_popcount(C[t]&~S)<=1)c++; if(2*c>2*__builtin_popcount(S)-__builtin_popcount(S&Um)+1)hu=false;}
      c5[hc][hw][hu][sol]++; if(hu&&!sol){ char ex[256]; int p=sprintf(ex,"HCU-FAIL L0:"); for(auto&e:L0)p+=sprintf(ex+p," %d-%d",e.first,e.second); show("HCU-FAIL",buf,ex);} }
    c3[hc][hw][sol]++; byp[min<int>(L0.size(),3)][hc][sol]++;
    if(MODE==4&&hc){ for(int z=0;z<m2;z++){ int ea=-1,eb=-1; for(int i=0;i<mB;i++)if(mp[i]==z){ if(ea<0)ea=i; else eb=i; }
        for(int i=0;i<mB;i++){cap[i]=2;degv[i]=0;comp[i]=i;} for(auto&e:L0){degv[e.first]++;degv[e.second]++;comp[e.second]=comp[e.first];}
        bool ok; if(eb<0){cap[ea]=1; ok=run();} else { cap[ea]=1; ok=run(); if(!ok){cap[ea]=2;cap[eb]=1; ok=run();} }
        z_inst++; if(!ok){ z_fail++; if(eb<0)z_plain_fail++; if(shown[7]++<12){ char ex[256]; int p=sprintf(ex,"z=(%d,%d) L0:",ea,eb); for(auto&e:L0)p+=sprintf(ex+p," %d-%d",e.first,e.second); show("L0V-FAIL",buf,ex);} } } }
    if(MODE<5&&!sol&&(hc||hw)){ int idx=hc*2+hw; if(shown[idx]++<8){ char ex[256]; int p=sprintf(ex,"HYPC=%d HYPW=%d L0:",hc,hw); for(auto&e:L0)p+=sprintf(ex+p," %d-%d",e.first,e.second); show("L0-FAIL",buf,ex);} }
    return; }
  matchings(b+1,used); if(!((used>>b)&1)) for(int d=b+1;d<mB;d++) if(!((used>>d)&1)){ L0.push_back({b,d}); matchings(b+1,used|(1u<<b)|(1u<<d)); L0.pop_back(); } }
int main(int argc,char**argv){ k=atoi(argv[1]); int mode=atoi(argv[2]); MODE=mode; int maxU=argc>3?atoi(argv[3]):2; if(mode>=3&&mode<7&&argc>3)MAXP=atoi(argv[3]); if(mode==7&&argc>3)MAXU7=atoi(argv[3]); ll ng=0,nh=0; u32 adj[32];
  while(fgets(buf,256,stdin)){ n=buf[0]-63; for(int i=0;i<n;i++)adj[i]=0; int pos=1,bit=5;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(((buf[pos]-63)>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;pos++;}}
    buf[strcspn(buf,"\n")]=0; ng++; mB=n-k; for(int t=0;t<k;t++)A[t]=adj[t]>>k; bool hyp=true;
    for(u32 S=0;S<(1u<<mB);S++){int a=0,b=0; for(int t=0;t<k;t++){int r=__builtin_popcount(A[t]&~S); if(r==0)a++; else if(r==1)b++;} c0[S]=a;c1[S]=b; if(a+b>__builtin_popcount(S))hyp=false;}
    if(!hyp)continue; nh++;
    if(mode==2){ for(u32 U=0;U<(1u<<mB);U++){ int pu=__builtin_popcount(U); if(pu<2||pu>maxU)continue; bool pc=true,ne=true;
        for(u32 S=0;S<(1u<<mB);S++){ int s=__builtin_popcount(S),su=__builtin_popcount(S&U); if(2*(c0[S]+c1[S])>2*s-su+1)pc=false; if(2*c0[S]+c1[S]>2*s-su)ne=false; }
        for(int i=0;i<mB;i++){cap[i]=((U>>i)&1)?1:2;degv[i]=0;comp[i]=i;} bool sol=run(); cntm[pc][ne][sol]++;
        if(!sol&&ne&&shown[0]++<25){ char ex[128]; sprintf(ex,"U=%x PCAP=%d NEC=%d",U,pc,ne); show("U-FAIL",buf,ex);} 
        if(sol&&!ne){ char ex[64]; sprintf(ex,"U=%x",U); show("BUG-NEC-NOT-NECESSARY",buf,ex);} if(pc&&!ne){char ex[64]; sprintf(ex,"U=%x",U); show("BUG-PCAP-NOT-IMPLY-NEC",buf,ex);} } }
    else { L0.clear(); matchings(0,0); } }
  if(mode==2){ printf("k=%d m=%d mode2 maxU=%d graphs=%lld HP=%lld | (PCAP,NEC,solvable) counts:",k,n-k,maxU,ng,nh); for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int c=0;c<2;c++)printf(" %d%d%d:%lld",a,b,c,cntm[a][b][c]); printf("\n"); }
  else { if(MODE==7) printf("mode7 LX maxU=%d: hyp-false=%lld hyp&solvable=%lld hyp&UNSOLVABLE=%lld\n",MAXU7,c7[0],c7[2],c7[1]);
    if(MODE==6){ printf("mode6 (HYPC,HYPW,HYPX1,solvable):"); for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int c=0;c<2;c++)for(int d=0;d<2;d++) if(c6[a][b][c][d]) printf(" %d%d%d%d:%lld",a,b,c,d,c6[a][b][c][d]); printf("\n"); }
    if(MODE==5){ printf("mode5 (HYPC,HYPW,HCU,solvable):"); for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int c=0;c<2;c++)for(int d=0;d<2;d++) if(c5[a][b][c][d]) printf(" %d%d%d%d:%lld",a,b,c,d,c5[a][b][c][d]); printf("\n"); }
    if(MODE==4)printf("mode4: HYPC instances with prescribed contracted element z (total new degree at z <= 1): %lld, failures %lld (of which z a plain element: %lld)\n",z_inst,z_fail,z_plain_fail); for(int p=1;p<=3;p++)printf("  #pairs%s%d: HYPC&solvable=%lld HYPC&UNSOLVABLE=%lld notHYPC&solvable=%lld notHYPC&unsolvable=%lld\n",p==3?">=":"=",p,byp[p][1][1],byp[p][1][0],byp[p][0][1],byp[p][0][0]); printf("k=%d m=%d mode3 graphs=%lld HP=%lld | (HYPC,HYPW,solvable) counts:",k,n-k,ng,nh); for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int c=0;c<2;c++)printf(" %d%d%d:%lld",a,b,c,c3[a][b][c]); printf("\n"); } }
