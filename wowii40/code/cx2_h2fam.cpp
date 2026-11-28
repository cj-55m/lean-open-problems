// cx2_h2fam: structured search for small graphs satisfying ALL H2 hypotheses, generalising lemmas/h2_nonvacuous_18.md.
//   input: connected bipartite graphs D (graph6); only those with p(D) > scat(D) are used ("gap gadgets").
//   pattern k=4: hubs s1,s2 (class A), s3,s4 (class B); singletons x_b ~ {s1,s2}, x_a, x_c ~ {s3,s4}, apex w ~ all hubs.
//   pattern k=3: hubs s1,s2 (class A), s3 (class B);   singletons x_1, x_2 ~ {s1,s2},            apex w ~ all hubs.
//   each hub is joined to exactly one vertex of D of the colour that keeps G - w bipartite (all choices enumerated, both
//   colour orientations of D).   n = |D| + 2k.
// usage: geng -cb d | cx2_h2fam k     prints "H2 n p scat f b slack g6" for every graph found with all H2 hypotheses,
//        and "SUM gadgets built h2".
#include "cx2_lib.h"
static bool isH2(){ u32 full=(1u<<n)-1; if(n<3||comps(full)!=1) return false; if(bipf(full)) return false; if(!twoconn()) return false; evalP(); if(P==1) return false; if(evalScat(P)>=P) return false; evalFB(true); return evalH2(); }
int main(int argc,char**argv){ int k=atoi(argv[1]); static char line[256]; long ng=0,nb=0,nh=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>'||line[0]=='\n') continue; line[strcspn(line,"\n")]=0; if(!readg6(line)) continue; int d=n; u32 da[32]; for(int i=0;i<d;i++)da[i]=adj[i]; u32 fd=(1u<<d)-1;
    if(comps(fd)!=1||!bipf(fd)) continue; evalP(); if(P<2) continue; if(evalScat(P)>=P) continue; ng++;
    int col[32]; for(int i=0;i<d;i++)col[i]=-1; col[0]=0; { vector<int> st{0}; while(!st.empty()){int v=st.back();st.pop_back(); for(u32 t=da[v];t;t&=t-1){int u=__builtin_ctz(t); if(col[u]<0){col[u]=1-col[v];st.push_back(u);} } } }
    for(int orient=0;orient<2;orient++){ vector<int> c0,c1; for(int i=0;i<d;i++) ((col[i]^orient)==0? c0:c1).push_back(i);
      // hubs of class A attach to D-vertices in c1-colour..., i.e. hub class A is "colour 0": neighbours must be colour 1
      int nA=2, nB=k-2; int hub[4]; for(int i=0;i<k;i++)hub[i]=d+i; int tot=d+2*k;
      vector<int> ch(k,0);
      while(true){ // ch[i] index into c1 (i<nA) or c0 (i>=nA); require non-decreasing within a class to cut symmetry
        bool okc=true; for(int i=0;i<k;i++){ int sz=(i<nA)?c1.size():c0.size(); if(ch[i]>=sz) okc=false; } if(nA==2&&ch[0]>ch[1]) okc=false; if(nB==2&&ch[2]>ch[3]) okc=false;
        if(okc){ n=tot; for(int i=0;i<d;i++)adj[i]=da[i]; for(int i=d;i<n;i++)adj[i]=0; auto E=[&](int a,int b){adj[a]|=1u<<b;adj[b]|=1u<<a;};
          for(int i=0;i<k;i++) E(hub[i], (i<nA)? c1[ch[i]] : c0[ch[i]]);
          int xs=d+k; if(k==4){ E(xs,hub[0]);E(xs,hub[1]); E(xs+1,hub[2]);E(xs+1,hub[3]); E(xs+2,hub[2]);E(xs+2,hub[3]); for(int i=0;i<4;i++)E(xs+3,hub[i]); }
          else { E(xs,hub[0]);E(xs,hub[1]); E(xs+1,hub[0]);E(xs+1,hub[1]); for(int i=0;i<3;i++)E(xs+2,hub[i]); }
          nb++; if(isH2()){ nh++; printf("H2 %d %d %d %d %d %d %s\n",n,P,SC,F,B,2*F-B-P-1,g6str().c_str()); fflush(stdout);} }
        int i=0; while(i<k){ int sz=(i<nA)?c1.size():c0.size(); if(++ch[i]<sz) break; ch[i]=0; i++; } if(i==k) break; } } }
  printf("SUM gadgets=%ld built=%ld h2=%ld\n",ng,nb,nh); }
