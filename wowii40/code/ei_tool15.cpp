// ei_tool.cpp -- R1 "endpoint-induction" analysis tool for WOWII 40.  (Do not overwrite: owned by endpoint-induction.)
// Reads graph6 (n<=13) on stdin (e.g. from `geng -c n`).  Phi_v = 2f - b - p_v, p_v = min path cover with v an endpoint.
// mode 0: check S(G): Phi_v >= 1 for every v, on EVERY input graph; histogram of min_v Phi_v and of slack 2f-b-p-1.
// mode 1: only tau-edge-critical graphs (f(G-e)=f(G)+1 for every edge e): print "CRIT n m f b p slack minPhi maxPhi g6 sc=.."
// mode 3: residual analysis for the plain conjecture (traceable / cut vertex / scattering / lemma reductions).
// mode 4: numeric test of endpoint lemmas E1 (edge), E2 (forest-essential vertex), E3 (pair removal).
// mode 5: peelability (star) test, endpoint+plain forms;  mode 6: plain form only.
// mode 7: S-residual: pairs (G,v) for which no one-step endpoint reduction applies.
#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[16];
static signed char cyc[1<<15]; static unsigned short hpm[1<<15]; static signed char cov[1<<15];
static signed char fT[1<<15],bT[1<<15],cT[1<<15]; static unsigned short en[1<<15];
int comps(unsigned S){int c=0; unsigned rem=S; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&S&~seen; seen|=nb; fr|=nb;} rem&=~seen; c++;} return c;}
int edges(unsigned S){int e=0; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); e+=__builtin_popcount(adj[v]&S);} return e/2;}
bool bip(unsigned S){ unsigned rem=S; while(rem){ unsigned A=rem&-rem,B=0,fr=A; unsigned seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; unsigned nb=adj[v]&S; if(inA){ if(nb&A) return false; unsigned nw=nb&~seen; B|=nw; seen|=nw; fr|=nw;} else { if(nb&B) return false; unsigned nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
bool readg6(const string&s){ if(s.empty()||s[0]=='>') return false; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=1,bit=5; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int c=s[k]-63; if((c>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;k++;} } return true;}
int F,B,P; int pv[16];
// tables: cyc[S]; fT[R], bT[R] = f, b of G[R]; cT[R] = number of components of G[R] with >=2 vertices
void compFB(){ unsigned full=(1u<<n)-1; cyc[0]=0; fT[0]=bT[0]=cT[0]=0;
  for(unsigned R=1;R<=full;R++){ int c=__builtin_popcount(R); cyc[R]=edges(R)-c+comps(R); int f=0,b=0; if(cyc[R]==0) f=c; if(bip(R)) b=c;
    if(f<c||b<c) for(unsigned t=R;t;t&=t-1){unsigned Q=R^(t&-t); if(fT[Q]>f)f=fT[Q]; if(bT[Q]>b)b=bT[Q];} fT[R]=f;bT[R]=b;
    int cc=0; unsigned rem=R; while(rem){unsigned seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&R&~seen; seen|=nb; fr|=nb;} rem&=~seen; if(seen&(seen-1))cc++;} cT[R]=cc; }
  F=fT[full]; B=bT[full]; }
bool critical(){ unsigned full=(1u<<n)-1; unsigned crit[16]; for(int i=0;i<n;i++)crit[i]=0;
  for(unsigned S=1;S<=full;S++){ if(cyc[S]!=1||__builtin_popcount(S)!=F+1) continue; unsigned C=S; bool ch=true; while(ch){ch=false; for(unsigned t=C;t;t&=t-1){int v=__builtin_ctz(t); if(__builtin_popcount(adj[v]&C)<=1){C&=~(1u<<v);ch=true;}}}
    for(unsigned t=C;t;t&=t-1){int v=__builtin_ctz(t); crit[v]|=adj[v]&C;} }
  for(int i=0;i<n;i++) if(crit[i]!=adj[i]) return false; return true; }
int pR(unsigned R,int v){int best=99; unsigned rest=R^(1u<<v); for(unsigned T=rest;;T=(T-1)&rest){ if((hpm[T|(1u<<v)]>>v)&1){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} return best;}
void compP(){ unsigned full=(1u<<n)-1; hpm[0]=0;
  for(unsigned S=1;S<=full;S++){ unsigned m=0; if(!(S&(S-1))) m=S; else for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); if(adj[v]&hpm[S^(1u<<v)]) m|=1u<<v;} hpm[S]=m; }
  cov[0]=0; for(unsigned S=1;S<=full;S++){ unsigned low=S&-S, rest=S^low; int best=99; for(unsigned T=rest;;T=(T-1)&rest){ if(hpm[T|low]){int c=cov[rest^T]+1; if(c<best)best=c;} if(!T)break;} cov[S]=best;}
  P=cov[full]; for(int v=0;v<n;v++) pv[v]=pR(full,v); }
int main(int argc,char**argv){ int mode=atoi(argv[1]); string s; long cnt=0,ncrit=0; map<int,long> hist,shist,minlen; long st[10]={0},tested[4]={0},cntv=0,bad=0,kinds[4]={0};
  while(getline(cin,s)){ if(!readg6(s)) continue; cnt++; compFB(); unsigned full=(1u<<n)-1;
    if(mode==1){ if(!critical()) continue; ncrit++; }
    compP();
    if(mode==0||mode==1){ int mn=99,mx=-99; for(int v=0;v<n;v++){int ph=2*F-B-pv[v]; mn=min(mn,ph); mx=max(mx,ph);} hist[mn]++; shist[2*F-B-P-1]++;
      if(mn<1){ printf("VIOLATION_S n=%d f=%d b=%d p=%d minPhi=%d %s\n",n,F,B,P,mn,s.c_str()); fflush(stdout);}
      if(2*F-B-P-1<0){ printf("COUNTEREXAMPLE n=%d f=%d b=%d p=%d %s\n",n,F,B,P,s.c_str()); fflush(stdout);}
      if(mode==1){ int sc=-99; for(unsigned X=0;X<full;X++){int c=comps(full&~X)-__builtin_popcount(X); if(c>sc)sc=c;} printf("CRIT %d %d %d %d %d %d %d %d %s sc=%d\n",n,edges(full),F,B,P,2*F-B-P-1,mn,mx,s.c_str(),sc); }
      continue; }
    if(mode==3){ if(P==1){st[0]++; continue;}
      bool cut=false; for(int w=0;w<n;w++) if(comps(full^(1u<<w))>1) cut=true; if(cut){st[1]++; continue;}
      int sc=-99; for(unsigned X=0;X<full;X++){int c=comps(full&~X)-__builtin_popcount(X); if(c>sc)sc=c;}
      if(sc>=P){st[2]++; continue;}
      int phi=2*F-B-P; bool A=false,C=false,C2=false,V=false;
      for(int w=0;w<n;w++){ unsigned R=full^(1u<<w); int fw=fT[R],bw=bT[R],pw=cov[R]; if(fw==F-1)A=true; if(pw>=P+1)C=true; if(pw>=P&&bw==B)C2=true; if(2*fw-bw-pw<=phi)V=true; }
      bool Bc=!critical(); if(A){st[3]++;} if(Bc){st[4]++;} if(C||C2){st[5]++;}
      if(A||C||C2||Bc) continue;
      st[6]++; printf("RESID n=%d m=%d f=%d b=%d p=%d sc=%d slack=%d vertexmono=%d %s\n",n,edges(full),F,B,P,sc,phi-1,(int)V,s.c_str()); continue; }
    if(mode==4){ int F0=F,B0=B,P0=P,pv0[16]; for(int v=0;v<n;v++)pv0[v]=pv[v];
      for(int w=0;w<n;w++){ unsigned R=full^(1u<<w); if(comps(R)!=1||n<3) continue; int fw=fT[R],bw=bT[R];
        if(fw==F0-1){ tested[1]++; if(2*F0-B0-P0 < 2*fw-bw-cov[R]) printf("FAIL E2 plain %s\n",s.c_str());
          for(int v=0;v<n;v++) if(v!=w && 2*F0-B0-pv0[v] < 2*fw-bw-pR(R,v)) printf("FAIL E2 v %s\n",s.c_str());
          for(unsigned t=adj[w];t;t&=t-1){int u=__builtin_ctz(t); if(2*F0-B0-pv0[w] < 2*fw-bw-pR(R,u)+1) printf("FAIL E2 w %s\n",s.c_str());} } }
      for(int v=0;v<n;v++) for(unsigned t=adj[v];t;t&=t-1){ int a=__builtin_ctz(t); unsigned R=full&~(1u<<v)&~(1u<<a); if(!R) continue; int fr=fT[R]; if(fr<=F0-1){ int br=bT[R]; for(unsigned q=adj[a]&R;q;q&=q-1){int u=__builtin_ctz(q); tested[2]++; if(2*F0-B0-pv0[v] < 2*fr-br-pR(R,u)) printf("FAIL E3 %s\n",s.c_str());} } }
      for(int x=0;x<n;x++)for(int y=x+1;y<n;y++) if((adj[x]>>y)&1){ adj[x]^=1u<<y; adj[y]^=1u<<x; if(comps(full)==1){ compFB(); if(F==F0){ compP(); tested[0]++; if(2*F0-B0-P0<2*F-B-P) printf("FAIL E1 plain %s\n",s.c_str()); for(int v=0;v<n;v++) if(2*F0-B0-pv0[v]<2*F-B-pv[v]) printf("FAIL E1 v %s\n",s.c_str()); } } adj[x]^=1u<<y; adj[y]^=1u<<x; }
      continue; }
    if(mode==5||mode==6){
      for(int v=0;v<n;v++){ cntv++; bool ok=false; int best=99; int kind=0; unsigned wS=0; int wdf=0,wdb=0,wc=0;
        for(unsigned S=1;S<=full;S++){ en[S]=0; if(!((S>>v)&1)) continue; if(S==(1u<<v)) en[S]=S; else for(unsigned t=S&~(1u<<v);t;t&=t-1){int x=__builtin_ctz(t); if(adj[x]&en[S^(1u<<x)]) en[S]|=1u<<x;}
          if(!en[S]) continue; unsigned R=full^S; int len=__builtin_popcount(S); bool good=false; int kd=0;
          if(!R){good=true;kd=1;}
          else { int df=F-fT[R], db=B-bT[R]; if(2*df+cT[R]>=db+2){good=true;kd=2;}
            else if(mode==5 && 2*df+cT[R]>=db+1){ // endpoint form: last vertex x of the path has a neighbour u in a NONTRIVIAL component of G-S
              bool nb=false; for(unsigned t=en[S];t&&!nb;t&=t-1){int x=__builtin_ctz(t); for(unsigned q=adj[x]&R;q;q&=q-1){int u=__builtin_ctz(q); if(adj[u]&R){nb=true;break;}}} if(nb){good=true;kd=3;} } }
          if(good){ ok=true; if(len<best){best=len;kind=kd; wS=S; wdf=F-fT[R]; wdb=B-bT[R]; wc=cT[R];} } }
        if(ok && argc>2 && best>=atoi(argv[2])) printf("WIT v=%d n=%d f=%d b=%d p=%d pv=%d len=%d kind=%d S=%x df=%d db=%d c=%d crit=%d %s\n",v,n,F,B,P,pv[v],best,kind,wS,wdf,wdb,wc,(int)critical(),s.c_str());
        if(!ok){bad++; printf("UNPEELABLE v=%d n=%d f=%d b=%d p=%d pv=%d %s\n",v,n,F,B,P,pv[v],s.c_str());} else { minlen[best]++; kinds[kind]++; } }
      continue; }
    if(mode==7){ // S-residual pairs
      bool anycut=false; for(int w=0;w<n;w++) if(comps(full^(1u<<w))>1) anycut=true; if(anycut){st[0]+=n; continue;}
      bool Bc=!critical();
      for(int v=0;v<n;v++){ cntv++; if(pv[v]==1){st[1]++;continue;} if(Bc){st[2]++;continue;}
        unsigned Rv=full^(1u<<v); int phi=2*F-B-pv[v];
        if(fT[Rv]==F-1||bT[Rv]==B){st[3]++;continue;}
        bool d=false; for(unsigned t=adj[v];t;t&=t-1){int a=__builtin_ctz(t); if(fT[Rv&~(1u<<a)]<=F-1)d=true;} if(d){st[4]++;continue;}
        bool mono=false; for(int w=0;w<n;w++) if(w!=v){unsigned R=full^(1u<<w); if(2*fT[R]-bT[R]-pR(R,v)<=phi) mono=true;} if(mono){st[5]++; printf("BADCASE v=%d n=%d m=%d f=%d b=%d p=%d pv=%d Phi_v=%d deg=%d %s\n",v,n,edges(full),F,B,P,pv[v],phi,__builtin_popcount(adj[v]),s.c_str()); continue;}
        st[6]++; printf("SRESID v=%d n=%d m=%d f=%d b=%d p=%d pv=%d Phi_v=%d %s\n",v,n,edges(full),F,B,P,pv[v],phi,s.c_str()); }
      continue; }
  }
  fprintf(stderr,"graphs %ld crit %ld minPhi-hist:",cnt,ncrit); for(auto&kv:hist)fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr," slack-hist:"); for(auto&kv:shist)fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr,"\n");
  if(mode==3) fprintf(stderr,"mode3: traceable %ld cutvertex %ld scattering %ld | among rest: A(f-essential vertex) %ld, noncritical edge %ld, C/C' %ld, RESIDUAL %ld\n",st[0],st[1],st[2],st[3],st[4],st[5],st[6]);
  if(mode==4) fprintf(stderr,"mode4: E1 instances %ld, E2 instances %ld, E3 instances %ld\n",tested[0],tested[1],tested[2]);
  if(mode==5||mode==6){ fprintf(stderr,"mode%d: pairs %ld unpeelable %ld; shortest-witness kind: ham %ld plain %ld endpoint %ld; minlen:",mode,cntv,bad,kinds[1],kinds[2],kinds[3]); for(auto&kv:minlen)fprintf(stderr," %d:%ld",kv.first,kv.second); fprintf(stderr,"\n"); }
  if(mode==7) fprintf(stderr,"mode7: pairs(2-conn) %ld | cutvertex-graph pairs %ld | pv=1 %ld | noncritical edge %ld | v f-essential or b(G-v)=b %ld | pair removal %ld | monotone w %ld | SRESIDUAL %ld\n",cntv,st[0],st[1],st[2],st[3],st[4],st[5],st[6]);
}
