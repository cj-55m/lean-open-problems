// peel_tool.cpp -- R2 "peel-critical" (owner: peel-critical agent; do not overwrite).
// graph6 on stdin, n <= 18 (single-char n).  usage: peel_tool <mode>
//  mode s : (*) test for every (G,v) of every input graph; prints UNPEELABLE lines, per-graph "G" line, histogram of shortest witness length.
//  mode k : test Lemma C1/C2: every connected tau-edge-critical input graph (n>=3) is 2-connected and has f(G-w)=f(G) for all w.
//  mode c : keep only 2-connected tau-edge-critical graphs (f(G-e)=f+1 for all e); for them print CRIT line and per-v line with
//           Theorem-M bad-case flag, shortest witness (len,kind,df,db,c'), shortest witness that is a prefix (from v) of the cycle of an
//           induced unicyclic subgraph on f+1 vertices (oncyc), and same restricted to cycles through v.
// witness kinds: 1 = Hamiltonian path from v; 2 = (b) 2df+c' >= db+2; 3 = (c) 2df+c' >= db+1 and last vertex has a nbr outside X.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u32;
int n; u32 adj[20]; u32 full;
vector<signed char> fT,bT,cT,kT; vector<unsigned char> eT; vector<u32> en;
bool gbip;
bool readg6(const string&s){ if(s.empty()||s[0]=='>') return false; n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=1,bit=5; for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int c=s[k]-63; if((c>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} if(--bit<0){bit=5;k++;} } full=(1u<<n)-1; return true;}
bool bipS(u32 S){ u32 rem=S; while(rem){ u32 A=rem&-rem,Bm=0,fr=A,seen=A; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; bool inA=(A>>v)&1; u32 nb=adj[v]&S; if(inA){ if(nb&A) return false; u32 nw=nb&~seen; Bm|=nw; seen|=nw; fr|=nw;} else { if(nb&Bm) return false; u32 nw=nb&~seen; A|=nw; seen|=nw; fr|=nw;} } rem&=~seen;} return true;}
int F,B;
void tables(){ size_t N=(size_t)1<<n; fT.assign(N,0); bT.assign(N,0); cT.assign(N,0); kT.assign(N,0); eT.assign(N,0);
  gbip=bipS(full);
  for(u32 R=1;R<=full;R++){ int c=__builtin_popcount(R); int low=__builtin_ctz(R); eT[R]=eT[R&(R-1)]+__builtin_popcount(adj[low]&R);
    int cc=0,k=0; u32 rem=R; while(rem){u32 seen=rem&-rem, fr=seen; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; u32 nb=adj[v]&R&~seen; seen|=nb; fr|=nb;} rem&=~seen; k++; if(seen&(seen-1))cc++;} cT[R]=cc; kT[R]=k;
    int f=0,b=0; if(eT[R]-c+k==0) f=c; if(gbip) b=c; else if(bipS(R)) b=c;
    if(f<c||b<c) for(u32 t=R;t;t&=t-1){u32 Q=R^(t&-t); if(fT[Q]>f)f=fT[Q]; if(bT[Q]>b)b=bT[Q];}
    fT[R]=f; bT[R]=b; }
  F=fT[full]; B=bT[full]; }
bool twoconn(){ if(n<3) return false; if(kT[full]!=1) return false; for(int w=0;w<n;w++) if(kT[full^(1u<<w)]!=1) return false; return true; }
u32 coreOf(u32 S){ u32 C=S; bool ch=true; while(ch){ch=false; for(u32 t=C;t;t&=t-1){int v=__builtin_ctz(t); if(__builtin_popcount(adj[v]&C)<=1){C&=~(1u<<v);ch=true;}}} return C; }
vector<u32> cycles; // cores of induced unicyclic (f+1)-subgraphs (distinct)
bool critical(){ u32 crit[20]; for(int i=0;i<n;i++)crit[i]=0; cycles.clear();
  for(u32 S=1;S<=full;S++){ if(__builtin_popcount(S)!=F+1) continue; if(eT[S]-(F+1)+kT[S]!=1) continue; u32 C=coreOf(S); cycles.push_back(C);
    for(u32 t=C;t;t&=t-1){int v=__builtin_ctz(t); crit[v]|=adj[v]&C;} }
  for(int i=0;i<n;i++) if(crit[i]!=adj[i]) return false;
  sort(cycles.begin(),cycles.end()); cycles.erase(unique(cycles.begin(),cycles.end()),cycles.end()); return true; }
// witness test for vertex set S (path from v), ends = mask of possible last vertices
int wkind(u32 S,u32 ends){ u32 R=full^S; if(!R) return 1; int df=F-fT[R], db=B-bT[R]; int lhs=2*df+cT[R]; if(lhs>=db+2) return 2;
  if(lhs>=db+1){ for(u32 t=ends;t;t&=t-1){int x=__builtin_ctz(t); if(adj[x]&R) return 3;} } return 0; }
struct W{int len,kind; u32 S;};
W shortest(int v,bool &ham){ W w={99,0,0}; en.assign((size_t)1<<n,0); u32 vb=1u<<v; ham=false;
  for(u32 S=vb;S<=full;S++){ if(!(S&vb)) continue; u32 e=0; if(S==vb) e=vb; else for(u32 t=S&~vb;t;t&=t-1){int x=__builtin_ctz(t); if(adj[x]&en[S^(1u<<x)]) e|=1u<<x;}
    en[S]=e; if(!e) continue; if(S==full) ham=true; int len=__builtin_popcount(S); if(len>=w.len) continue; int k=wkind(S,e); if(k){w.len=len;w.kind=k;w.S=S;} }
  return w; }
// shortest witness that is a prefix of a cycle C through v (both directions); returns 99 if none
int oncycle(int v,u32 C,int &kind){ int best=99; for(u32 t=adj[v]&C;t;t&=t-1){ int a=__builtin_ctz(t); u32 X=1u<<v; int last=v; int cur=a; int len=1; 
    if(wkind(X,X)&&1<best){best=1;kind=wkind(X,X);}
    while(true){ X|=1u<<cur; len++; int k=wkind(X,1u<<cur); if(k&&len<best){best=len;kind=k;} u32 nx=adj[cur]&C&~X; if(!nx) break; last=cur; cur=__builtin_ctz(nx);} (void)last; }
  return best; }
int main(int argc,char**argv){ char mode=argv[1][0]; string s; long cnt=0,ncrit=0,pairs=0,bad=0,unpeel=0; map<int,long> hl,hlbad,hk; map<pair<int,int>,long> hcyc;
  while(getline(cin,s)){ if(!readg6(s)) continue; cnt++; tables();
    if(mode=='k'){ if(n<3) continue; if(!critical()) continue; ncrit++; if(!twoconn()){ printf("C1FAIL %s\n",s.c_str()); } bool w=true; for(int x=0;x<n;x++) if(fT[full^(1u<<x)]!=F) w=false; if(!w) printf("C2FAIL %s\n",s.c_str()); continue; }
    if(mode=='c'){ if(!twoconn()) continue; if(!critical()) continue; ncrit++; }
    int m=eT[full]; int maxd=0,mind=99; for(int i=0;i<n;i++){int d=__builtin_popcount(adj[i]); maxd=max(maxd,d); mind=min(mind,d);}
    string per; int gmax=0; int nbad=0;
    for(int v=0;v<n;v++){ pairs++; bool ham; W w=shortest(v,ham); u32 Rv=full^(1u<<v);
      bool badc = !ham && bT[Rv]==B-1 && fT[Rv]==F; if(badc) for(u32 t=adj[v];t;t&=t-1){int a=__builtin_ctz(t); if(fT[Rv&~(1u<<a)]!=F) badc=false;}
      if(mode=='c'&&!twoconn()) badc=false;
      if(w.len==99){ unpeel++; printf("UNPEELABLE v=%d n=%d f=%d b=%d %s\n",v,n,F,B,s.c_str()); fflush(stdout); continue; }
      hl[w.len]++; hk[w.kind]++; gmax=max(gmax,w.len); if(badc){bad++; nbad++; hlbad[w.len]++;}
      if(mode=='c'){ int k1=0,k2=0,oc=99,ocv=99; for(u32 C:cycles){ if((C>>v)&1){ int k; int l=oncycle(v,C,k); if(l<ocv){ocv=l;} } }
        // cycle not through v: path from v to cycle then along? only record through-v version
        (void)k1;(void)k2;(void)oc;
        if(!ham||badc){ hcyc[{w.len, ocv}]++; }
u32 R=full^w.S; char buf[256]; snprintf(buf,256,"V v=%d deg=%d ham=%d bad=%d len=%d kind=%d S=%x df=%d db=%d c=%d oncyc=%d %s\n",v,__builtin_popcount(adj[v]),(int)ham,(int)badc,w.len,w.kind,w.S,F-fT[R],B-bT[R],(int)cT[R],ocv,s.c_str()); if(badc||w.len>=3||ocv>w.len&&!ham) per+=buf; }
    }
    if(mode=='c'){ printf("CRIT n=%d m=%d f=%d tau=%d b=%d bip=%d mind=%d maxd=%d ncyc=%zu maxwit=%d nbad=%d %s\n",n,m,F,n-F,B,(int)gbip,mind,maxd,cycles.size(),gmax,nbad,s.c_str()); fputs(per.c_str(),stdout); }
    else printf("G n=%d m=%d f=%d b=%d bip=%d maxwit=%d nbad=%d %s\n",n,m,F,B,(int)gbip,gmax,nbad,s.c_str());
  }
  fprintf(stderr,"graphs %ld crit %ld pairs %ld unpeelable %ld badpairs %ld | minlen:",cnt,ncrit,pairs,unpeel,bad); for(auto&kv:hl)fprintf(stderr," %d:%ld",kv.first,kv.second);
  fprintf(stderr," | kind:"); for(auto&kv:hk)fprintf(stderr," %d:%ld",kv.first,kv.second);
  fprintf(stderr," | minlen(bad):"); for(auto&kv:hlbad)fprintf(stderr," %d:%ld",kv.first,kv.second);
  fprintf(stderr," | (len,oncyc) nonham-or-bad:"); for(auto&kv:hcyc)fprintf(stderr," (%d,%d):%ld",kv.first.first,kv.first.second,kv.second); fprintf(stderr,"\n");
}
