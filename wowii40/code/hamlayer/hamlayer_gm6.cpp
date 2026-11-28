// hamlayer_gm m [verbose]: for every bipartite G (genbg m m) with PM M, D=D_M (i->j iff y_{M(i)} ~ x_j), and path covers P of D:
//  structured forest for P: keep x_{ini}, y_{ter}, and for each arc (i->j) of P exactly one of y_i, x_j  (so |F| = m + |P|), F induced forest of G.
//  S1: every MINIMUM path cover has a structured forest.   S1e: SOME minimum path cover has one.
//  S2: every ini-minimal cover (no cover P' with ini(P') proper subset of ini(P)) has one.
//  S3: every cover that is both ini-minimal and ter-minimal has one.
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16]; int part[8]; unsigned out[8]; char buf[512]; int verbose; long printed=0;
long nGM,f1,f1e,f2,f3,c1,c2,c3; 
bool acyclicSub(unsigned S){ bool ch=true; while(ch&&S){ch=false; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){S^=1u<<v;ch=true;}}} return S==0; }
int succ[8]; vector<array<int,8>> covers; 
void gen(int i,unsigned usedIn){ if(i==m){ // check acyclic
    for(int s=0;s<m;s++){int v=s,c=0; while(succ[v]>=0&&c<=m){v=succ[v];c++;} if(c>m)return;} array<int,8> a; for(int t=0;t<8;t++)a[t]=t<m?succ[t]:-1; covers.push_back(a); return; }
  succ[i]=-1; gen(i+1,usedIn); for(unsigned t=out[i]&~usedIn;t;t&=t-1){int j=__builtin_ctz(t); succ[i]=j; gen(i+1,usedIn|(1u<<j));} succ[i]=-1; }
bool structured(const array<int,8>&s){ // arcs list
  int ai[8],aj[8],l=0; unsigned hasIn=0; for(int i=0;i<m;i++) if(s[i]>=0){ai[l]=i;aj[l]=s[i];l++;hasIn|=1u<<s[i];}
  unsigned base=0; for(int i=0;i<m;i++){ if(!((hasIn>>i)&1))base|=1u<<i; if(s[i]<0)base|=1u<<part[i]; }
  for(unsigned c=0;c<(1u<<l);c++){ unsigned S=base; for(int t=0;t<l;t++) S|= ((c>>t)&1)? (1u<<part[ai[t]]) : (1u<<aj[t]); if(acyclicSub(S))return true; } return false; }
bool pivoted(const array<int,8>&s){ // each path: pivot c; keep x of vertices up to c, y of vertices from c on
  unsigned hasIn=0; for(int i=0;i<m;i++) if(s[i]>=0)hasIn|=1u<<s[i];
  vector<vector<int>> paths; for(int i=0;i<m;i++) if(!((hasIn>>i)&1)){ vector<int> p; int v=i; while(v>=0){p.push_back(v); v=s[v];} paths.push_back(p);} 
  int k=paths.size(); vector<int> piv(k,0);
  while(true){ unsigned S=0; for(int a=0;a<k;a++){ for(int t=0;t<(int)paths[a].size();t++){ if(t<=piv[a])S|=1u<<paths[a][t]; if(t>=piv[a])S|=1u<<part[paths[a][t]]; } }
    if(acyclicSub(S))return true; int a=0; while(a<k){ if(++piv[a]<(int)paths[a].size())break; piv[a]=0; a++; } if(a==k)break; }
  return false; }
void rec(int i,unsigned usedY){ if(i==m){ for(int a=0;a<m;a++){out[a]=0; for(int b=0;b<m;b++) if(a!=b && ((adj[part[a]]>>b)&1)) out[a]|=1u<<b;}
    covers.clear(); gen(0,0); static unsigned char iniA[256],terA[256]; memset(iniA,0,256); memset(terA,0,256); int kmin=99;
    vector<unsigned> I(covers.size()),T(covers.size());
    for(size_t c=0;c<covers.size();c++){ unsigned hasIn=0,ter=0; int k=0; for(int v=0;v<m;v++){ if(covers[c][v]>=0)hasIn|=1u<<covers[c][v]; else {ter|=1u<<v;k++;} } I[c]=((1u<<m)-1)&~hasIn; T[c]=ter; iniA[I[c]]=1; terA[ter]=1; kmin=min(kmin,k); }
    nGM++; bool b1=true,b1e=false,b2=true,b3=true;
    for(size_t c=0;c<covers.size();c++){ int k=__builtin_popcount(T[c]); bool im=true,tm=true; for(unsigned s=(I[c]-1)&I[c];;s=(s-1)&I[c]){ if(iniA[s]){im=false;break;} if(!s)break; }
      if(!im&&k>kmin)continue; for(unsigned s=(T[c]-1)&T[c];;s=(s-1)&T[c]){ if(terA[s]){tm=false;break;} if(!s)break; }
      bool st=pivoted(covers[c]); if(k==kmin){c1++; if(st)b1e=true; else b1=false;} if(im){c2++; if(!st){b2=false; if(verbose&&printed<verbose&&k>kmin){printed++; char bb[512]; strcpy(bb,buf); bb[strcspn(bb," \n")]=0; printf("S2FAIL %s M=",bb); for(int a=0;a<m;a++)printf("%d-%d ",a,part[a]); printf(" succ="); for(int a=0;a<m;a++)printf("%d ",covers[c][a]); printf(" k=%d kmin=%d tm=%d\n",k,kmin,(int)tm);} } }
      if(im&&tm){c3++; if(!st)b3=false;} }
    if(!b1)f1++; if(!b1e)f1e++; if(!b2)f2++; if(!b3)f3++; return; }
  for(unsigned t=adj[i]&~usedY;t;t&=t-1){int y=__builtin_ctz(t); part[i]=y; rec(i+1,usedY|(1u<<y));} }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; verbose=argc>2?atoi(argv[2]):0;
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    rec(0,0); }
  printf("m=%d (G,M)=%ld | S1 fail(some min cover w/o structured forest)=%ld | S1e fail(no min cover has one)=%ld | S2 fail(ini-minimal)=%ld | S3 fail(ini+ter-minimal)=%ld | covers tested min=%ld inimin=%ld both=%ld\n",m,nGM,f1,f1e,f2,f3,c1,c2,c3); }
