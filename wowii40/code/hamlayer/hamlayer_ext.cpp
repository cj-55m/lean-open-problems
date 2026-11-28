// hamlayer_ext m [verbose]: induction-step test for the structured Gallai-Milgram statement S2.
// For every (G,M), every ini-minimal path cover P of D=D_M, look for an initial vertex v (path v->u->...) such that
//   (a) P-v is ini-minimal in D-v, and
//   (b) EVERY structured forest F' of (D-v,P-v) extends to a structured forest of (D,P):
//        option X: F'+x_v forest ; option Y: F'-x_u+x_v+y_v forest ; (trivial path {v}: F'+x_v+y_v forest)
// E1: exists v with (a),(b).   E1w: exists v with (a) and SOME F' extending.   Also counts covers with no v satisfying (a).
#include <bits/stdc++.h>
using namespace std;
int n,m; unsigned adj[16]; int part[8]; unsigned out[8]; char buf[512]; int verbose; long printed=0;
long nGM,ncov,failE1,failE1w,noA;
bool acyclicSub(unsigned S){ bool ch=true; while(ch&&S){ch=false; for(unsigned t=S;t;t&=t-1){int v=__builtin_ctz(t); unsigned nb=adj[v]&S; if(!(nb&(nb-1))){S^=1u<<v;ch=true;}}} return S==0; }
int succ[8]; unsigned alive; vector<array<int,8>> *cv;
void gen(int i,unsigned usedIn){ while(i<m && !((alive>>i)&1))i++; if(i>=m){ for(int s=0;s<m;s++) if((alive>>s)&1){int v=s,c=0; while(succ[v]>=0&&c<=m){v=succ[v];c++;} if(c>m)return;} array<int,8> a; for(int t=0;t<8;t++)a[t]=(t<m&&((alive>>t)&1))?succ[t]:-1; cv->push_back(a); return; }
  succ[i]=-1; gen(i+1,usedIn); for(unsigned t=out[i]&alive&~usedIn;t;t&=t-1){int j=__builtin_ctz(t); succ[i]=j; gen(i+1,usedIn|(1u<<j));} succ[i]=-1; }
unsigned iniOf(const array<int,8>&s,unsigned al){ unsigned hasIn=0; for(int i=0;i<m;i++) if(((al>>i)&1)&&s[i]>=0)hasIn|=1u<<s[i]; return al&~hasIn; }
bool iniMinimal(unsigned I,const unsigned char*tab){ for(unsigned s=(I-1)&I;;s=(s-1)&I){ if(tab[s])return false; if(!s)break; } return true; }
// enumerate structured sets of cover s on alive al; call back
template<class Fn> void forStructured(const array<int,8>&s,unsigned al,Fn fn){ int ai[8],aj[8],l=0; unsigned hasIn=0; for(int i=0;i<m;i++) if(((al>>i)&1)&&s[i]>=0){ai[l]=i;aj[l]=s[i];l++;hasIn|=1u<<s[i];}
  unsigned base=0; for(int i=0;i<m;i++) if((al>>i)&1){ if(!((hasIn>>i)&1))base|=1u<<i; if(s[i]<0)base|=1u<<part[i]; }
  for(unsigned c=0;c<(1u<<l);c++){ unsigned S=base; for(int t=0;t<l;t++) S|= ((c>>t)&1)? (1u<<part[ai[t]]) : (1u<<aj[t]); if(acyclicSub(S)) fn(S); } }
void rec(int i,unsigned usedY){ if(i==m){ for(int a=0;a<m;a++){out[a]=0; for(int b=0;b<m;b++) if(a!=b && ((adj[part[a]]>>b)&1)) out[a]|=1u<<b;}
    unsigned ALL=(1u<<m)-1; vector<array<int,8>> covers; static unsigned char iniA[256]; memset(iniA,0,256); alive=ALL; cv=&covers; gen(0,0); for(auto&c:covers)iniA[iniOf(c,ALL)]=1;
    static unsigned char iniV[8][256]; for(int v=0;v<m;v++){ memset(iniV[v],0,256); vector<array<int,8>> c2; alive=ALL&~(1u<<v); cv=&c2; gen(0,0); for(auto&c:c2)iniV[v][iniOf(c,alive)]=1; }
    nGM++;
    for(auto&c:covers){ unsigned I=iniOf(c,ALL); if(!iniMinimal(I,iniA))continue; ncov++; bool e1=false,e1w=false,anyA=false;
      for(unsigned t=I;t&&!e1;t&=t-1){ int v=__builtin_ctz(t); int u=c[v]; unsigned al=ALL&~(1u<<v); array<int,8> c2=c; c2[v]=-1; unsigned I2=iniOf(c2,al); if(!iniMinimal(I2,iniV[v]))continue; anyA=true;
        bool all=true,some=false; int xv=v,yv=part[v];
        forStructured(c2,al,[&](unsigned S){ bool ok; if(u<0) ok=acyclicSub(S|(1u<<xv)|(1u<<yv)); else ok=acyclicSub(S|(1u<<xv)) || acyclicSub((S&~(1u<<u))|(1u<<xv)|(1u<<yv)); if(ok)some=true; else all=false; });
        if(all&&some)e1=true; if(some)e1w=true; }
      if(!anyA)noA++; if(!e1){failE1++; if(verbose&&printed<verbose){printed++; char bb[512]; strcpy(bb,buf); bb[strcspn(bb," \n")]=0; printf("E1FAIL %s M=",bb); for(int a=0;a<m;a++)printf("%d-%d ",a,part[a]); printf(" succ="); for(int a=0;a<m;a++)printf("%d ",c[a]); printf(" anyA=%d e1w=%d\n",(int)anyA,(int)e1w);} } if(!e1w)failE1w++; }
    return; }
  for(unsigned t=adj[i]&~usedY;t;t&=t-1){int y=__builtin_ctz(t); part[i]=y; rec(i+1,usedY|(1u<<y));} }
int main(int argc,char**argv){ m=atoi(argv[1]); n=2*m; verbose=argc>2?atoi(argv[2]):0;
  while(fgets(buf,512,stdin)){ if(buf[0]-63!=n)continue; for(int i=0;i<n;i++)adj[i]=0; int k=0; const char*p=buf+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=((p[k/6]-63)>>(5-k%6))&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    rec(0,0); }
  printf("m=%d (G,M)=%ld inimin covers=%ld | E1 fail=%ld | E1w fail=%ld | no vertex with (a)=%ld\n",m,nGM,ncov,failE1,failE1w,noA); }
