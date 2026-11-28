#include "lib.h"
// CX2.0 hub criterion: G(Gamma,A,h) traceable iff Gamma has Ham path with an end in A. And CX2.1 family values.
static u32 hamends(const G&g){ // set of vertices that are an end of some Hamiltonian path
  int n=g.n; u32 N=1u<<n, all=N-1, res=0; vector<u32> r(N);
  for(int s=0;s<n;s++){ fill(r.begin(),r.end(),0); r[1u<<s]=1u<<s; for(u32 m=1;m<N;m++){ if(!r[m])continue; u32 e=r[m]; while(e){int v=__builtin_ctz(e);e&=e-1; u32 x=g.a[v]&~m; while(x){int w=__builtin_ctz(x);x&=x-1; r[m|1u<<w]|=1u<<w;}} } if(r[all]) res|=1u<<s; }
  return res; }
int main(int argc,char**argv){ if(argc>1 && string(argv[1])=="fam"){ for(int r=4;r<=9;r++){ G g; int n=r+7; g.n=n; for(int i=0;i<n;i++)g.a[i]=0; auto E=[&](int a,int b){g.a[a]|=1u<<b;g.a[b]|=1u<<a;};
      // c: 0..r-1 ; y: r..r+2 ; s: r+3,r+4 ; x: r+5,r+6
      for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)E(i,j); for(int i=0;i<3;i++)E(r+i,i);
      for(int h=0;h<2;h++){ int s=r+3+h; E(s,r+5);E(s,r+6); for(int i=0;i<3;i++)E(s,r+i); for(int i=3;i<r;i++)E(s,i); }
      u32 all=(1u<<n)-1; bool tc=true; for(int v=0;v<n;v++) if(!connected(g,all&~(1u<<v))) tc=false;
      int f=fnum(g),b=bnum(g),p=pnum(g),sc=scat(g);
      printf("r=%d n=%d %s 2conn=%d bip=%d f=%d b=%d p=%d scat=%d slack=%d %s\n",r,n,tog6(g).c_str(),tc,(int)bipartite(g,all),f,b,p,sc,2*f-b-p-1,(tc&&f==7&&b==9&&p==2&&sc==1)?"OK":"MISMATCH"); fflush(stdout);} return 0; }
  int hmax=atoi(argv[1]); string s; long long cnt=0,fail=0,pos=0; while(getline(cin,s)){ G gm; readg6(s,gm); int k=gm.n; u32 ends=hamends(gm);
    for(int h=1;h<=hmax;h++){ if(k+2*h>13) continue; for(u32 A=0;A<(1u<<k);A++){ G g; g.n=k+2*h; for(int i=0;i<g.n;i++)g.a[i]=i<k?gm.a[i]:0; auto E=[&](int a,int b){g.a[a]|=1u<<b;g.a[b]|=1u<<a;};
        for(int j=0;j<h;j++){ int hub=k+j; for(int q=0;q<h;q++)E(hub,k+h+q); for(int v=0;v<k;v++) if(A>>v&1)E(hub,v); }
        bool tr=hamends(g)!=0; bool crit=(ends&A)!=0; cnt++; if(tr)pos++; if(tr!=crit){fail++; printf("FAIL %s A=%u h=%d\n",s.c_str(),A,h);} } } }
  printf("triples=%lld traceable=%lld FAIL=%lld\n",cnt,pos,fail); }
