// random star-systems n=7,8 (random incidence deletion from n-1 copies of B keeping the star condition):
// P1-Ham at every v, Lemma R1 (both conclusions), F2, Lemma Z on random (h,g)
#include <bits/stdc++.h>
using namespace std; int pc(int x){return __builtin_popcount(x);}
int fJ(const vector<int>&A,int J){int f=0; for(int a:A) if(pc(a&J)>=2) f++; return f;}
bool starOK(const vector<int>&A,int N){ for(int J=0;J<(1<<N);J++){int s=pc(J); if(s>=2&&fJ(A,J)<s-1) return false;} return true;}
bool dfs(const vector<int>&A,int N,int cur,int vis,int used){ if(vis==(1<<N)-1) return true;
  for(int t=0;t<(int)A.size();t++) if(!(used>>t&1)&&(A[t]>>cur&1)){int c=A[t]&~vis; for(int u=0;u<N;u++) if(c>>u&1) if(dfs(A,N,u,vis|1<<u,used|1<<t)) return true;} return false;}
int main(int argc,char**argv){ int n=atoi(argv[1]),N=atoi(argv[2]); mt19937 rng(atoi(argv[3])); int k=n-1,full=(1<<n)-1;
  long long sys=0,p1f=0,r1f=0,r1inst=0,f2f=0,zinst=0,zf=0,gempty=0;
  for(int it=0;it<N;it++){ vector<int> A(k,full); vector<pair<int,int>> inc; for(int t=0;t<k;t++) for(int b=0;b<n;b++) inc.push_back({t,b}); shuffle(inc.begin(),inc.end(),rng);
    int stop=rng()%inc.size(); int cnt=0;
    for(auto [t,b]:inc){ if(cnt++>stop && rng()%3==0) continue; A[t]&=~(1<<b); if(!starOK(A,n)) A[t]|=1<<b; }
    sys++; vector<char> tight(full+1,0); for(int J=0;J<=full;J++) if(pc(J)>=2&&fJ(A,J)==pc(J)-1) tight[J]=1;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++) if(pc(A[i])==2&&pc(A[j])==2&&(A[i]&A[j])) f2f++;
    for(int v=0;v<n;v++){ if(!dfs(A,n,v,1<<v,0)) p1f++; bool any=false;
      for(int t=0;t<k;t++) if(A[t]>>v&1){ bool hyp=true; for(int K=0;K<=full;K++) if(tight[K]&&!(K>>v&1)&&pc(A[t]&K)>=2){hyp=false;break;} if(!hyp) continue; any=true;
        vector<int> A2; for(int s=0;s<k;s++) if(s!=t){int m=0,q=0; for(int i=0;i<n;i++) if(i!=v){ if(A[s]>>i&1) m|=1<<q; q++;} A2.push_back(m);} r1inst++;
        if(!starOK(A2,n-1)) r1f++;
        for(int u=0;u<n;u++) if(u!=v&&(A[t]>>u&1)) if(!dfs(A,n,u,(1<<v)|(1<<u),1<<t)) r1f++; }
      if(!any) gempty++; }
    // Lemma Z: random h,g via random greedy matchings with retries
    for(int rep=0;rep<20;rep++){ vector<int> h(k),g(k); bool ok=true; int used=0; vector<int> ord(k); iota(ord.begin(),ord.end(),0); shuffle(ord.begin(),ord.end(),rng);
      // random SDR by augmenting search
      function<bool(int,vector<int>&,int&,const vector<int>*)> sdr=[&](int i,vector<int>&x,int&u,const vector<int>*av)->bool{ if(i==k) return true; int t=ord[i]; vector<int> c; for(int b=0;b<n;b++) if((A[t]>>b&1)&&!(u>>b&1)&&(!av||(*av)[t]!=b)) c.push_back(b); shuffle(c.begin(),c.end(),rng);
        for(int b:c){ x[t]=b; u|=1<<b; if(sdr(i+1,x,u,av)) return true; u&=~(1<<b);} return false;};
      used=0; if(!sdr(0,h,used,nullptr)) continue; shuffle(ord.begin(),ord.end(),rng); used=0; if(!sdr(0,g,used,&h)) continue;
      zinst++; int hm=0,gm=0; for(int t=0;t<k;t++){hm|=1<<h[t];gm|=1<<g[t];} int r=__builtin_ctz(full&~gm);
      int Z=1<<r; bool ch=true; while(ch){ch=false; for(int t=0;t<k;t++) if((A[t]&~(1<<h[t])&Z)&&!(Z>>g[t]&1)){Z|=1<<g[t];ch=true;}}
      int TZ=0; for(int t=0;t<k;t++) if(Z>>g[t]&1) TZ++; if(TZ!=pc(Z)-1||fJ(A,Z)!=pc(Z)-1) zf++;
      for(int t=0;t<k;t++) if(!(Z>>g[t]&1) && ((A[t]&Z)&~(1<<h[t]))) zf++; }
  }
  printf("n=%d random star-systems=%lld P1Ham fail=%lld Gempty pairs=%lld R1 instances=%lld R1 fail=%lld F2 fail=%lld Z instances=%lld Z fail=%lld\n",n,sys,p1f,gempty,r1inst,r1f,f2f,zinst,zf);}
