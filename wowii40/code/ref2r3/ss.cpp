// R3 referee 2: independent check of star-system lemmas (p1open_ham_form.md): F1-F4, R1, Z, census, P1-Ham.
// Usage: ss n [zmode]   zmode=1: exhaustive Lemma Z over all (h,g) pairs; 2: sampled (first 50 h per system)
#include <bits/stdc++.h>
using namespace std;
int n,k; vector<int> L; // labels as masks
int pc(int x){return __builtin_popcount(x);}
bool starOK(const vector<int>&A,int N){ // f(J)>=|J|-1 for all J, |A|=N-1 assumed by caller
  for(int J=0;J<(1<<N);J++){int s=pc(J); if(s<2)continue; int f=0; for(int a:A) if(pc(a&J)>=2) f++; if(f<s-1) return false;} return true;}
int fJ(const vector<int>&A,int J){int f=0; for(int a:A) if(pc(a&J)>=2) f++; return f;}
// rainbow Ham path from v, optionally with forced first (label t0, vertex u0); optional end w
bool dfs(const vector<int>&A,int N,int cur,int vis,int used,int w){
  if(vis==(1<<N)-1) return w<0||cur==w;
  for(int t=0;t<(int)A.size();t++) if(!(used>>t&1) && (A[t]>>cur&1)){
    int c=A[t]&~vis; for(int u=0;u<N;u++) if(c>>u&1){ if(dfs(A,N,u,vis|1<<u,used|1<<t,w)) return true; }
  } return false;}
bool hamFrom(const vector<int>&A,int N,int v){return dfs(A,N,v,1<<v,0,-1);}
long long canonKey(const vector<int>&A,int N){ // min over perms
  vector<int> p(N); iota(p.begin(),p.end(),0); long long best=LLONG_MAX;
  do{ vector<int> B; for(int a:A){int b=0; for(int i=0;i<N;i++) if(a>>i&1) b|=1<<p[i]; B.push_back(b);} sort(B.begin(),B.end());
    long long key=0; for(int b:B) key=key*64+b; best=min(best,key);}while(next_permutation(p.begin(),p.end()));
  return best;}
int main(int argc,char**argv){
  n=atoi(argv[1]); int zmode=argc>2?atoi(argv[2]):0; k=n-1;
  vector<int> subs; for(int m=0;m<(1<<n);m++) if(pc(m)>=2) subs.push_back(m);
  int S=subs.size();
  long long nstar=0,npairs=0,p1fail=0,gEmpty=0,r1hypfail=0,r1fail=0,f2fail=0,f4fail=0,ncrit=0,zinst=0,zfail=0;
  set<long long> critIso; map<long long,int> isoHas2; map<long long,bool> isoChain;
  vector<int> idx(k,0);
  // enumerate nondecreasing idx sequences
  function<void(int,int)> rec=[&](int pos,int lo){
    if(pos==k){
      vector<int> A(k); for(int i=0;i<k;i++) A[i]=subs[idx[i]];
      if(!starOK(A,n)) return; nstar++;
      int full=(1<<n)-1;
      // tight sets
      vector<char> tight(1<<n,0); for(int J=0;J<=full;J++) if(pc(J)>=2 && fJ(A,J)==pc(J)-1) tight[J]=1;
      // F2: two 2-labels disjoint
      for(int i=0;i<k;i++)for(int j=i+1;j<k;j++) if(pc(A[i])==2&&pc(A[j])==2&&(A[i]&A[j])) f2fail++;
      // F4: B-x tight iff x lies in exactly one 2-label; then every Ham path has x adj a
      for(int x=0;x<n;x++){int cnt=0,a=-1; for(int t=0;t<k;t++) if(pc(A[t])==2&&(A[t]>>x&1)){cnt++; a=__builtin_ctz(A[t]&~(1<<x));}
        bool tt = (n-1>=2)? tight[full&~(1<<x)] : (fJ(A,full&~(1<<x))==n-2);
        if(tt!=(cnt==1)) f4fail++; }
      for(int v=0;v<n;v++){
        npairs++; bool ok=hamFrom(A,n,v); if(!ok) p1fail++;
        bool any=false;
        for(int t=0;t<k;t++) if(A[t]>>v&1){
          bool hyp=true; for(int K=0;K<=full;K++) if(tight[K] && !(K>>v&1) && pc(A[t]&K)>=2){hyp=false;break;}
          if(!hyp) continue; any=true;
          // claim: (B-v, T-t) star-system, and for each u in A_t-v a path v,u,...
          vector<int> A2; for(int s=0;s<k;s++) if(s!=t){ // relabel B-v
            int m=0,q=0; for(int i=0;i<n;i++) if(i!=v){ if(A[s]>>i&1) m|=1<<q; q++;} A2.push_back(m);}
          if(n-1>=2 && !starOK(A2,n-1)) r1fail++;
          for(int u=0;u<n;u++) if(u!=v && (A[t]>>u&1)){ if(!dfs(A,n,u,(1<<v)|(1<<u),1<<t,-1)) r1fail++; }
        }
        if(!any) gEmpty++;
      }
      // criticality
      bool crit=true;
      for(int t=0;t<k&&crit;t++) for(int b=0;b<n;b++) if(A[t]>>b&1){ vector<int> A3=A; A3[t]&=~(1<<b); if(starOK(A3,n)){crit=false;break;} }
      if(crit){ ncrit++; long long key=canonKey(A,n); critIso.insert(key);
        bool has2=false; for(int a:A) if(pc(a)==2) has2=true; isoHas2[key]=has2;
        // full chain of tight sets J2 c J3 c ... c Jn=B
        vector<char> reach(1<<n,0); for(int J=0;J<=full;J++) if(pc(J)==2&&tight[J]) reach[J]=1;
        for(int J=0;J<=full;J++) if(reach[J]) for(int x=0;x<n;x++) if(!(J>>x&1)&&tight[J|1<<x]) reach[J|1<<x]=1;
        isoChain[key]= tight[full]&&reach[full];
      }
      // Lemma Z
      if(zmode){
        // all injective h: T->B with h(t) in A_t
        vector<vector<int>> H; vector<int> cur(k);
        function<void(int,int)> gen=[&](int t,int usedB){ if(t==k){H.push_back(cur);return;} for(int b=0;b<n;b++) if((A[t]>>b&1)&&!(usedB>>b&1)){cur[t]=b; gen(t+1,usedB|1<<b);} };
        gen(0,0);
        int lim = zmode==2? min((int)H.size(),12): H.size();
        for(int hi=0;hi<lim;hi++) for(int gi=0;gi<(int)H.size();gi++){
          auto&h=H[hi]; auto&g=H[gi]; bool disj=true; for(int t=0;t<k;t++) if(h[t]==g[t]) disj=false; if(!disj) continue;
          zinst++;
          int hm=0,gm=0; for(int t=0;t<k;t++){hm|=1<<h[t]; gm|=1<<g[t];}
          int v=__builtin_ctz(full&~hm), r=__builtin_ctz(full&~gm);
          // path structure: arcs g(t)->h(t): follow from v
          { int x=v,steps=0; vector<int> nxt(n,-1); for(int t=0;t<k;t++) nxt[g[t]]=h[t];
            while(nxt[x]>=0 && steps<=n){x=nxt[x];steps++;} if(x!=r) zfail++; }
          int Z=1<<r; bool ch=true; while(ch){ch=false; for(int t=0;t<k;t++) if((A[t]&~(1<<h[t])&Z) && !(Z>>g[t]&1)){Z|=1<<g[t];ch=true;}}
          int TZ=0; for(int t=0;t<k;t++) if(Z>>g[t]&1) TZ++;
          if(TZ!=pc(Z)-1) zfail++;
          for(int t=0;t<k;t++){ if(Z>>g[t]&1){ if(pc(A[t]&Z)<2) zfail++; } else { if((A[t]&Z)&~(1<<h[t])) zfail++; } }
          if(fJ(A,Z)!=pc(Z)-1) zfail++;
          // (c) Z={r} iff every label containing r has h(t)=r
          bool cc=true; for(int t=0;t<k;t++) if((A[t]>>r&1)&&h[t]!=r) cc=false; if((Z==(1<<r))!=cc) zfail++;
          // (b) for every z in Z exists g' disjoint from h, equal to g outside T_Z, missing z
          for(int z=0;z<n;z++) if(Z>>z&1){ bool found=false;
            for(auto&g2:H){ bool okk=true; int m=0; for(int t=0;t<k;t++){ if(g2[t]==h[t]){okk=false;break;} if(!(Z>>g[t]&1) && g2[t]!=g[t]){okk=false;break;} m|=1<<g2[t];}
              if(okk && !(m>>z&1)){found=true;break;} }
            if(!found) zfail++; }
        }
      }
      return;}
    for(int i=lo;i<S;i++){idx[pos]=i; rec(pos+1,i);} };
  rec(0,0);
  int no2=0,nochain=0; for(auto&kv:isoHas2) if(!kv.second) no2++; for(auto&kv:isoChain) if(!kv.second) nochain++;
  printf("n=%d star=%lld pairs=%lld P1Hamfail=%lld Gempty=%lld R1fail=%lld F2fail=%lld F4fail=%lld crit_labelled=%lld crit_iso=%zu iso_no2label=%d iso_nochain=%d Zinst=%lld Zfail=%lld\n",
    n,nstar,npairs,p1fail,gEmpty,r1fail,f2fail,f4fail,ncrit,critIso.size(),no2,nochain,zinst,zfail);
}
