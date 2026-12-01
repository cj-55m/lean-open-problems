#include <vector>
#include <cstdio>
#include <algorithm>
using namespace std;
int n,k,rows[12],par[12],deg[12];vector<int> ints;long tested,good,ends;
int root(int a){while(par[a]!=a)a=par[a];return a;}
bool solve(int i,int v){if(i==k)return true;for(int a=0;a<n;a++)if((rows[i]>>a&1)&&deg[a]<(a==v?1:2))for(int b=a+1;b<n;b++)if((rows[i]>>b&1)&&deg[b]<(b==v?1:2)){int x=root(a),y=root(b);if(x==y)continue;par[x]=y;deg[a]++;deg[b]++;if(solve(i+1,v))return true;deg[a]--;deg[b]--;par[x]=x;}return false;}
void gen(int i,int start){if(i<k){for(int j=start;j<(int)ints.size();j++){rows[i]=ints[j];gen(i+1,j);}return;}tested++;for(int s=0;s<(1<<n);s++){int c=0;for(int j=0;j<k;j++)c+=__builtin_popcount(rows[j]&~s)<=1;if(c>__builtin_popcount((unsigned)s))return;}good++;for(int v=0;v<n;v++){for(int a=0;a<n;a++)par[a]=a,deg[a]=0;if(!solve(0,v)){puts("FAIL");exit(1);}ends++;}}
int main(){for(n=2;n<=7;n++){ints.clear();for(int l=0;l<n;l++){int arc=1<<l;for(int len=2;len<n;len++){arc|=1<<((l+len-1)%n);ints.push_back(arc);}} ints.push_back((1<<n)-1);for(k=0;k<n;k++)gen(0,0);printf("n<=%d families=%ld HP=%ld endpoints=%ld\n",n,tested,good,ends);}}
