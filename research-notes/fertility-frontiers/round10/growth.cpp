// Replicate round10/residues.py with path multiplicities.
// clang++ -std=c++17 -O3 -fsanitize=unsigned-integer-overflow -fno-sanitize-recover=all growth.cpp -o growth
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using U=unsigned __int128;
using LL=long long;
constexpr int N=131072;
using Jet=array<U,25>;
vector<vector<unsigned>> buckets(N+1);
LL paths[N+1];
int length(int h){ return 2+32-__builtin_clz(N/h); }
void power(Jet &p,int s,int n){
    p[0]=1;
    for(int i=1;i<n;i++) p[i]=p[i-1]*(s+i-1)/i;
}
void lift(const Jet &f,int n,int mode){
    Jet g;
    U sum=0,aux=0,corr=0;
    for(int i=0;i<n-1;i++){
        sum+=f[i+1];
        if(mode&&i){aux+=f[i-1];corr+=aux;}
        g[i]=sum+corr;
    }
    assert(g[0]>=2 && g[0]<=N && g[1]>=2*g[0]);
    int b=g[0],u=g[1]%b;
    paths[b]++;
    if(gcd(b,u)==1) buckets[b].push_back(2*u+mode);
    if(g[1]>N)return;
    for(int s=0,a=g[1];a<=N;s++,a+=b){
        int m=length(a);
        assert(m<=n-1);
        Jet z,t;
        power(z,s,m);
        for(int j=0;j<m;j++){
            t[j]=0;
            for(int k=0;k<=j;k++)t[j]+=z[k]*g[j-k];
        }
        if(s!=1)lift(t,m,0);
        if(s>=1)lift(t,m,1);
    }
}
int main(){
    for(int k=2;k<=N;k++){
        Jet f;
        int n=length(k);
        power(f,k,n);
        lift(f,n,0);
        if(k>=3)lift(f,n,1);
    }
    LL P=0,T=0,D=0,S=0,A=0,peak=0,prmax=0;
    double W=0,Wpr=0;
    puts("y,paths,unit_paths,records,sum_squares,peak,W,prime_records,W_pr,prime_max");
    for(int b=2;b<=N;b++){
        auto& v=buckets[b];
        sort(v.begin(),v.end());
        P+=paths[b]; T+=v.size();
        bool prime=true;
        for(int l=2;l*l<=b;l++)if(b%l==0){prime=false;break;}
        LL local=0,possible=0;
        for(size_t i=0,j;i<v.size();i=j){
            j=i+1;while(j<v.size() && v[j]/2==v[i]/2)j++;
            LL count=j-i;
            S+=count*count;peak=max(peak,count);
            local++;
            if(prime && v[i]%2==0)possible++;
        }
        D+=local;A+=possible;prmax=max(prmax,possible);
        W+=double(local)/b;Wpr+=double(possible)/b;
        if(b>=32 && !(b&(b-1)))
          printf("%d,%lld,%lld,%lld,%lld,%lld,%.10f,%lld,%.10f,%lld\n",b,P,T,D,S,peak,W,A,Wpr,prmax);
    }
}
