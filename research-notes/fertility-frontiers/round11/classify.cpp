// Classify all coprime path collisions. Recurrence from round10/growth.cpp.
// clang++ -std=c++17 -O3 -fsanitize=unsigned-integer-overflow -fno-sanitize-recover=all classify.cpp -o classify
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
struct Record {
    unsigned residue, b;
    unsigned long long numerator;
    bool operator<(const Record& w)const{return residue<w.residue;}
};
vector<vector<Record>> buckets(N+1);
LL paths[N+1];
int length(int h){ return 2+32-__builtin_clz(N/h); }
void power(Jet &p,int s,int n){
    p[0]=1;
    for(int i=1;i<n;i++) p[i]=p[i-1]*(s+i-1)/i;
}
void lift(const Jet &f,int n,int mode,int parent=1){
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
    if(gcd(b,u)==1) {
        U num=2*parent*g[1]-U(b)*(b+3*parent);
        assert(num <= U(4)*N*N);
        buckets[b].push_back({unsigned(u),unsigned(parent),(unsigned long long)num});
    }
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
        if(s!=1)lift(t,m,0,b);
        if(s>=1)lift(t,m,1,b);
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
    LL T=0,D=0,C=0,persistent=0,same=0,initial=0,peak=0,unit=0,unitC=0,unitP=0;
    puts("y,units,records,pairs,persistent,same_parent_count_persistent,initial_persistent,max_bucket,unit_parent_paths,unit_parent_pairs,unit_parent_persistent");
    for(unsigned a=2;a<=N;a++){
        auto& v=buckets[a];
        sort(v.begin(),v.end());
        T+=v.size();
        for(size_t i=0,j;i<v.size();i=j){
            j=i+1;while(j<v.size() && v[j].residue==v[i].residue)j++;
            D++;
            peak=max(peak,LL(j-i));
            for(auto q=i;q<j;q++){
                auto x=v[q];
                bool eligible=(gcd(x.b,a)==1);
                unit+=eligible;
                for(auto r=q+1;r<j;r++){
                    auto y=v[r];
                    bool both=eligible&&gcd(y.b,a)==1;
                    C++; unitC+=both;
                    auto l=U(y.b)*x.numerator, m=U(x.b)*y.numerator;
                    assert((l>m?l-m:m-l)%(U(a)*gcd(x.b,y.b))==0);
                    if(l==m){
                        persistent++;same+=(x.b==y.b);
                        initial+=(x.b==1 || y.b==1);
                        unitP+=both;
                        assert(!both || x.b==y.b);
                    }
                }
            }
        }
        if(a>=32 && !(a&(a-1)))
            printf("%u,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",a,T,D,C,persistent,same,initial,peak,unit,unitC,unitP);
    }
}
