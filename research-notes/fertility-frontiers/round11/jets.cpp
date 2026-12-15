// Search for equal normalized order-two jets among coprime paths.
// clang++ -std=c++17 -O3 -fsanitize=unsigned-integer-overflow -fno-sanitize-recover=all jets.cpp -o jets
#include <algorithm>
#include <map>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using U=unsigned __int128;
using LL=long long;
constexpr int N=524288;
using Jet=array<U,25>;
vector<vector<unsigned>> buckets(N+1);
bool replay=false;
using Path=vector<pair<int,int>>;
Path path;
map<pair<unsigned,unsigned>,map<U,Path>> targets;
LL pairsByH[N+1], equalByH[N+1], unitByH[N+1], visits[N+1];
void show(const Path& p) {
    for(auto [s,d]:p) printf(" (%d,%d)",s,d);
    puts("");
}
int length(int h){ return 3+32-__builtin_clz(N/h); }
void power(Jet &p,int s,int n){
    p[0]=1;
    for(int i=1;i<n;i++) p[i]=p[i-1]*(s+i-1)/i;
}
void lift(const Jet &f,int n,int mode,int shift){
    if(replay)path.emplace_back(shift,mode);
    Jet g;
    U sum=0,aux=0,corr=0;
    for(int i=0;i<n-1;i++){
        sum+=f[i+1];
        if(mode&&i){aux+=f[i-1];corr+=aux;}
        g[i]=sum+corr;
    }
    assert(g[0]>=2 && g[0]<=N && g[1]>=2*g[0]);
    int b=g[0],u=g[1]%b;
    if(!replay){
        visits[b]++;
        if(gcd(b,u)==1)buckets[b].push_back(u);
    }else{
        auto& v=buckets[b];
        if(binary_search(v.begin(),v.end(),u)){
            U numerator=2*g[0]*g[2]-g[1]*(g[1]+g[0]);
            auto& m=targets[{b,u}];
            auto it=m.emplace(numerator,path);
            if(!it.second){
                printf("Equal jets H=%d DmodH=%d in (s,d) notation\n",b,u);
                show(it.first->second);
                show(path);
                equalByH[b]++;
            }
        }
        path.pop_back();
    }
    if(g[1]>N)return;
    if(replay)path.emplace_back(shift,mode);
    for(int s=0,a=g[1];a<=N;s++,a+=b){
        int m=length(a);
        assert(m<=n-1);
        Jet z,t;
        power(z,s,m);
        for(int j=0;j<m;j++){
            t[j]=0;
            for(int k=0;k<=j;k++)t[j]+=z[k]*g[j-k];
        }
        if(s!=1)lift(t,m,0,s);
        if(s>=1)lift(t,m,1,s);
    }
    if(replay)path.pop_back();
}
void enumerate(){
    for(int k=2;k<=N;k++){
        Jet f;
        int n=length(k);
        power(f,k,n);
        lift(f,n,0,k);
        if(k>=3)lift(f,n,1,k);
    }
}
int main(){
    enumerate();
    for(int b=2;b<=N;b++){
        auto& v=buckets[b];
        unitByH[b]=v.size();
        sort(v.begin(),v.end());
        vector<unsigned> matches;
        for(size_t i=0,j;i<v.size();i=j){
            j=i+1;while(j<v.size() && v[j]==v[i])j++;
            LL count=j-i;
            if(count>1){
                pairsByH[b]+=count*(count-1)/2;
                matches.push_back(v[i]);
            }
        }
        v.swap(matches);
    }
    replay=true;
    enumerate();
    puts("cutoff paths unit_paths pairs extra_paths_with_equal_order_two_jet");
    LL pairs=0,extra=0,paths=0,units=0;
    for(int b=2;b<=N;b++){
        pairs+=pairsByH[b];
        paths+=visits[b];
        units+=unitByH[b];
        extra+=equalByH[b];
        if(b>=32 && !(b&(b-1)))printf("%d %lld %lld %lld %lld\n",b,paths,units,pairs,extra);
    }
}
