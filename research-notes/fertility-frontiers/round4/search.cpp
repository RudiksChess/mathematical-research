// C++17. Finite image of the two cut-series recurrences.
// Each positive coefficient list is stored once. A mask bit counts singleton letters.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <cstdlib>
#include <string>
#include <utility>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Row=vector<int>;
using Table=unordered_map<Mask,Mask>;
constexpr Mask low=0xffffffffULL;
int cap,depth;
bool prime(int x){
    if(x<2)return false;
    for(int i=2;i*i<=x;i++)if(x%i==0)return false;
    return true;
}
struct Series {int v; Row a;};
vector<Series> pool{{0,{}}};
map<pair<int,Row>,int> ids;
int save(int v, Row a){
    if(a.empty())return 0; // first coefficient already too large
    auto res=ids.emplace(make_pair(v,a),int(pool.size()));
    if(res.second)pool.push_back({v,std::move(a)});
    return res.first->second;
}
int one(int x,int shift=1){
    auto &s=pool[x]; Row a;
    int total=0;
    for(int i=0;i<int(s.a.size());i++){
        total+=s.a[i];
        if(total>cap)break;
        if(i+s.v>=shift)a.push_back(total);
    }
    return save(max(s.v-shift,0),std::move(a));
}
int two(int x){
    auto &s=pool[x]; Row a; int sum=0,prev=0,extra=0;
    for(int i=0;i<int(s.a.size());i++){
        sum+=s.a[i];
        int j=i+s.v;
        if(j>=2){
            if(sum+extra>cap)break;
            a.push_back(sum+extra);
        }
        if(j>=2)extra+=prev;
        prev=sum;
    }
    return save(max(0,s.v-2),std::move(a));
}
Mask key(int a,int b){return (Mask(a)<<32)|b;}
Table products[2];
int times(int a,int b,bool z){
    if(a>b)swap(a,b);
    Mask k=key(a,b);
    auto &cache=products[z];
    auto it=cache.find(k);
    if(it!=cache.end())return int(it->second);
    auto &x=pool[a], &y=pool[b];
    int v=x.v+y.v+(z?0:1);
    Row r;
    for(int i=0;i<int(min(x.a.size(),y.a.size()));i++){
        int s=(z&&i>0)?r.back():0;
        for(int j=0;j<=i && s<=cap;j++)s+=x.a[j]*y.a[i-j];
        if(s>cap)break;
        r.push_back(s);
    }
    int id=save(v,std::move(r));
    cache.emplace(k,id);
    return id;
}
Mask matches(Mask a,Mask b){
    Mask out=0;
    for(;a;a&=a-1){
        int i=__builtin_ctzll(a);
        for(auto t=b;t;t&=t-1){
            int j=__builtin_ctzll(t);
            for(int s=abs(i-j);s<=i+j;s+=2)out|=Mask(1)<<s;
        }
    }
    return out;
}
int c(int id,int j){
    auto &s=pool[id];
    if(j<s.v)return 0;
    int sum=0;
    for(int i=0;i<=j-s.v;i++){
        if(i>=int(s.a.size()))return cap+1;
        sum+=s.a[i];
    }
    return min(cap+1,sum);
}
int second(int id){return pool[id].a.size()<2?cap+1:pool[id].a[1];}
bool useful(int h,int t){
    if(!h||!t||c(h,pool[h].v+1)>cap)return false;
    int x=pool[t].a[0];
    return x==1||prime(x)||x+second(t)<=cap;
}
struct Entry { int h,t,h0,h1,t0,t1,vh,vt; Mask mask; };
using Rows=vector<Entry>;
Rows rows(const Table &table){
    Rows out;
    for(auto p:table){
        int h=int(p.first>>32), t=int(p.first&low);
        out.push_back({h,t,pool[h].a[0],second(h),pool[t].a[0],second(t),pool[h].v,pool[t].v,p.second});
    }
    sort(out.begin(),out.end(),[](Entry a,Entry b){return a.h0<b.h0;});
    return out;
}
void mergeRows(Table &out,const Rows &left,const Rows &right,int tag,bool z,int slack){
    for(auto &a:left)for(auto &b:right){
        if((a.h0+a.h1)*b.h0>cap)break;
        if((a.h0+a.h1)*b.h0+a.h0*b.h1>cap)continue;
        if(a.vh+b.vh>slack || a.vt+b.vt>slack+int(z))continue;
        int t=a.t0*b.t0;
        if(t>cap)continue;
        if(a.t0>1 && b.t0>1 && t*(1+int(z))+a.t0*b.t1+a.t1*b.t0>cap)continue;
        int u=times(a.t,b.t,z);
        if(!u)continue;
        if(c(u,pool[u].v+1)>cap && t!=1 && !prime(t))continue;
        int h=times(a.h,b.h,false);
        if(!useful(h,u))throw logic_error("bad combination");
        out[key(h,u)]|=matches(a.mask,b.mask)<<tag;
    }
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    cap=stoi(argv[1]);depth=stoi(argv[2]);
    if(cap<2||cap>1000||depth<1||depth>60)return 2;
    int singleton=save(0,Row(cap,1));
    int pairID=one(singleton,0);
    vector<Rows> words(depth+1),head[2],right(depth+1);
    for(auto &v:head)v.resize(depth+1);
    for(int n=1;n<=depth;n++){
        // head[k] is a word ending at its maximum, with k=1 for a single maximum.
        Table pref,result;
        auto put=[](Table &q,int h,int t,Mask m){if(useful(h,t))q[key(h,t)]|=m;};
        if(n==1)put(pref,singleton,singleton,1);
        for(auto &a:words[n-1])put(pref,one(a.h),one(a.t),a.mask);
        head[1][n]=rows(pref);
        pref.clear();
        if(n==2)put(pref,pairID,pairID,1);
        if(n>=3)for(auto &a:words[n-2]){
            int b=one(a.t);
            if(b)put(pref,two(a.h),one(b,0),a.mask);
        }
        // A m B m with B nonempty. First combine the two sides excluding m.
        for(int i=1;i<=n-2;i++)mergeRows(pref,head[1][i],right[n-1-i],0,true,depth-n);
        head[0][n]=rows(pref);
        for(int tag=0;tag<2;tag++){
            for(auto &a:head[tag][n])if(max(a.vh,a.vt)<=depth-n+1)
                result[key(a.h,a.t)]|=a.mask<<tag;
            for(int i=1;i<n;i++)mergeRows(result,head[tag][i],words[n-i],tag,false,depth-n);
        }
        words[n]=rows(result);
        Table suffix;
        int mid=0,root=0;
        for(auto &a:words[n]){
            put(suffix,one(a.h),a.t,a.mask);
            int d=c(a.h,1),e=c(a.t,1),f=c(a.h,2);
            if(!a.vh && d==c(a.t,0) && d<=cap && prime(d)){
                ++mid; cout<<"MIDDLE "<<n<<" "<<d<<" "<<a.h0<<" "<<a.mask<<'\n';
            }
            if((a.mask&1)&&a.vh<=1&&e==f&&f<=cap&&prime(f)){
                ++root; cout<<"ROOT "<<n<<" "<<f<<" "<<a.h0<<" "<<a.mask<<'\n';
            }
        }
        right[n]=rows(suffix);
        cout<<n<<" "<<words[n].size()<<" "<<mid<<" "<<root<<endl;
    }
}
