// For each quadruple enumerate its CRT cylinder in the reduced unit product.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error This certificate requires assertions.
#endif
using namespace std;
using Integer = int64_t;
using Mask = uint32_t;
using Index = uint32_t;
const vector<int> powers{9,5,7,11,13,17,19,23,29};
vector<Integer> place;
vector<vector<int>> rankUnit, units;
map<int,vector<int>> labels;
Integer P=1,phi=1;
vector<Mask> table;
using Option = pair<Index,Mask>;
Integer countPatterns=0;
void mark(array<int,4> a,Integer A) {
    ++countPatterns;
    vector<vector<Option>> choices;
    for(int h:a){
        vector<Option> opt;
        for(Integer d:labels[h]){
            Integer y=(A/h)*d;
            vector<Option> curr{{0,0}};
            for(size_t i=0;i<powers.size();++i){
                int p=powers[i],g=gcd(p,h);
                if(g==1)continue;
                vector<Option> next;
                for(int x=y%g;x<p;x+=g){
                    assert(rankUnit[i][x]>=0);
                    int t=rankUnit[i][x];
                    for(auto [o,m]:curr){
                        if(i+1==powers.size())next.emplace_back(o,1u<<t);
                        else next.emplace_back(o+place[i]*t,m);
                    }
                }
                curr.swap(next);
            }
            opt.insert(opt.end(),curr.begin(),curr.end());
        }
        sort(opt.begin(),opt.end());
        vector<Option> reduced;
        for(auto [o,m]:opt){
            if(!reduced.empty()&&reduced.back().first==o)reduced.back().second|=m;
            else reduced.emplace_back(o,m);
        }
        choices.push_back(std::move(reduced));
    }
    for(size_t i=0;i<powers.size();++i)if(gcd(A,Integer(powers[i]))==1){
        vector<Option> opt;
        if(i+1==powers.size())opt.emplace_back(0,(1u<<units[i].size())-1);
        else for(size_t t=0;t<units[i].size();++t)opt.emplace_back(place[i]*t,0);
        choices.push_back(std::move(opt));
    }
    // Put small strides in the inner loops. Coalesce options to four lists.
    sort(choices.begin(),choices.end(),[](const auto &x,const auto &y){return x.back().first>y.back().first;});
    while(choices.size()>4){
        size_t i=0;
        for(size_t j=1;j+1<choices.size();++j)
            if(choices[j].size()*choices[j+1].size()<choices[i].size()*choices[i+1].size())i=j;
        vector<Option> c;
        for(auto [x,b]:choices[i])for(auto [y,d]:choices[i+1])c.emplace_back(x+y,b|d);
        sort(c.begin(),c.end());
        choices[i]=std::move(c);
        choices.erase(choices.begin()+i+1);
    }
    for(auto [i,x]:choices[0])for(auto [j,y]:choices[1])for(auto [k,z]:choices[2]){
        auto ptr=table.data()+i+j+k;
        Mask mask=x|y|z;
        for(auto [l,b]:choices[3])ptr[l]|=mask|b;
    }
}

using Mod=uint16_t;
struct Query {
    Mod c,e;
    int allowC,allowP;
};
struct Group {
    Mod b;
    int start;
};
// For d = p*e, a query tests c and maps r mod e to a set of residues mod p.
// The first two factors a,b index the sparse query lists.
struct Scan {
    int p;
    vector<int> allowC;
    vector<uint64_t> allowP;
    vector<vector<vector<Group>>> groups;
    vector<int> as;
    vector<Query> queries;
    vector<int> indices;
    vector<Mod> h;
    Scan(int prime):p(prime),groups(1001){
        vector<int> qs;
        for(auto &entry:labels)if(P%entry.first==0)qs.push_back(entry.first);
        map<int,map<int,vector<array<int,4>>>> data;
        for(int a:qs)
        for(int b:qs)if(a<b&&gcd(a,b)==1)
        for(int c:qs)if(c>b&&gcd(a*b,c)==1)
        for(int e=1;p*e<=1000;++e)
        if(P%e==0&&gcd(a*b*c,e)==1&&labels.count(p*e))data[a][b].push_back({a,b,c,p*e});
        vector<bool> needed(1001);
        for(auto &[a,pairs]:data){
            as.push_back(a);
            groups[a].resize(a);
            for(auto &[b,list]:pairs){
                vector<vector<vector<int>>> ids(a,vector<vector<int>>(b));
                for(auto [A,B,c,d]:list){
                    assert(A==a && B==b);
                    int e=d/p;
                    needed[a]=needed[b]=needed[c]=needed[e]=true;
                    Query q{Mod(c),Mod(e),int(allowC.size()),int(allowP.size())};
                    allowC.resize(allowC.size()+c);
                    for(Integer l:labels[c])allowC[q.allowC+(l*a*b*d)%c]=1;
                    allowP.resize(allowP.size()+e);
                    for(Integer l:labels[d]){
                        Integer u=l*a*b*c;
                        allowP[q.allowP+u%e]|=uint64_t(1)<<(u%p);
                    }
                    for(Integer x:labels[a])for(Integer y:labels[b])
                        ids[(x*b*c*d)%a][(y*a*c*d)%b].push_back(queries.size());
                    queries.push_back(q);
                }
                for(int i=0;i<a;i++){
                    bool any=false;for(auto &r:ids[i])any|=!r.empty();if(!any)continue;
                    int start=indices.size();groups[a][i].push_back({Mod(b),start});
                    indices.resize(start+b);
                    for(int j=0;j<b;j++){
                        auto &r=ids[i][j];if(r.empty())continue;
                        indices[start+j]=indices.size();
                        indices.push_back(r.size());indices.insert(indices.end(),r.begin(),r.end());
                    }
                }
            }
        }
        for(int q=1;q<=1000;++q)if(needed[q])h.push_back(q);
        assert(indices.size()<100000000 && allowC.size()<100000000 && allowP.size()<100000000);
    }
    bool covers(Integer r)const{
        uint64_t mask=0,target=(uint64_t(1)<<p)-2;
        int res[1001];for(int a:h)res[a]=r%a;
        for(int a:as){
            for(auto [b,start]:groups[a][res[a]]){
                int offset=indices[start+res[b]];
                if(!offset)continue;
                int n=indices[offset];
                for(int i=1;i<=n;++i){
                    auto q=queries[indices[offset+i]];
                    if(allowC[q.allowC+res[q.c]])mask|=allowP[q.allowP+res[q.e]];
                }
            }
            if(mask==target)return true;
        }
        return mask==target;
    }
};

int main(){
    int q,n;
    while(cin>>q>>n){
        assert(q>1&&q<=1000&&n>0&&labels[q].empty());
        while(n--){int d;cin>>d;assert(cin&&d>0&&d<q&&gcd(d,q)==1);labels[q].push_back(d);}
    }
    for(int p:powers){
        assert(gcd(P,Integer(p))==1);
        P*=p;
        place.push_back(phi);
        rankUnit.emplace_back(p,-1);
        units.emplace_back();
        for(int x=0;x<p;++x)if(gcd(x,p)==1){
            rankUnit.back()[x]=units.back().size();
            units.back().push_back(x);
        }
        phi*=units.back().size();
    }
    assert(place.back()<(Integer(1)<<32)&&units.back().size()<32);
    table.resize(place.back());
    vector<int> qs;
    for(auto &e:labels)if(P%e.first==0)qs.push_back(e.first);
    for(int a:qs)
    for(int b:qs)if(b>a && gcd(a,b)==1)
    for(int c:qs)if(c>b && gcd(a*b,c)==1)
    for(int d:qs)if(d>c && gcd(a*b*c,d)==1)
        mark({a,b,c,d},Integer(a)*b*c*d);
    vector<Integer> live;Integer hit=0,miss=-1;
    for(size_t i=0;i<table.size();++i){
        int cnt=__builtin_popcount(table[i]);
        hit+=cnt;
        for(auto mask=~table[i]&((1u<<units.back().size())-1);mask;mask&=mask-1){
            miss=0;
            int t=__builtin_ctz(mask);
            for(size_t j=0;j<powers.size();++j){
                int p=powers[j],u=units[j][j+1==powers.size()?t:i/place[j]%units[j].size()];
                for(Integer k=0;k<p;++k)if((k*(P/p))%p==u)miss=(miss+k*(P/p))%P;
            }
            live.push_back(miss);
        }
    }
    table.clear();table.shrink_to_fit();
    cout<<"period "<<P<<" units "<<phi<<" moduli "<<qs.size()<<" quadruples "<<countPatterns<<"\n";
    cout<<"covered "<<hit<<" uncovered "<<phi-hit<<" first missed unit "<<live.at(0)<<"\n";

    assert(Integer(live.size())==phi-hit);
    for(int p:{31,37,41,43,47}){
        Scan test(p);size_t j=0;
        for(Integer x:live){
            if(!test.covers(x))live[j++]=x;
        }
        live.resize(j);
        cout<<"auxiliary "<<p<<" quadruples "<<test.queries.size()<<" remain "<<j<<endl;
        if(j==0)break;
    }
    assert(live.empty());
}
