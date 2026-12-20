// Supplement an odd-donor cover using even composites and sets of five odd donors.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
#include <fstream>
using namespace std;
using Z=int64_t;
using Mask=uint64_t;
Z P=9704539845;
int aux;
vector<int> h;
vector<vector<int>> labels;
struct Pattern{
    array<int,5> mod;
    array<int,5> start;
};
vector<unsigned char> tests;
vector<Mask> lifts;
vector<Pattern> patterns;
void append(Z A,vector<int> ids){
    if(A%aux)return;
    if(aux==1 && h[ids.front()]==2)return;
    sort(ids.begin(),ids.end(),[](int i,int j){
        if(aux!=1 && h[i]%aux==0)return false;
        if(aux!=1 && h[j]%aux==0)return true;
        return labels[i].size()*h[j]<labels[j].size()*h[i];
    });
    Pattern t;
    for(int j=0;j<5;j++){
        int i=ids[j];
        int m=gcd(Z(h[i]),P);
        t.mod[j]=m;
        if(j<4){
            t.start[j]=tests.size();
            tests.resize(tests.size()+m);
            for(int d:labels[i]) tests[t.start[j]+d*(A/h[i])%m]=1;
        }else{
            t.start[j]=lifts.size();
            lifts.resize(lifts.size()+m);
            for(int d:labels[i]) {
                Z r=d*(A/h[i]);
                lifts[t.start[j]+r%m] |= aux==1?1ULL:1ULL<<(r%aux);
            }
        }
    }
    patterns.push_back(t);
}
void enumerate(Z A,vector<int>& ids,int from){
    if(ids.size()==5){append(A,ids);return;}
    for(int i=from;i<int(h.size());i++)if(2*P*aux%h[i]==0 && gcd(A,Z(h[i]))==1){
        ids.push_back(i);enumerate(A*h[i],ids,i+1);ids.pop_back();
    }
}
int main(int argc,char**argv){
    assert(argc==2);
    string line;
    while(getline(cin,line)){
        istringstream it(line);int a,d;
        it>>a;
        assert(1<a && a<=1000 && (h.empty() || h.back()<a));
        h.push_back(a);labels.emplace_back();
        while(it>>d){
            assert(gcd(a,d)==1);
            labels.back().push_back(d);
        }
    }
    ifstream in(argv[1]);Z x;vector<Z> live;
    while(in>>x)live.push_back(x);
    assert(live.size()==97839);
    cout<<"Start "<<live.size()<<endl;
    for(auto [k,p] : vector<pair<int,int>>{{1,1},{1,31},{3,1},{1,31},{5,1}}){
        if(k>1){
            vector<Z> extended;
            for(Z y:live)for(int j=0;j<k;j++)extended.push_back(y+P*j);
            live.swap(extended);
            P*=k;
        }
        aux=p;tests.clear();lifts.clear();patterns.clear();
        vector<int> ids;
        enumerate(1,ids,0);
        vector<Z> next;
        Mask full=p==1?1ULL:((1ULL<<p)-2);
        for(auto x:live){
            Mask seen=0;
            int r[1001];
            for(int i=1;i<=1000;i++)if(P%i==0)r[i]=x%i;
            for(const auto&t:patterns){
                if(!tests[t.start[0]+r[t.mod[0]]])continue;
                if(!tests[t.start[1]+r[t.mod[1]]])continue;
                if(!tests[t.start[2]+r[t.mod[2]]])continue;
                if(!tests[t.start[3]+r[t.mod[3]]])continue;
                seen|=lifts[t.start[4]+r[t.mod[4]]];
                if(seen==full)break;
            }
            if(seen!=full)next.push_back(x);
        }
        live.swap(next);
        cout<<"base "<<P<<" auxiliary "<<p<<" patterns "<<patterns.size()<<" left "<<live.size()<<endl;
        if(live.empty())break;
    }
    assert(live.empty());
}
