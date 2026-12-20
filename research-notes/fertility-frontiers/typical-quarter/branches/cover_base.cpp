#include <cassert>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
#include <algorithm>
using namespace std;
using I=long long;
using Mask=unsigned;
int Q;
I P;
vector<int> h;
vector<vector<int>> D;
vector<Mask> good;
int tries=0;
Mask all;
struct Choice{I mod; vector<pair<I,Mask>> vals;};
void fillclasses(const vector<Choice>& tests,int i,I x,I stride,Mask allowed){
    if(i<0){
        for(;x<P;x+=stride) good[x]|=allowed;
        return;
    }
    const auto &t=tests[i];
    I inv=1;
    while(t.mod>1 && (stride*inv)%t.mod!=1)++inv;
    for(auto [c,mask]:t.vals){
        I y=(((c-x)*inv)%t.mod+t.mod)%t.mod;
        fillclasses(tests,i-1,x+y*stride,stride*t.mod,allowed&mask);
    }
}
void cover(I A,vector<int> const& idx){
    vector<Choice> tests;
    ++tries;
    for(int i:idx){
        I R=gcd(P,I(h[i]));
        Choice t{R,{}};
        for(int d:D[i]){
            I v=(A/h[i])*d;
            t.vals.emplace_back(v%R,h[i]%Q==0?1u<<(v%Q):all);
        }
        tests.push_back(t);
    }
    fillclasses(tests,tests.size()-1,0,1,all);
}
void walk(I A,vector<int> &idx,int from){
    if(idx.size()==5){cover(A,idx);return;}
    for(int i=from;i<(int)h.size();++i)if(gcd(A,I(h[i]))==1){
        idx.push_back(i);
        walk(A*h[i],idx,i+1);
        idx.pop_back();
    }
}
int main(){
  P=334639305; Q=29;
  all=(1u<<Q)-2;
  good.resize(P);
  string row;
  while(getline(cin,row)){
    istringstream in(row);
    int a,d;in>>a;
    if((2*P*Q)%a)continue;
    h.push_back(a);D.emplace_back();
    while(in>>d){
        assert(gcd(a,d)==1);
        D.back().push_back(d);
    }
  }
  vector<int> idx;
  walk(1,idx,0);
  I live=0,tot=0;
  for(I i=0;i<P;i++)if(gcd(P,i)==1){
      live+=__builtin_popcount(all ^ good[i]);
      tot+=Q-1;
  }
  assert(live==2650327 && tot==3065610240LL);
  cout<<P<<" x "<<Q<<" labels "<<h.size()<<" tuples "<<tries<<" left "<<live<<" of "<<tot<<endl;
}
