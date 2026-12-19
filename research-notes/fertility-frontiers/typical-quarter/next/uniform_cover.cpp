// Read the generated labels. Check every unit by incremental sieving.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Int = long long;
using Triple = array<int,3>;
struct Pattern {
    Triple q;
    array<vector<unsigned char>,3> allowed;
    long double cost;
};
int main() {
    vector<int> qs;
    vector<vector<int>> labels(1001);
    int q, count, nlabels = 0;
    while (cin >> q >> count) {
        assert(q>1 && q<=1000 && count>0 && labels[q].empty());
        qs.push_back(q);
        nlabels += count;
        for(int i=0;i<count;i++) {
            int d; cin >> d;
            assert(cin && d>0 && d<q && gcd(d,q)==1);
            labels[q].push_back(d);
        }
    }
    cout << qs.size() << " moduli, " << nlabels << " offsets\n";
    Int m = 1;
    vector<Int> live{0};
    for(int p : {27,25,7,11,13,17,19,23,29}) {
        assert(gcd(m,Int(p))==1);
        vector<Pattern> tests;
        for(int a:qs) if(m*p%a==0)
        for(int b:qs) if(a<b && m*p%b==0 && gcd(a,b)==1)
        for(int c:qs) if(b<c && m*p%c==0 && gcd(a*b,c)==1) {
            Int t = Int(a)*b*c;
            if(m%t==0) continue;
            assert(m*p%t==0);
            Pattern f;
            f.q = {a,b,c};
            f.cost = 1;
            for(int i=0;i<3;i++) {
                int u = f.q[i];
                f.allowed[i].assign(u,0);
                for(int d:labels[u]) f.allowed[i][(t/u)*d%u]=1;
                f.cost *= (long double)labels[u].size()/u;
            }
            tests.push_back(std::move(f));
        }
        // The estimate only orders the tests. All decisions are exact.
        sort(tests.begin(),tests.end(),[](const Pattern& a, const Pattern& b){
            return a.cost>b.cost;
        });
        vector<Int> next;
        for(Int x:live) for(Int y=x;y<m*p;y+=m) {
            if(gcd(y,Int(p))!=1) continue;
            bool ok=false;
            for(const auto& f:tests)
                if(f.allowed[0][y%f.q[0]] && f.allowed[1][y%f.q[1]]
                                          && f.allowed[2][y%f.q[2]]) {
                    ok=true;
                    break;
                }
            if(!ok) next.push_back(y);
        }
        m*=p;
        live.swap(next);
        cout << m << " " << tests.size() << " " << live.size() << endl;
    }
    return live.empty()?0:1;
}
