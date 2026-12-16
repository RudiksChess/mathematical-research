/* Independent bounded-width implementation of inventory.md.
   Build with assertions and unsigned overflow sanitizer as in census.sh. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

using namespace std;
using U = unsigned __int128;
constexpr int inf=30000, cap=29;
using Matrix=array<int,4>;
const Matrix emptyM={-inf,-inf,-inf,-inf};
Matrix chain(const Matrix &a,const Matrix &b) {
    Matrix c;
    for(int i:{0,2}) for(int j:{0,1})
        c[i+j]=max(a[i]+b[j],a[i+1]+b[j+2]);
    return c;
}
Matrix best(Matrix a,const Matrix &b) {
    for(int i=0;i<4;i++) a[i]=max(a[i],b[i]);
    return a;
}
int first(const Matrix &m){return max(m[0],m[1]);}
int last(const Matrix &m){return max(m[2],m[3]);}
struct Data {
    Matrix b=emptyM, pair=emptyM;
    int e=inf,unique=inf,prefix=inf,open=inf;
    void merge(const Data &a) {
        b=best(b,a.b); pair=best(pair,a.pair);
        e=min(e,a.e); unique=min(unique,a.unique);
        prefix=min(prefix,a.prefix); open=min(open,a.open);
    }
};
struct Jet {
    U z[cap];
    U &operator[](int i){return z[i];}
    U operator[](int i) const{return z[i];}
    void lift(int n){
        U sum=0;
        for(int i=0;i<n-1;i++) z[i]=(sum+=z[i+1]);
    }
    void correction(int n){
        for(int i=n-1;i>=2;i--) z[i]=z[i]+z[i-2]-z[i-1];
        z[1]-=z[0];
    }
};
struct State {const U *coeff; int d; Data data;};
int N;
bool original;
int levels(int d){return 31-__builtin_clz(N/d);}
int width(int d){return 3+2*levels(d);}
using Row=map<vector<U>,Data>;
vector<Row> rows;
vector<vector<State>> groups;
long long edges=0, records=0;
void add(const Jet &p,int n,const Data &a){
    if(p[1]>U(N)) return;
    int d=int(p[1]), w=width(d);
    if(max(first(a.b),last(a.b)) < -levels(d))return;
    assert(w<=n && d>=2*p[0] && first(a.b)+a.e>=0);
    rows[d][vector<U>(p.z,p.z+w)].merge(a);
}
void output(int d){
    for(int i=2;i*i<=d;i++) if(d%i==0)return;
#ifdef PREFIX_CENSUS
    vector<int> least(d,d);
    for(auto const &[p,a]:rows[d]){
        int r=int(p[2]%d);
        if(first(a.b)>=0)least[r]=min(least[r],int(p[0]));
    }
    printf("%d,",d);
    bool space=false;
    for(int i=1;i<d;i++)if(least[i]<d){
        printf("%s%d:%d",space?" ":"",i,least[i]);
        space=true;
    }
#else
    vector<bool> low(d),high(d);
    for(auto const &[p,a]:rows[d]){
        int r=int(p[2]%d);
        if(a.e==0)low[r]=true;
        if(first(a.b)>=0)high[r]=true;
    }
    printf("%d",d);
    for(auto set:{&low,&high}){
        printf(",");
        bool space=false;
        for(int i=1;i<d;i++){
            assert(!low[i]||high[i]);
            if((*set)[i]){printf("%s%d",space?" ":"",i);space=true;}
        }
    }
#endif
    puts("");
}
void unary(const U *p,const Data &a,int n){
    Jet t;
    copy_n(p,n,t.z);
    t.lift(n);
    int i=1+first(a.b), j=original?1+last(a.b):i, e=max(0,a.e-1);
    add(t,n-1,{{-inf,min(0,i),(original ? min(1,i) : (i>=1?1:-inf)),min(0,j)},emptyM,e,e,a.e});
    t.correction(n-1);
    t.lift(n-1);
    add(t,n-2,{{min(0,i),-inf,min(0,original?j:i),-inf},emptyM,e});
}
void join(const U *p,const Data &a,const State &s,int d, int xy) {
    const auto &b=s.data;
    auto q=s.coeff;
    const int n=width(d-xy);
    const int opened=min({a.e+b.e+1,a.unique+b.prefix,b.unique+a.prefix});
    const int closed=max(0,opened-1);
    Matrix pair=best(chain(a.b,b.b),chain(b.b,a.b));
    int i=first(pair),j=last(pair);
    const bool binary=d<=N && max(i,j)>=-levels(d);
    const bool lift=d-xy<=N/2;
    bool triple=a.pair!=emptyM || b.pair!=emptyM;
    int h=-inf,k=-inf;
    if(triple){
        Matrix t=best(chain(a.pair,b.b),chain(b.pair,a.b));
        h=first(t)-1; k=last(t)-1;
        triple=max(h,k)>=-levels(d-xy);
    }
    if(!binary && !lift && !triple)return;
    Jet t;
    for(int l=0;l<n;l++){
        U v=0;
        for(int u=0;u<=l;u++) v+=p[u]*q[l-u];
        t[l]=v;
    }
    assert(t[1]==U(d));
    if(binary)add(t,n,{{-inf,i,-inf,j},pair,closed,closed,opened,opened});
    if(lift || triple)t.correction(n);
    if(triple)add(t,n,{{h,-inf,k,-inf},emptyM,min(a.open+b.e,b.open+a.e)});
    if(lift){
        t.lift(n);
        add(t,n-1,{{min(0,i),-inf,min(0,original?j:i),-inf},emptyM,closed});
    }
}
int main(int argc,char **argv){
    original=argc==3 && std::string(argv[2])=="--original";
    if((argc!=2 && !original) || (N=atoi(argv[1]))<2 || N>8192)return 2;
    rows.resize(N+1); groups.resize(N+1);
    Jet a,b;
    for(int i=0;i<cap;i++){a[i]=i+1;b[i]=(i+1)*(i+2)/2;}
    add(a,cap,{{-inf,0,-inf,0},emptyM,0,0});
    add(b,cap,{{0,-inf,0,-inf},emptyM,0});
#ifdef PREFIX_CENSUS
    puts("prime,residue:minimum_prefix_count");
#else
    puts("prime,attained,possible");
#endif
    for(int d=2;d<=N;d++){
        output(d);
        records+=rows[d].size();
        for(auto const &[v,xdata]:rows[d]){
            const U *p=v.data();
            int x=int(p[0]);
            if(2*d<=N)unary(p,xdata,width(d));
            groups[x].push_back({p,d,xdata});
            for(int y=1;y*d+x*y<=N;y++){
                for(auto const &other:groups[y]){
                    int D=y*d+x*other.d;
                    if(D-x*y>N)break;
                    edges++;
                    join(p,xdata,other,D,x*y);
                }
            }
        }
        if(d==N)fprintf(stderr,"%d: %lld records, %lld pairs\n",d,records,edges);
    }
}
