/* Enumerate unordered multisets of nonconstant spare atoms.
   Each compressed full region has an arbitrary tight padding z^s and
   j ternary joins. See structure.md and experiments.md. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <set>
#include <vector>

using namespace std;
using Z = unsigned __int128;
using Series = vector<Z>;
struct Atom {
    Series series;
    int deficit, single, donor;
    bool operator<(const Atom &o) const {
        if(series!=o.series) return series<o.series;
        return array<int,3>{deficit,single,donor} <
               array<int,3>{o.deficit,o.single,o.donor};
    }
};
int N;
long long products=0, evaluations=0;
vector<set<Atom>> future;
vector<const Atom*> ready;
#ifdef PREFIX_CENSUS
// Zero marks absence. At a hit H <= D/2, so 16 bits suffice through 65536.
vector<vector<uint16_t>> residues;
#else
vector<vector<bool>> residues;
#endif
vector<bool> prime;

int levels(int d){assert(d>0 && d<=N); return 31-__builtin_clz(N/d);}
int length(int d){return 3+2*levels(d);}
Series multiply(const Series& a,const Series& b,int n){
    assert(n<=int(min(a.size(),b.size())));
    Series result(n);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)result[i]+=a[j]*b[i-j];
    return result;
}
Series lift(const Series& a){
    Series q(a.size()-1);
    Z sum=0;
    for(size_t i=1;i<a.size();i++)q[i-1]=(sum+=a[i]);
    return q;
}
void correct(Series& a){
    for(int i=int(a.size())-1;i>=1;i--)
        a[i]=a[i]+(i>=2?a[i-2]:0)-a[i-1];
}
void emit(Series a,int d,int defect,int unique){
    if(a[1]>Z(N))return;
    int h=int(a[1]);
    assert(h>=2*a[0] && h>=2*d && int(a.size())>=length(h));
    if(defect>levels(h)+1)return;
    a.resize(length(h));
    future[h].insert({std::move(a),max(0,defect-1),unique,unique && !defect});
}
void region(const Series &a,int m,int debt,int singles,int donors){
    ++products;
    const int D0=int(a[1]), H=int(a[0]);
    // s = 2*(number of singleton leaves) + 3*(number of doubled leaves).
    for(int s=0;3LL*D0+3LL*H*s<=4LL*N;s++){
        if(s==1)continue;
        // Replacing two double leaves by three singles preserves s.
        int singlesAdded=(s-3*(s%2))/2;
        int d=m+singlesAdded+s%2, r=singles+singlesAdded;
        for(int j=0;2*j<d && j<=donors+levels(1)+1;j++){
            const int D=D0+H*(s-j);
            if(D>N)continue;
            assert(D>=2*H);
            int deg=length(D);
            assert(int(a.size())>=deg);
            const int slack=levels(D);
            if(debt+j>donors+slack+1)continue;
            // Compute [u²] of a z^s (1-u+u²)^j before any long convolution.
            const Z intermediate=a[2]+a[1]*s+a[0]*Z(s)*(s+1)/2;
            const Z second=intermediate+a[0]*Z(j)*(j+1)/2-Z(j)*(a[1]+a[0]*s);
            if(second>Z(N) && !prime[D]) continue;
            Series p;
            for(int roots=1;roots<=2;roots++){
                int b=d-2*j-roots;
                if(b<0)continue;
                int wins=min(donors,(r+b)/2);
                if(wins>0 && d-wins==1 && r==wins)--wins;
                int cost=max(0,debt+roots-1+j-wins);
                if(cost>slack+1)continue;
                const bool hit=roots==1 && !cost && prime[D];
                if(hit && second%D){
                    int x=int(second%D);
#ifdef PREFIX_CENSUS
                    auto &best=residues[D][x];
                    if(best==0 || H<best)best=uint16_t(H);
#else
                    residues[D][x]=true;
#endif
                }
                if(2*D>N || second>Z(N))continue;
                if(p.empty()){
                    ++evaluations;
                    Series z(deg,1);
                    for(int k=1;k<deg;k++)z[k]=z[k-1]*(s+k-1)/k;
                    p=multiply(a,z,deg);
                    for(int k=0;k<j;k++)correct(p);
                    assert(p[1]==Z(D) && p[2]==second);
                }
                if(roots==1){
                    auto q=lift(p);
                    emit(q,D,cost,1);
                    correct(q);
                    emit(lift(q),D,cost,0);
                } else {
                    auto q=p;
                    correct(q);
                    emit(lift(q),D,cost,0);
                }
            }
        }
    }
}
// Start with a largest atom and allow only nonincreasing subsequent indices.
void visit(const Series &a,int m,int debt,int singles,int donors,int last) {
    region(a,m,debt,singles,donors);
    if(6*a[1]>4*Z(N))return;
    for(int i=0;i<=last;i++){
        const auto &atom=*ready[i];
        auto &p=atom.series;
        if(3*(a[0]*p[1]+2*a[1])>4*Z(N))break;
        if(3*(a[0]*p[1]+a[1]*p[0])>4*Z(N))continue;
        auto next=multiply(a,p,int(a.size()));
        visit(next,m+1,debt+atom.deficit,singles+atom.single,donors+atom.donor,i);
    }
}
int main(int argc,char **argv){
    if(argc!=2 || (N=atoi(argv[1]))<2 || N>131072)return 2;
#ifdef PREFIX_CENSUS
    if(N>65536)return 2;
#endif
    future.resize(N+1);
    residues.resize(N+1);
    prime.assign(N+1,true);
    prime[0]=prime[1]=false;
    for(int p=2;p*p<=N;p++)if(prime[p])
        for(int j=p*p;j<=N;j+=p)prime[j]=false;
    for(int p=2;p<=N;p++)if(prime[p])residues[p].resize(p);
    Series unit(length(1));
    unit[0]=1;
    region(unit,0,0,0,0);
    for(int h=2;h<=N;h++){
        if(h%16384==0)fprintf(stderr,"score %d, %zu atoms so far\n",h,ready.size());
        for(const auto &a:future[h]){
            if(h<=N/2) ready.push_back(&a);
            visit(a.series,1,a.deficit,a.single,a.donor,int(ready.size())-1);
        }
        if(h>N/2) future[h].clear();
    }
    fprintf(stderr,"%zu retained atoms, %lld products, %lld evaluations\n",
            ready.size(),products,evaluations);
#ifdef PREFIX_CENSUS
    puts("prime,residue:minimum_prefix_count");
#else
    puts("prime,attained");
#endif
    for(int p=2;p<=N;p++)if(prime[p]){
        printf("%d,",p);
        bool space=false;
        for(int x=1;x<p;x++)if(residues[p][x]){
            printf("%s%d",space?" ":"",x);
#ifdef PREFIX_CENSUS
            printf(":%d",int(residues[p][x]));
#endif
            space=true;
        }
        puts("");
    }
}
