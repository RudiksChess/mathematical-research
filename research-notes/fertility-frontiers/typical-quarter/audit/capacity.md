# A restriction beyond the square root for the typical quarter

**Rudik Rompich · third round, proof draft**

For $V=Yv$ in the [definition of a prime offset](../transfer.md), call $b=H(Y)$ the prefix count. It is the modulus in the last prime placement step. Let $U_{\le B}(y)$ count with weight $1/p$ only those pairs $(p,a)$ with $p\le y$ that admit **some** witness of prefix count at most $B$. We obtain
$$
 \boxed{U_{\le B}(y)\ll (1+\log y) B^{7/4-\eta}}\qquad (1\le B\le y). \tag{1}
$$
Here $\eta>0$ is absolute. There is no branching restriction. In particular $B=\sqrt y$ costs at most $O(y^{7/8}\log y)$. For each fixed $0<\beta\le4/7$, witnesses with $b\le p^\beta$ have a power saving. This is a necessary condition on a family supplying exponent one. It is not a lower bound on the prefix count of every individual witness.

The [refined estimate](sharp.md) strengthens the threshold to $3/5$. The proof uses the local hare identities, the interval inequality for tortoise lifts and an integer certificate. It is independent of the entropy argument and the prime distribution theorem.

## 1. A uniform estimate on all spare codes

Use the [compressed code](../upper-new.md#1-encoding-a-spare-vertex) at every spare vertex without any small/large cutoff. Descend to its $d$ nearest spare children, retaining a multiset. The input has the form $z^n C^j\prod_i G_i$, with $n=0$ or $n\ge2$, $d+\lfloor n/2\rfloor\ge1$, and $2j\le d+\lfloor n/2\rfloor$. Here $z=(1-u)^{-1}$ and $C=1-u+u^2$. The modes are one lift $L$ or the two lifts $L(C L(\cdot))$, where $L(P)=z(P-P(0))/u$. At equality only the first is possible. Omit the second when $d=0,n=2$ because $L(C L(z^2))=L(z^3)$. We only need coverage of series. Ignoring ordering, repeated labels, tortoise eligibility and coincidences among remaining codes gives an upper bound.

For **every spare** $D/H\ge5/2$, where $H,D,E,F$ denote the first four weak cut coefficients. In fact for any nonempty word the four coefficients are
$$
 c_0,\quad 2c_0+c_1,\quad 3c_0+3c_1+c_2,\quad 4c_0+6c_1+4c_2+c_3
$$
with $c_i\ge0$ the counts of cuts into $i+1$ nonempty pieces, from inserting empty slots. In particular $E\ge3D/2$. In type $(1,1)$ the output pair is $(D,D+E)$. In type $(2,1)$ it is $(E,D+E+F)$ and $2D+2F-3E\ge0$. For $(2,2)$ use the series product of its two positive blocks, itself the series of a full binary join on separated alphabets. The output pair is $(D-H,E)$ and $E\ge3(D-H)$. These statements follow directly from the [cut table](../inventory.md#1-which-data-matter).

Consequently if $h_i$ are the child counts, put $m=5d/2+n-j$. A one-lift count is at least $m\prod_i h_i$ and a two-lift count is at least $\tfrac32m\prod_i h_i$. The latter uses $E\ge3D/2$ for the one-root prefix before the two lifts. Here $m\ge2$. These estimates hold on all genuine codes, including after the series-preserving replacement. For overcounting, use the numerical bounds for every formal label, with no requirement of simultaneous realization.

**Claim.** At $\tau=11/4$ the full sum of $H^{-\tau}$ over the retained spare codes is at most $x=3/2$.

Induct on height. If the children available at the previous stage have activities $w_i=h_i^{-\tau}$, then $\sum_i w_i\le x$ and $w_i\le2^{-\tau}\le a=3/20$. The sum of products over child multisets of size $d$ is at most
$$
 M_d=[t^d]\,(1-at)^{-x/a},\qquad
 M_0=1,\qquad M_{d+1}=M_d\frac{x+da}{d+1}.
$$
Indeed $\sum_i w_i^k\le xa^{k-1}$. Compare the coefficients in the logarithms of $\prod_i(1-w_i t)^{-1}$ and $(1-at)^{-x/a}$, then exponentiate. This comparison works first on finite subsets and then by monotonicity.

The new sum is at most
$$
 \sum_{d,n,j} M_d\,m^{-11/4}
 \left(1+\frac13 \mathbf1_{\{2j<d+\lfloor n/2\rfloor,\ (d,n)\ne(0,2)\}}\right)
 <1.495< x . \tag{2}
$$
The extra $1/3$ covers $(2/3)^{11/4}$. The [integer check](capacity.py) verifies the [finite and tail bounds](capacity.txt). For $d<24,n<4096$ it rounds each inverse power upwards in units of $10^{-15}$ by two integer square roots. Prefix sums over each parity of $2m$ then add the allowed $j$. The sum on this rectangle is less than $1.484168$.

For $n\ge N=4096$ use $m\ge 3n/4$, at most $1+d/2+n/4$ choices of $j$, and $(4/3)^{1+11/4}<3$. Write $S_0=(1-a)^{-10}$, $S_1=xS_0/(1-a)$ for the sums of $M_d,dM_d$. Integrating decreasing powers of $n$ from $N-1$ bounds this tail by
$$
 3(N-1)^{-3/4}\left((S_0+S_1/2)\frac{4}{7(N-1)}+\frac{S_0}{3}\right)<0.010167 .
$$
For $d\ge24,n<N$, use $m^{-\tau}\le1$ and $M_{24+i}\le M_{24}4^{-i}$. Summing the linear bound on the number of choices of $j$ gives less than $0.000005$. This proves (2) and the claim by monotone passage in height. The [divergence result](pressure.md) uses a different exponent, and supplies a lower obstruction above two for a formal overcount.

The inequalities $2^{-11/4}<a$, $(2/3)^{11/4}<1/3$ and (2) are strict. The same argument works for $\tau=11/4-\eta$ for some fixed $0<\eta<1/4$. Indeed with $a$ fixed, for $\tau\ge5/2$ the series in (2) is dominated for $n\ge2$ by a constant times $M_d(1+d+n)n^{-5/2}$, summable in $n,d$. For $n=0$ use $O(M_d(1+d))$. Continuity therefore applies to the full expression.

## 2. From codes to primes

Descend from $Y$ through full vertices up to the first spare on each branch. Its series is
$$
 G_Y=z^n C^j\prod_{i=1}^d G_i,\qquad
 b=\prod h_i,\qquad p=D(Y)=b(n-j)+\sum_i (b/h_i)D_i .
$$
Here $j$ counts full ternary vertices. We have $j\le d$. Indeed the balance at the root equals the total number of tortoise lifts since $T(Y)>0$. Full ternary joins subtract one from balance and binary joins add zero. The [interval bound](../../round8/upper.md#2-comparing-the-two-trees) bounds each spare balance by the contained lifts plus one, and these contained lifts are disjoint. Constant leaves have balance zero. Thus $0\le d-j$. Also $d\le\log_2 b$.

There is also an arithmetic restriction. The $h_i$ must be pairwise coprime and each $D_i$ a unit modulo $h_i$. Otherwise a prime divisor of $b$ divides every term in the expression for $p$, impossible since $p\ge2b$ is prime. The multiset bound here can ignore that extra restriction.

For fixed spare multiset and prime $p$, the equation fixes $n-j$. There are at most $d+1$ choices of $j$, each yielding just one possible second coefficient modulo $p$. The prime must lie in one class modulo $b$, and $p\ge2b$ by the weak cut formula. Hence on $(y/2,y]$ even counting all integers in the class costs $O(1/b)$ in reciprocal weight. Summing over products $b\le B$ gives a dyadic bound
$$
 \ll B^{\tau-1}\sum_{\text{multisets}}(1+d)\prod_i h_i^{-\tau}
 \le B^{7/4-\eta}(S_0+S_1)
$$
up to an absolute constant, including the empty multiset. Summing over dyadic intervals gives (1). With the moving cutoff $b\le p^\beta$ for fixed $\beta>0$ one can instead sum a geometric progression to obtain $O_\beta(y^{(7/4-\eta)\beta})$.

## 3. The obstruction for a proof by placement alone

If $U(y)=y^{1-o(1)}$ at all large scales, then for each fixed $0<\beta\le4/7$ deleting all pairs with **any** prefix of count $\le p^\beta$ leaves $y^{1-o(1)}$ weight. Combining this with [the pruning estimate](twins.md) for any fixed $r$ permits deleting both exceptional sets. This gives a simultaneous test involving every representative of each remaining offset.

The current lower bound uses prefix counts $\le 2^{2.793L}$ at $y=2^{5.885L}$, well below the square root. Even completely eliminating duplicate losses in a method confined to $b\le\sqrt p$ cannot yield exponent one by (1). Merely optimizing the constants in the projection or applying the same prime placement theorem more accurately is insufficient. A route through this inventory must also reach larger moduli or bound their contribution from above.
