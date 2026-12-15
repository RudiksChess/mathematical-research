# Keeping many coefficients until the last product

**Rudik Rompich · Proof draft for review**

Put $n=\log^* X$, counting natural logarithms to reach at most one, and write
$$
 R(X)=(\log X)^2/\log\log X,\qquad
 \Lambda(n)=\exp(C\sqrt n)
$$
for a sufficiently large absolute constant $C$. The following argument replaces the [previous loss](../round12/typical.md) $2^n$ by $\Lambda(n)=\exp(O(\sqrt n))$.

**Proposed theorem.** For each fixed $B>0$, outside $O_B(X/(\log X)^B)$ integers $m\le X$ there are at least $\exp(R(X)/\Lambda(n))$ distinct values in the double-occurrence row $\mathcal J_m$, each at least that large. They already lie in $\mathcal B_m$, the positive tortoise values on words with multiplicities at most two, positive hare count and binary hare sum $m$. In particular the result holds on a density-one set of prime rows. For the [residue inventory](../round14/growth.md) one has
$$
 \log W(y)\ \ge\ (\log y)/\Lambda(\log^* y)
 \quad\text{for all sufficiently large }y. \tag{1}
$$
Both statements allow the absolute $C$ to be enlarged. The loss remains unbounded.

The strategy has two phases. In the recursive products keep a high normalized Taylor order, increasing the order as the size of the construction grows. This makes a shift with small relative logarithmic cost invertible. After the last product project the remaining coefficients one at a time. At this stage no further product has to be decoded, so the integer parts of the individual means cost nothing.

## 1. Records and two estimates

Use only the ordinary joins and lifts from [the common-series construction](../round12/typical.md#1-the-invariant-and-the-cost-recurrence). A representative has a polynomial $P$ with nonnegative integral coefficients encoding both cut series in $z=(1-u)^{-1}$. Its count is $b=P(1)$, and
$$
 P=b+Du+Eu^2+\cdots,\qquad
 N=2bE-D(D+b)>0,\qquad (b,D)=1 .
$$
The positivity of $N$ follows because the exponent distribution is not a point mass. Keep only one realizing word per normalized record of order $k$, meaning agreement through degree $k$ in $u$ up to multiplication by $z^h$ for some integer $h$. The mass of any set of records is the sum of $1/b$. A separated join multiplies polynomials. A shift $s\ge2$ followed by a fresh maximum gives
$$
 Q=z(z^s P-b)/u,\quad a=D+sb,\quad
 2bD_Q=a^2+3ba+N .
$$
Thus $a$ coprime to $2N$ assures a unit output. All newly lifted words end above a positive nonempty prefix for both rules and have length less than twice their counts by [the spare-root bound](../round8/upper.md#1-local-computations).

**Short projection at high order.** Suppose $b\le e^L$ and $\deg P\le R$ with $R\ge1$. For $k\ge2$ put
$$
 M=100R\exp(2L/k).
$$
Use every shift in $M\le a/b\le 2M$ that passes the required coprimality tests. In particular $s\ge2$ since $D/b\le R$. The [inverse theorem](../round12/inverse.md) says that distinct inputs of normalized order $k+1$ and their different shifts give distinct outputs of normalized order $k$. Its two size conditions hold since $R\le e^L$ in our applications and $1/(k-1)\le2/k$. Each output has degree at most $R+2M+1\le4M$.

Here is a convenient sieve estimate for these shifts. Assume $k\le \sqrt L$, $R\le e^L$. There is an absolute constant $C_s\ge10$ such that with
$$
 Z=\exp(L/(C_s k))
$$
we can demand all prime divisors of $a$ exceed $Z$ and $(a,N)=1$, while retaining mass $\gg1/(Lb)$ for each input. Indeed the shifts form an interval of length $M$ up to rounding. At primes not dividing $b$ exactly one residue is excluded, and primes dividing $b$ cannot divide $a$. At squarefree divisors of the sieving primes the remainder is $O(1)$ by CRT. Apply [the same fundamental lemma](../round12/typical.md#3-lifting-with-controlled-collisions) with fixed sufficiently large parameter $C_s$. The main lower bound is $\gg M/\log Z$ since omitting primes of $b$ only increases the sieving density, and the remainder $O(Z^{C_s})$ is negligible. The primes dividing $N$ above $Z$ number $O(k)$ since $N\le b^2R^2$. They remove at most $O(k(M/Z+1))$ shifts, negligible uniformly under $k\le\sqrt L$. This proves the estimate. If the new log counts are at most $2L$, then $\omega(a)\le 2C_s k$, where $\omega$ counts distinct prime factors. Also under reciprocal sampling, for every prime $p$,
$$
 \Pr(p\mid a)\ll L(1/Z+1/M)\le \exp(-L/(2C_s k)). \tag{2}
$$
Indeed for each input and $p>Z$ outside $b$ at most $M/p+2$ shifts have $p\mid a$ before sieving. The absence of collisions permits summation and division by the total surviving mass.

**Loss when forming a product.** Take $j$ records of order $k$ with pairwise coprime counts, each having at most $D_0$ prime divisors. Once the product count is given, assigning each entire prime power to one of $j$ indexed bins costs at most $j^{D_0j}$. For fixed bins, the normalized product record determines every individual cumulant through order $k$ modulo one by [the product calculation](../round13/ledger.md#2-a-product-bound-with-variable-means). Cumulants here are the derivatives at zero of $\log(P(e^v)/P(1))$.

If these factors came from the preceding projection with common bounds $M,R$, the same [integer-part bound](../round13/ledger.md) gives at most
$$
 \exp\{\log M+O(1+k^2\log(2R))\} \tag{3}
$$
possibilities per factor for the exact cumulants. Indeed the shift ratios lie in $[M,2M]$, $R\le M$ and the mean has at most $1+M/2+R^2/(8M)$ possible integer parts. The remaining cumulants cost at most the product in (1) there. Exact cumulants and the count determine the truncation. This counts actual chosen representatives because there is just one per normalized class. At the base, where records are distinct even at order one, the per-factor loss is zero in the logarithm.

## 2. Varying the order during a construction

Here is a useful asymmetry. A projection from order $k+1$ to order $k$ does **not** require the input supply to be constructed specifically at order $k+1$. If the previous representatives are distinct at some lower order, their products can first be merged at that lower order. The survivors are then distinct at order $k+1$ as well. We use this to keep both the cost per unit of log mass and the base cutoff bounded independently of the final target.

For a target mass $e^U$ put $n=\log^* U$. Here $U$ is sufficiently large. Use the same $n$ throughout this one construction. Denote the current log-mass target by $u$ in this section and Section 3, independently of the cut variable. Fix a large absolute $V_0$ and set
$$
 U_0=\exp(V_0^{1/4}),\qquad
 k(u)=\lfloor\min(C_0n,u^{1/20})\rfloor.
$$
Here $C_0$ is a large absolute integer fixed below. Start at $u=U$. At any $u>U_0$ recurse to $v=(\log u)^4$. Stop at $u\le U_0$, which necessarily satisfies $u\ge V_0$. The number of reductions is at most $n+O(1)$ by [comparison with ordinary logarithms](../round12/typical.md#1-the-invariant-and-the-cost-recurrence). Since $v\le\sqrt u$, reading the steps backwards gives
$$
 \sum_{u>U_0}\frac1{k(v)}
 \le \frac{2(n+O(1))}{C_0n}+O(V_0^{-1/20}). \tag{4}
$$
Indeed $1/k(v)\le2/(C_0n)+2v^{-1/20}$ and going one step backwards at least squares $v$.

At each target require distinct order-$k(u)$ records of mass at least $e^u$, with
$$
 \log b\le F(u),\qquad \deg P\le e^{F(u)},\qquad
 \omega(b)\le 2C_s k(u),\qquad
 \max_p\Pr(p\mid b)\le \exp(-u/(2C_s k(u))).
 \tag{5}
$$
Use labels of [the previous recursion](../round12/typical.md#1-the-invariant-and-the-cost-recurrence) at the base, enlarging $C_s$ to cover its fixed prime-factor bound. There $F(u)$ can be taken between $u$ and $A_0u$, where $A_0=C_1 2^{\log^* U_0}$ for an absolute $C_1\ge1$, allowing an extra constant in the logarithm for the degree $b+1$. These are unit order-one records, distinct also at every higher order.

Set $A=2A_0$. For nonbase steps write $k=k(u)$ and $h=k(v)\le k$, and put
$$
 j=\lceil(1+100A/h)u/v\rceil,\qquad
 L=jF(v),\quad R=j\exp(F(v)),\quad
 M=100R\exp(2L/k),\quad F(u)=L+\log(4M). \tag{6}
$$
Choose $V_0$ sufficiently large and then $C_0$ sufficiently large that the right hand side of (4) times $110A$ is below $\log 2$ for large $n$. This is possible since $2^{\log^* U_0}=V_0^{o(1)}$. One can enlarge these choices to meet all absolute inequalities below. In particular $100A/h\le1/10$ throughout. Then $L\ge u$ and $\log(4M)\le3L/k$. Indeed $\log(400R)=F(v)+\log(400j)$, with $\log(400j)\le v\le F(v)$, $j\ge\sqrt u$ and $k\le u^{1/20}$. Hence
$$
 \frac{F(u)}u\le(1+3/k)(1+101A/h)\frac{F(v)}v,\qquad
 u\le F(u)\le A u . \tag{7}
$$
For the first inequality the rounding error $v/u$ is below $1/h$. For the second, multiply along the recursion and apply (4). In particular $R\le e^L$ and $\log L\le2\log u$.

## 3. Promoting the product

Sample the $j$ factors independently by reciprocal weight at target $v$. By (5) the probability of a shared prime is at most
$$
 \binom j2 2C_s h\exp(-v/(2C_s h))\le 1/2.
$$
Indeed $\log j\le 2\log u=2v^{1/4}$ and $h\le v^{1/20}$. Keep only coprime samples and forget order. The resulting mass is at least $e^{jv}/(2j!)$. Their polynomials have positive variance, unit linear residue by CRT, count at most $e^L$, and degree at most $R$.

Merge duplicates through normalized order $h$. The prime-power grouping cost is at most $j^{2C_s h j}$. For each nonbase factor from target $v$ the additional log loss (3) is at most
$$
 4F(v)/h\le 4 A v/h.
$$
To verify this let $j_v,L_v,R_v,M_v$ be its parameters from (6). Then $\log M_v\le3L_v/h$ and $\log(2R_v)\le 2L_v/j_v$. Since $j_v\ge\sqrt v$ and $h\le v^{1/20}$, the full error $O(1+h^2\log(2R_v))$ is at most $L_v/h$ for sufficiently large $V_0$. Base factors have no additional cost. Also
$$
 (1+2C_s h)\log j+1\le v/h
$$
by the bounds above. Thus the remaining log mass is at least
$$
 jv(1-5A/h)\ \ge\ u(1+100A/h)(1-5A/h)\ \ge\ u+50A u/h.
$$
The retained products are distinct at order $h$, hence at order $k+1$. Apply the short projection at order $k$ with the parameters (6). Its outputs are distinct and satisfy the size and degree limits in (5). The sieve costs at most $O(\log L)\le u/h$ on the log mass scale, preserving mass $e^u$. Its prime bounds (2) imply (5) since $L\ge u$ and $F(u)\le 2L$. This proves the recursive construction.

**Output for use with other final projections.** At the top target $U$, the step is nonbase for large $U$. In particular (6) gives the stronger degree bound
$$
 \log\deg P\le\log(4M)\le 3F(U)/k_0,\qquad k_0=k(U)=C_0n.
$$
Thus for every sufficiently large $U$ the family at order $k_0=C_0\log^* U$ has mass at least $e^U$ with $U\le F(U)\le AU$, the prime bounds (5), and this degree bound. All representatives are nonmonomial unit inputs of the common-series construction with a unique fresh maximum after a nonempty prefix positive for both rules. Sections 1–3 are independent of the terminal procedure below.

## 4. Projecting the remaining coefficients

At this point we have mass at least $e^U$ at order $k_0$, with log count and log degree bounded by $F(U)\le AU$. No further products are needed. For each $k=k_0-1,\ldots,2$ project from order $k+1$ to $k$ as in Section 1. If $L,r$ are current bounds on log count and log degree with $r\le L$, take $R=e^r$ and update the bounds by
$$
 r'=r+2L/k+\log 400,\qquad L'=L+r'. \tag{8}
$$
Start at $L=r=F(U)$. All the stated sieve and inverse hypotheses hold throughout, since $k\le\sqrt U$ and $r'\le L'$. Only the mass bound is required in this phase.

For $\Phi_k=L+\sqrt k\,r$ equation (8) gives
$$
 L'+\sqrt{k-1}\,r'\le(1+5/\sqrt k)\Phi_k+O(\sqrt k).
$$
The product of the factors is at most $\exp(10\sqrt{k_0})$ by summation. The final log count bound $L_*$ therefore satisfies
$$
 L_*\le U\exp(O(\sqrt n)).
$$
At each step the loss in log mass is $O(\log L_*)$. The total $O(k_0\log L_*)=o(U)$ leaves mass at least $\exp(U-o(U))$ at order two.

For the final projection to order one use the [determinant test](../round11/projection.md#1-one-fewer-coefficient). To spell out the mass accounting, thin to mass $S\in[e^{U/2},2e^{U/2}]$. There are at most $e^{L_*}S$ representatives. Use $Y=e^{4L_*}$ and all $a\in(Y/2,Y]$ in the progression $a\equiv D\bmod b$ coprime to $2N$ whose prime factors all exceed $\exp(L_*/C_s)$. Per input the mass is at least $L_*^{-O(1)}/b$ by the same sieve with threshold $\exp(L_*/C_s)$ and progression length $\gg e^{3L_*}$. The shifts are legal since $D/b\le e^{L_*}$. Any collision between distinct inputs forces $a\mid cN-bN'$ with input counts $b,c$ and invariants $N,N'$. This integer cannot vanish at a collision, since the fractions $N/b,N'/c$ are reduced and equality would give $b=c$, then equal input residues and equal order-two records. The determinant is $O(e^{5L_*})$, so there are $O_{C_s}(1)$ possible output counts per pair by roughness. Thus merging loses at most $O_{C_s}(e^{2L_*} S^2/Y)$ in mass. We obtain
$$
 W(\exp(4L_*))\ge e^{U/3}.
$$
To get (1), take $U=(\log y)\exp(-C'\sqrt n)$ with $n=\log^* y$ and $C'$ large enough that $4L_*\le\log y$. This follows from monotonicity since $\log^* U\le n$. Increase the constant again to absorb the fixed factor three.

## 5. From the inventory to prime rows

The final projection in Section 4 actually supplies labels of weight at least $e^{U/3}$, each with log count at most $4L_*$, at most $4C_s$ prime factors and prime inclusion probability $\ll L_*^{O(1)}\exp(-L_*/C_s)$. For the probability bound count the possible progressions before removing duplicates as in (2), and divide by the post-merger mass $\gg S L_*^{-O(1)}$. In particular for $U$ sufficiently large the bound is below $e^{-U/3}$ since (8) gives $L_*/U\to\infty$.

Use $U=3(B+8C_s+30)\log\log X$. The [outer second moment and variation](../round12/typical.md#4-the-outer-second-moment-with-multiplicities) apply with label parameter $U/3$, prime-factor bound $4C_s$ and $r=\lfloor(\log X)/(400 L_*)\rfloor$. Indeed the total product count is at most $X^{1/100}$ before the one auxiliary prime, degree is at most the count plus one after the final fresh lift, and the common-series and positive-prefix hypotheses hold for every label. Their sizes are $X^{o(1)}$. Consequently outside $O_B(X/(\log X)^B)$ integers the log cardinality and the minimum log height in the constructed family are both $\gg r\log X$. Since $\log^* U\le\log^* X$ for large $X$, enlarging the absolute constant in $\Lambda$ absorbs the fixed factors depending on $B$ as $X$ grows. This proves the theorem.

## 6. Finite checks

Run [products.py](products.py) with Python 3. The [output](products.txt) checks 300 ordinary projections at orders three through seven and verifies recovery of the component cumulants modulo one for 8,104 subsequent coprime pairs. The initial factors use the standard odd prime labels. The tests include the inverse theorem's shift-size requirement, not a simulation of the much larger recursive cutoff.
