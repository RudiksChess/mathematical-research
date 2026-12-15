# Product collisions of prime offsets and the quarter

**Rudik Rompich · Proof draft for review**

The goal is to find primes $p$ where both the log height and log cardinality of the double-occurrence row are at least $(1/4-o(1))R(p)$, with $R(p)=\log^2p/\log\log p$. The [frequency exponent $f$ and prime offset exponent $\gamma$](../round14/quarter.md) satisfy $f\le(1+\gamma)/2$ for either statistic. Counting offsets alone gives equality when $\gamma\ge2/3$. Here is an alternative test for smaller sets. It counts equal products modulo each small prime and allows a fixed power loss in the character moments of [Round 10, test 3](../round10/analytic.md#three-sufficient-tests-for-a-good-class).

## 1. A sufficient condition

Take an unbounded sequence of $y$ with pools of $y^{1-o(1)}$ primes $a\in(y,2y]$. For each prime choose a nonempty set $S_a$ of unit residues $D_H(V)\bmod a$ realized by words of multiplicities at most two, with $H(V)=a$ and $V=Zv$ for a fresh maximum $v$ above a nonempty prefix $Z$ with $H(Z),T(Z)>0$. This is the same inventory as in the [frequency theorem](../round14/quarter.md). Suppose $|S_a|\ge a^{\delta-o(1)}$ uniformly. For $r\ge1$ put
$$
 P_r(a)=\Pr(U_1\cdots U_r=V_1\cdots V_r\bmod a),
$$
where all samples are independent and uniform on $S_a$.

**Conditional theorem.** Any one row of the following table, with uniform errors, suffices for $f\ge(1+\delta)/2$ for both statistics. In particular we get equality in the frequency upper bound if $\delta=\gamma$.

| Analytic input | Sufficient collision bound |
|---|---|
| Classical | $P_2(a)\le a^{-4/5+o(1)}$ |
| Chen–Gupta–Li v2 | $P_2(a)\le a^{-24/35+o(1)}$ |
| Chen–Gupta–Li v2 | $P_3(a)\le a^{-191/221+o(1)}$ |
| Chen–Gupta–Li v2 | Both $P_2(a)\le a^{-151/221+o(1)}$ and $P_3(a)\le a^{-7/9+o(1)}$ |

More precisely, a sequence of intervals contains $X^{(1+\delta)/2-o(1)}$ or more primes in $(X,2X]$ each with at least $\exp((1/4-o(1))R(p))$ distinct values in $\mathcal B_p$, each at least that large. Here $\mathcal B_p$ consists of positive tortoise counts at binary hare cut sum $p$ and positive hare count, with multiplicities at most two. By [completion](../round8/construction.md) it lies in the double-occurrence row.

For example, if every triple product has at most $a^{o(1)}$ ordered representations, then $P_3(a)\le a^{o(1)}|S_a|^{-3}$. The third row thus reaches $\delta=191/663$ under this extra hypothesis. Size alone does not imply any of these stronger tests. Even the diagonal gives $P_r(a)\ge |S_a|^{-r}$, so these tests need fixed positive powers of offsets. The improved [inventory bound](logarithm.md) still does not supply them.

## 2. Weighted prime estimate

Fix $7/15<\lambda<1/2$, $\tau>0$ and set
$$
 X=\exp(y^{1/(1+\tau)}),\quad
 m=\lfloor\lambda\log X/\log y\rfloor,\quad
 \alpha=1/\lambda>2.
$$
Take a product $A$ of $m$ distinct primes sampled uniformly from the pool. Then $A=X^{\lambda+o(1)}$. On the units modulo $A$ place the uniform measure $\mu$ on the CRT classes whose component modulo $a\mid A$, $a$ prime, is $(A/a)u_a$ with $u_a\in S_a$. Its support size is at least $A^{\delta-o(1)}$. Write $\widehat\mu(\chi)=\sum_v\mu(v)\chi(v)$.

The [explicit formula and conductor selection](../round10/analytic.md#proof) give a choice of $A$ for which the smoothed prime sum in a class $v$, normalized by $\varphi(A)/X$, is a fixed positive integral plus a uniform $o(1)$ and contributions from zeros with
$$
 \xi\le w=1-\Re\rho<1/2,\qquad |\Im\rho|\le X^\nu .
$$
Here $\nu>0$ may be any sufficiently small fixed number and subsequently $\xi>0$ sufficiently small. This selection uses the unchanged pool-size condition, the fixed $\tau$ and the [log-free estimate of Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17). The smaller conductors and the zeros outside the displayed strip are handled before averaging the classes. We only need the following consequences for each fixed bin $[b,c]$ in the strip.

* The contribution per character before multiplying by its character value is $O(X^{-b}\log X)$, by rapid decay of the Mellin transform.
* The number of contributing characters is at most $A^{F(c)+O(\nu)+o(1)}$ by the density bounds below. On small $c$ the correction is $O(\nu F(c))$.

For $w\le1/6$ take $F(w)=3w/(2-3w)\le2w$. These bins cost $o(1)$ even absolutely, by choosing $\nu$ small compared with $\alpha-2$, then $\xi$, then a sufficiently fine fixed mesh. No power loss in the moment estimate needs to be absorbed near $w=0$.

On the remaining bins suppose $P_r(a)\le a^{-1+\eta_r+o(1)}$, and put $h=2r$. Orthogonality on each prime factor and independence give
$$
 \sum_{\chi\bmod A}|\widehat\mu(\chi)|^h
 =\prod_{a\mid A,\ a\ \mathrm{prime}}(a-1)P_r(a)
 \le A^{\eta_r+o(1)} .
$$
The CRT multipliers have modulus one in the transform. By Hölder the error in the averaged bin is at most
$$
 A^{((h-1)F(c)+\eta_r)/h-\alpha b+O(\nu)+o(1)}.
$$
It is therefore enough that every $w\in[1/6,1/2]$ admit one of the available moments with
$$
 \eta_r\le 2h w-(h-1)F(w). \tag{1}
$$
Indeed $(\alpha-2)w\ge(\alpha-2)/6$ provides fixed slack, including at equality. A finite mesh can respect all breakpoints below. Take $\nu$ small before fixing $\xi$ and refining the mesh. This proves that the average normalized sum is the positive main term plus $o(1)$.

Higher prime powers cost $O(A X^{-1/2}\log^2 X)=o(1)$ uniformly in each class. Thus the number of primes in the union of the supported classes is at least a constant times
$$
 |\operatorname{supp}\mu|\,X/(\varphi(A)\log X)\ge X^{1-\lambda+\lambda\delta-o(1)} .
$$
Each prime in this union permits the [independent wraps](../round10/analytic.md#from-the-tests-to-a-prime-row). The size bounds hold since the witnesses have length below $2a$, binary sum $O(a^2)$ and both positive tortoise counts at most $(2a)^{\log_2 a}=X^{o(1)}$, as in the [abundance argument](../round10/abundance.md#sufficiency). Both logarithms, including the minimum log size of the constructed values, reach $(\lambda(1-\lambda)/(1+\tau)-o(1))R(p)$. Let $\lambda$ increase to $1/2$ and $\tau$ decrease to zero through fixed choices, taking sufficiently large pool scales at each step. This proves the asserted joint conclusion.

## 3. Numerical thresholds

For the classical bound take
$$
 F(w)=\min(3w/(2-3w),3w/(1+w))
$$
as in [(1.4) and (1.5) recorded by Chen, Gupta and Li](https://arxiv.org/pdf/2507.08296v2#page=2). The branches switch at $1/4$. For $h=4$ the minimum in (1) is $1/5$, attained there. Indeed the expression is concave up to the switch and increasing afterwards.

Using the divisor-dependent estimate of [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3) permits the following envelope, obtained in the [refinement of test 1](../round10/analytic.md#proof). It applies to the single full modulus $A$. Every desired divisor ratio in the proof is approximated to $o(1)$ in logarithmic scale by taking successive prime factors since $\log(2y)=o(\log A)$. Also $A$ is $X^\nu$-smooth.
$$
 F(w)=
 \begin{cases}
 3w/(2-3w)&0\le w\le1/5,\\
 15w/(8-5w)&1/5\le w\le1/4,\\
 10w(1+2w)/(6+3w)&1/4\le w\le5/17,\\
 30w/13&5/17\le w\le3/10,\\
 3w/(1+w)&3/10\le w\le1/2.
 \end{cases}
$$
At $1/2$ one may use ordinary zero counting. Through $3/10$ each piece is convex, hence each piece of the right side of (1) has minimum at an endpoint. On the last piece its derivative is $2h-3(h-1)/(1+w)^2>0$ for $h=4,6$. The minima are
$$
 \begin{array}{c|cc}
 &h=4&h=6\\\hline
 [1/6,1/2]&11/35&30/221\\
 [1/6,1/4]&11/35&2/9\\
 [1/4,1/2]&70/221&30/221.
 \end{array}
$$
The separate tests follow from the first row. For the last test in Section 1 use $h=6$ through $1/4$ and $h=4$ above it. These tolerances are checked by [energy.py](energy.py) with rational arithmetic. Its [output](energy.txt) also checks the orthogonality identity by counting products and quotients in small finite groups.

## 4. Literature and scope

A targeted search of arXiv and mathematical web results in December 2026 found [v2, dated 27 July 2026](https://arxiv.org/abs/2507.08296) as the latest listed Chen–Gupta–Li version. I did not locate a stronger fixed-modulus estimate covering our range of small height relative to a large smooth squarefree modulus. The argument above uses the stated estimates as inputs and does not reprove them.

Two related results have different hypotheses. The [character large-value bound in Theorem 2.4 of arXiv:2610.11487v2](https://arxiv.org/pdf/2610.11487v2#page=8) requires $q\le N^{6/5}$ for its improved part. At $N=(qT)^{4/5}$ and $T=q^{o(1)}$ this would require $q\le q^{24/25+o(1)}$, so it cannot simply replace that input at the critical length. [Li's smooth-modulus minorant, Theorem 1.1](https://arxiv.org/pdf/2505.09629v3#page=2) gives a summed discrepancy estimate over moduli for one integer class representative. Here the CRT class changes with the modulus, and even one class per near-quarter product has total expected prime count at most $X^{1/2+o(1)}$ over these products by the [sparsity estimate](../round9/analytic.md#the-sparsity-obstruction-at-a-quarter). A summed error of size $X/(\log X)^B$ for fixed $B$ does not resolve that scale. This comparison concerns a direct application only.

The open arithmetic question is to obtain a large prime pool satisfying one of the product tests for actual offsets. No unconditional attainment of the quarter is inferred.
