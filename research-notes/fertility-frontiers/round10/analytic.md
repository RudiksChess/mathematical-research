# How much variation in the seed congruences would suffice?

The estimates for primes here are unconditional deductions **using a preprint**, [Chen, Gupta and Li v2](https://arxiv.org/abs/2507.08296v2) (CGL). The applications to the quarter remain **conditional on a combinatorial hypothesis**. In particular, I do not know how to realize the required seed distributions. All logarithms are natural.

Fix $13/30<\lambda<1/2$, $\tau>0$. Let $L=\log x$, $l=\log L$, $y=L^{1+\tau}$. From any pool of $y^{1-o(1)}$ primes in $(y,2y]$ choose uniformly without replacement
$$
 r=\left\lfloor\frac{\lambda L}{(1+\tau)l}\right\rfloor
$$
primes and let $A$ be their product. Uniformly $A=x^{\lambda+o(1)}$. Set $\alpha=1/\lambda$. A good class modulo $A$ is a reduced residue containing at least $c_f x/(\varphi(A)\log x)$ primes in $(x,2x]$, for a sufficiently small absolute constant $c_f>0$ fixed below.

## Three sufficient tests for a good class

Fix $\epsilon>0$ and any exponents $\beta,h$ as in the tests below before sending $x$ to infinity. With probability $1-o(1)$ over $A$ the following statements hold. In products and sums indexed by $a\mid A$, the index $a$ always runs over prime divisors.

1. At most $A^{2-2\alpha/3+\epsilon}$ reduced residues fail to be good. Thus an arbitrary list of more than that many distinct classes suffices. The limiting exceptional exponent as $\lambda\uparrow1/2$ is $2/3$. A refinement below improves this bound when $\lambda<7/15$.
2. For each $a\mid A$, choose a probability measure $\mu_a$ on the units modulo $a$ and write $\widehat\mu_a(\chi)=\sum_u\mu_a(u)\chi(u)$. If
   $$
   \max_{\chi\ne1}|\widehat\mu_a(\chi)|\le a^{-\beta},\qquad
   \beta>9/13-3\alpha/10,
   $$
   with fixed $\beta$, some good class has residue $(A/a)u_a$ modulo each $a$ with $u_a\in\operatorname{supp}\mu_a$. In particular $\beta=6/65$ suffices simultaneously as a criterion for each fixed $\lambda<1/2$ in our range.
3. The same conclusion holds if, instead, for some fixed real $h>1$,
   $$
   \sum_{\chi\bmod a}|\widehat\mu_a(\chi)|^h\le a^{o(1)},\qquad
   (1-1/h)\frac{30}{13}<\alpha.
   $$
   The little-oh must be uniform over the factors. At $h=15/2$ this permits a subpower number of characters with large correlations and still reaches every fixed $\lambda<1/2$. For $h=8$ one gets $\lambda<52/105$. For uniform measures on sets $S_a$, this eighth moment equals $(a-1)$ times the number of solutions in $S_a^8$ of $u_1u_2u_3u_4=v_1v_2v_3v_4\pmod a$, divided by $|S_a|^8$, by character orthogonality.

The second test permits much smaller lists than the first, in exchange for structure. For instance, take $m=\lceil a^{12/65}(\log a)^2\rceil$ independent uniform samples from the units. Their empirical distribution meets the second test with $\beta=6/65$ with probability tending to one. For each nonprincipal character, apply Hoeffding's inequality to the real and imaginary parts and take a union bound over fewer than $a$ characters. The failure probability is at most $4a\exp(-ma^{-12/65}/4)$. Conversely Parseval and Cauchy give $(a-1)/|S_a|\le 1+(a-2)a^{-2\beta}$ under test 2 with support $S_a$. This example concerns abstract residue sets only.

## Proof

Choose a fixed nonnegative smooth $f$ compactly supported in $(1,2)$ with $I=\int f>0$. Use $c_f=I/(8\|f\|_\infty)$. For a reduced class $v$ normalize its smoothed von Mangoldt sum by
$$
 B(v)=\frac{\varphi(A)}x\sum_{n\equiv v\pmod A}\Lambda(n)f(n/x).
$$
If $B(v)\ge I/2$, the class is good for large $x$, since prime powers of exponent at least two cost $O_f(Ax^{-1/2}\log^2 x)=o(1)$ after normalization.

Take $Z=x^\nu$, with $0<\nu<\min(1/100,(1/2-\lambda)/3)$ sufficiently small, fixed *before* $x$ tends to infinity. As in the [round 9 explicit formula proof](../round9/analytic.md), for a proportion $1-o(1)$ of products we have, uniformly in $v$,
$$
 B(v)=I+o(1)-\sum_{\chi\bmod A,\ \chi\ne 1}\overline{\chi(v)}
 \sum_{\substack{\rho\text{ of }L(s,\chi^*)\\ |\Im\rho|\le Z,\ \xi\le w<1/2}}
 x^{\rho-1}\widehat f(\rho),\qquad w=1-\Re\rho,
$$
where $\chi^*$ induces $\chi$, $\widehat f$ is the Mellin transform and $\xi>0$ can be any sufficiently small fixed number depending on $\nu,\tau$. Indeed the inclusion probability for $k$ specified primes is at most $(r/|\mathrm{pool}|)^k\le (L^{-\tau+o(1)})^k$. Thus the two deletions of round 9 still work. For clarity, [Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) counts $O(x^{9w})$ primitive zeros up to height and conductor $x$ with real part at least $1-w$. Delete products divisible by a conductor $1<d\le Z$ with such a zero at $w=\kappa l/L$ for $9\kappa<\tau$. For $Z<d\mid A$ the inclusion probability is $\le x^{-\nu\tau/(1+\tau)+o(1)}$, allowing deletion at $9\xi<\nu\tau/(1+\tau)$. For surviving small conductors the count through height $Z$ is $O(x^{9\nu w})$, so summing $x^{-w}$ in bins of width $1/L$ from $\kappa l/L$ costs $o(1)$. The discarded left half costs $O(AZx^{-1/2}\log x)$, and the large heights are negligible by rapid decay. This step uses no restriction $\lambda<13/30$.

For any fixed $0<w<1/2$ and $d\mid A$, [CGL, (1.4), (1.5) and Theorem 1.2, pp. 2–3](https://arxiv.org/pdf/2507.08296v2#page=3) give a cumulative bound for all characters modulo $d$ of
$$
 (dZ)^{F(w)+o(1)},\qquad
 F(w)=\min\left(\frac{3w}{2-3w},\frac{30w}{13},\frac{3w}{1+w}\right).
$$
Indeed $d$ is $Z$-smooth. At $1/2$ use ordinary zero counting. The switch points are $7/30$ and $3/10$. For a bin $[b,c]$ of $w$ values, the sum of absolute weighted contributions for any one character is $O_f(x^{-b}\log x)$ by zero counting and the rapid decay of $\widehat f$. At most $(dZ)^{F(c)+o(1)}$ characters of exact conductor $d$ contribute. For all characters together use the same bound with $A$ in place of $d$.

**Test 1.** Put $w_0=2/3-1/\alpha$, hence $1/6<w_0<7/30$ and $F(w_0)=\alpha w_0$. First choose $\delta>0$ small, then $\nu>0$ small, then $\xi<w_0-\delta$. For $\xi\le w\le w_0-\delta$ we have $(1+\nu/\lambda)F(w)<\alpha w$, because $F(w)/w$ is bounded away from $\alpha$ on this interval independently of $\xi$. Finitely many sufficiently fine bins therefore contribute $o(1)$ absolutely by the preceding bounds.

For the remaining bins take mean square over all reduced $v$. Orthogonality and the per-character bound show that each bin contributes mean square at most
$$
 A^{(1+\nu/\lambda)F(c)-2\alpha b+o(1)}.
$$
The function $F(w)-2\alpha w$ is decreasing since each active derivative is at most $600/169<4$. Its value at $w_0$ is $-\alpha w_0$. Choosing $\delta$, $\nu$ and the fixed mesh small enough, the total mean square of these bins is at most $A^{-\alpha w_0+\epsilon/2}$ by Cauchy. Each bad class forces an error at least $I/3$ from these bins. Multiplying by $\varphi(A)$ gives test 1 since $1-\alpha w_0=2-2\alpha/3$.

**Refinement of test 1.** The first divisor-dependent estimate in CGL Theorem 1.2 gives the sharper exceptional exponent $1-\alpha w_*+\epsilon$, where
$$
 w_*=\begin{cases}
 2/3-\lambda&7/15\le\lambda<1/2,\\
 8/5-3\lambda&9/20\le\lambda\le7/15,\\
 (6-10\lambda)/(20\lambda-3)&13/30<\lambda\le9/20 .
 \end{cases}
$$
In particular as $\lambda\downarrow13/30$ the exponent before $\epsilon$ tends to $71/221$. For this refinement we only need counts over all characters modulo $A$. In the range $1/5\le w\le5/17$, a divisor $q_1\mid A$ can be chosen with $\log q_1/\log A=t+o(1)$ for any fixed $0<t<1$, by multiplying primes one at a time until reaching $A^t$. In base $A$, the four exponents in that display, up to $O(\nu)+o(1)$, are
$$
 \frac{(3+t)w}{2-w},\qquad \frac{3w(1-t/2)}{1-w},\qquad
 \frac{1+20w}{6}-\frac t2,\qquad \frac{15w}{8-5w}.
$$
Choose $t=6/(8-5w)$ on $[1/5,1/4]$, and $t=(2+21w-20w^2)/(6+3w)$ on $[1/4,5/17]$. Substitution gives maxima $15w/(8-5w)$ and $10w(1+2w)/(6+3w)$ respectively. Indeed the first choice equates terms one, two and four. The second equates one and three. The second choice minus the first has numerator $5(4w-1)(5w-2)(w-2)$ over the positive common denominator. Thus before $1/4$ the first choice already puts term three below term one. After $1/4$ the second choice puts terms two and four below term one.

Replace $F$ on these intervals by the displayed maxima. The result is continuous with derivatives on each piece less than four. Up to $5/17$ its ratio to $w$ is strictly increasing, crossing $\alpha$ at $w_*$. The same absolute-value and mean-square split proves the refinement. The additional $O(\nu)$ only occurs for $w\ge1/5$, so it can be absorbed before fixing $\xi$. The [rational checks](analytic.py) reproduce [sample values](analytic.txt) as a diagnostic.

**Test 2.** Average $B(v)$ with respect to the CRT distribution in the statement, using independent $u_a$. A character of conductor $d$ has expected value of magnitude at most $d^{-\beta}$, since the multipliers $A/a$ only change phases. Sum over the $2^r=A^{o(1)}$ conductors dividing $A$. The bin bound for the absolute error after averaging is
$$
 A^{\max(0,F(c)-\beta)+(\nu/\lambda)F(c)-\alpha b+o(1)}.
$$
For $2<\alpha<30/13$,
$$
 \max_{0\le w\le1/2}(F(w)-\alpha w)=9/13-3\alpha/10.
$$
Indeed the first piece minus $\alpha w$ is convex, the second increasing and the third decreasing. For $F(w)\ge\beta$ the strict gap in test 2 therefore absorbs the $\nu$ term. For $F(w)<\beta$ use $F(w)\le30w/13$ and choose $\nu$ small irrespective of $\xi$. Now $\xi$ is fixed and positive, so a finite fine partition again makes every exponent negative. Hence the average is $I+o(1)$, which suffices.

**Test 3.** The corresponding global sum of $h$th powers of the absolute expected characters is a product, hence $A^{o(1)}$. Hölder on the contributing characters bounds the bin error by
$$
 A^{(1-1/h)(1+\nu/\lambda)F(c)-\alpha b+o(1)}.
$$
The same choice of a small $\nu$ followed by a finite fine mesh works by the strict inequality in test 3. This completes all three proofs.

**Partial bias.** More generally, let a subset of the prime factors with product at least $A^\theta$ meet the bias bound of test 2. Put no condition on the others. For any fixed $0<\theta\le1$, the conditions
$$
 (1-\theta)30/13<\alpha,\qquad \theta\beta>9/13-3\alpha/10
$$
suffice. Indeed decompose each conductor into its parts supported on the two subsets. Maximizing their contributions separately replaces $\max(0,F(c)-\beta)$ in test 2 by at most
$$
 (1-\theta)F(c)+\theta\max(0,F(c)-\beta).
$$
The two conditions apply to the branches $F(c)<\beta$ and $F(c)\ge\beta$, respectively. This also shows that an $o(1)$ loss in the bias exponent or a vanishing fraction of uncontrolled factors is harmless in test 2 with strict slack. Similarly, $o(r)$ entirely uncontrolled factors cost only $A^{o(1)}$ in the moment condition of test 3.

**A structured special case.** If every unit is available locally for the factors of a divisor $B\mid A$ with $B\ge A^{2/15}$, all other local classes may be prescribed arbitrarily. This support size can be smaller than in the random example. Use the uniform measure on each free factor. Only characters induced from $A/B$ survive averaging, and their bin exponent is at most
$$
 (13/15+\nu/\lambda)F(c)-\alpha b.
$$
This is sufficient since $(13/15)(30/13)=2$. This assertion follows directly by counting characters modulo $A/B$ in the same proof.

## From the tests to a prime row

Suppose for each prime $a$ in the pool and each $u$ in a nonempty set $S_a$ of units there is a word $W=Yv$ of length at least two and multiplicities at most two with a unique final maximum $v$ and
$$
 H(W)=a,\qquad D_H(W)\equiv u\pmod a,\qquad
 1\le D_H(W),T(W),T(Y)\le a^C
$$
for a common fixed $C$. The inequalities mean that all three numbers lie in the displayed range. Suppose for typical products the sets $S_a$ pass any of the tests above, using measures supported on them. For test 1 the list size is $\prod_{a\mid A}|S_a|$ by CRT. Pick one good class, its associated words, and any prime $p$ in the class in $(x,2x]$. With $D=\sum_{a\mid A,\ a\ \mathrm{prime}}(A/a)D_H(W_a)$ we have $p\equiv D\pmod A$ and $D/A\ll r(2y)^C$.

For clarity, the [shared wraps and separated joins](../round8/construction.md) work here even when the initial tortoise counts differ from the hare counts. At each wrap the truncated tortoise series multiplies by $z^2$, and its constant term $b_a=T(Y_a)$ is fixed. Thus the full tortoise count increases by $2b_a$. The binary hare sum increases by $2a$. A final tight factor of exponent $c\ge2$ therefore gives
$$
 D_H=D+A(2\sum_a k_a+c),\qquad
 T=\prod_a (t_a+2b_a k_a),\qquad t_a=T(W_a).
$$

Put $Q=x/(10Ar)$. Take any multiset of $r$ primes $q_a\in[Q,2Q]$, assigned in sorted order to the increasing $a$. Choose $0\le k_a<q_a$ making $t_a+2b_a k_a$ divisible by $q_a$. This is possible since $2b_a<Q$ eventually. Its positive quotient is less than $t_a/Q+2b_a<Q$, so factoring the final $T$ and retaining prime factors at least $Q$ recovers exactly the chosen multiset with multiplicities. Further $2\sum k_a\le4rQ$ so $c=(p-D)/A-2\sum k_a\ge2$. By the ordinary prime number theorem there are at least $(c_0 Q/\log Q)^r/r!$ multisets for some absolute $c_0>0$. As a result
$$
 \log|\mathcal J_p|\ \ge\ \log|\mathcal B_p|
 \ \ge\ \left(\frac{\lambda(1-\lambda)}{1+\tau}-o(1)\right)
 \frac{\log^2p}{\log\log p}.
$$
A single good class gives this for $\gg x/(\varphi(A)\log x)$ primes. Pools and tests available at arbitrarily large $x$ for fixed $\lambda,\tau$ approaching $1/2,0$ would therefore give a limsup of at least $1/4$. With just the eighth-moment criterion the corresponding constant is $(52/105)(53/105)=2756/11025$.

## Limitations and literature check

The original seed gives only $S_a=\{1/4\bmod a\}$, so none of these tests applies to it. Moreover, the [record bound](../round9/seeds.md) rules out a pool of $y^{1-o(1)}$ primes with a fixed positive power of distinct offsets per prime if every witness uses $o(\log y)$ spare vertices. To check the record hypothesis, positivity of $T(W)$ implies nonnegative balance. At a full root with $H(W)=a$ prime, exactly one child has count $a$ and the others have count one. Their balances are nonpositive, since a hare unit has no spare nodes. By the [full formulas](../round8/upper.md#1-local-computations) and the balance increment $2-r\le0$ at full nodes, this distinguished child retains the same $D_H$ residue modulo $a$ and has nonnegative balance. Follow it until reaching a spare root, as required. The second test needs $|S_a|\gg a^{12/65}$ at $\beta=6/65$ by Parseval. The $15/2$ test needs $|S_a|\ge a^{4/15-o(1)}$ by Hölder and Parseval. Larger trees are a genuine issue in applying these criteria.

Recent preprints checked include [Li on Harman's sieve](https://arxiv.org/pdf/2602.20917v6#page=1), [Li on multilinear weights](https://arxiv.org/pdf/2611.29075#page=1), [Stadlmann on smooth factors in bounded gaps](https://arxiv.org/pdf/2608.31126#page=1) and [Pascadi on well-factorable weights](https://arxiv.org/abs/2505.00653). Their advertised gains concern averages or weighted sums over moduli. I did not find a theorem among them controlling the specific prescribed class for a sufficiently sparse product family. In the [near-quarter regime for the unmodified construction](../round9/analytic.md#the-sparsity-obstruction-at-a-quarter) the target classes across all products have total expected mass at most $x^{1/2+o(1)}$, too small for a direct total error $O_C(x/\log^C x)$ even if the residues and weights were admissible. This does not rule out a new use of Harman's sieve. The literature search is targeted and the CGL bounds used here have not been independently reproved.
