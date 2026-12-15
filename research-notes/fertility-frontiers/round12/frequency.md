# More large prime rows than the original formula can reach

Use $R(x)=\log^2 x/\log\log x$, $K(x)=2^{\log^* x}$ and $\rho(c)=(1-\sqrt{1-4c})/2$. Here is a quantitative consequence of [the recursive construction](typical.md).

**Proposed theorem.** For every fixed $0<c<35/144$ there is $\kappa_c>0$ such that for all sufficiently large $X$, at least
$$
 X^{1-\rho(c)+\kappa_c/K(X)} \tag{1}
$$
primes $p\in(X,2X]$ satisfy $\log|\mathcal B_p|\ge cR(p)$ and $\log M(p)\ge cR(p)$. Using the smooth-modulus estimate of the [Chen–Gupta–Li preprint, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3), this extends to each fixed $0<c<221/900$. Neither endpoint is asserted.

The gain in the exponent tends to zero. Nevertheless, for each such $c$, all but a vanishing proportion of the primes satisfying these inequalities must use witnesses outside the original [round 8 formula](../round8/construction.md) to attain this height. Indeed put $t=\log X$, $l=\log t$, $m=\log l$. The [single-level upper proof](../round9/analytic.md#upper-bound-independent-of-any-prime-distribution-theorem) actually gives
$$
 \#\{X<p\le2X:\log M_E(p)\ge cR(p)\}
 \le X^{1-\rho(c)+O_c(m/l)}. \tag{2}
$$
To track the error there, the tuple size $r$ is $\asymp_c t/l$ and the product $A$ has $\log A\ge\log(r!)\ge rl-O_c(rm)$. Thus $u=rl/t$ satisfies $u(1-u)\ge c-O_c(m/l)$ by the bound $r\log(6p/A)$ on log height. This gives $u\ge\rho(c)-O_c(m/l)$, and the same reciprocal-weight estimate $(2X)^{1/l}(1+l)^r/r!$ in that proof is $X^{-u+O_c(m/l)}$. Summing over $r$ gives (2). Since $m/l=o(1/K(X))$, its upper bound is negligible compared with (1). This comparison is only with the specified single-level construction. It does not give a larger constant for the limsup.

## 1. A quantitative supply of small prime labels

Use $W(y)$, $S_a^{\rm pr}$ and the [two-lift transfer](../round11/prime-transfer.md#a-stronger-transfer-by-two-successive-lifts). Here $W$ sums the number of distinct feasible unit residues at count $b$, divided by $b$, for $2\le b\le y$. For prime $a$, the set $S_a^{\rm pr}$ additionally requires a unique final maximum above a nonempty positive prefix for both rules. We may restrict to the labels with coinciding hare and tortoise series in the following argument. Indeed the labels in [typical.md](typical.md#1-the-invariant-and-the-cost-recurrence) have this property and both transfers use only ordinary padding, joins and fresh lifts. Write $V(y)$ for the corresponding restricted reciprocal mass with length at most $2b$. Thus each integer $b$ contributes at most one in weight, since even all its residues would contribute only $b/b$. For $y\ge2$ the [word $12$](../round8/construction.md) has both series $z^2+z^3$, so $b=2,D=5$ gives $V(y)\ge1/2$. Then
$$
 \log V(y)\gg (\log y)/K(y). \tag{3}
$$
Take $U=c_0\log y/K(y)$ with $c_0>0$ sufficiently small in (1)–(2) of typical.md. Then $F(U)\le\log y$ by monotonicity of $K$, and all those labels qualify by the spare-root length estimate. In particular $V(y)\ge e^U$.

Fix the parameter $\epsilon=1/2$ in the two-lift transfer, use the classical exponent $12/5$, and put
$$
 Y=y^{5/2}V(y),\qquad z=Y^{12/5}y^{1/2},\qquad
 E_y=\exp(\log y/\log\log y).
$$
At least $z E_y^{-O(1)}$ primes $a\in(z,2z]$ each have at least $V(y) E_y^{-O(1)}$ distinct offsets from the restricted labels. Here are the quantitative details to justify this use of the earlier result.

* Every divisor-count loss on integers of size $y^{O(1)}$ is $E_y^{O(1)}$. For instance primes below $\sqrt{\log y}$ cost at most $(1+O(\log y))^{\sqrt{\log y}}$ in the divisor function. The remaining prime factors have total multiplicity $O(\log y/\log\log y)$. This controls the loss in keeping one reduced fraction per representative and both determinant bounds.
* The first sieve costs at most a fixed power of $\log y$, and the exceptional conductor deletions are negligible compared with its survivors. The fixed-margin explicit formula gives a constant times $z/(q\log z)$ primes for each retained modulus $q$, with no rate required on its little-oh error. Both removed collision counts have a fixed power margin in $y$. Thus the sum of distinct final residue counts is at least $z V(y) E_y^{-O(1)}$.
* The second moment in (4) there costs at most $z V(y)^2 E_y^{O(1)}$, since the only varying losses are the divisor bound and a logarithm. Discard primes contributing less than half the above lower bound divided by $2z$ per prime and apply Cauchy. This proves the claim.

Set $h=1/\sqrt m$. Choose the first integer $y$ with $z\ge t^{1+h}$. Consecutive $z$ have bounded ratio because $V$ increases by at most one per integer and $V\ge1/2$. Thus $\log z=(1+h)l+O(1)$ and $\log y\asymp l$. Write $\mathcal P$ for the prime pool just obtained, and $S_a$ for its supplied offsets. For some absolute $c_1>0$ and large $X$,
$$
 |\mathcal P|\ge t\exp(hl/2),\qquad
 \min_{a\in\mathcal P}\log|S_a|\ge c_1 l/K(X). \tag{4}
$$
Indeed $\log E_y=O(l/m)$ and $K(X)=m^{o(1)}$. The latter follows by stripping three logarithms and using $\log^* m=o(\log m)$.

## 2. A uniform estimate near real part one

We need a short fixed-modulus bound because $h$ goes to zero. For fixed $0<\lambda_0<1/2$ take $\delta>0$ with $2\lambda_0+4\delta<1$, $0<\nu<\delta/4$ and $q\le X^{\lambda_0}$. Write $M=\lfloor X^{\lambda_0/2+\delta}\rfloor$. There exists a fixed $w_0>0$ such that for $0\le w\le w_0$ the number of nonprincipal characters modulo $q$ with a zero at $\Re s\ge1-w$, $|\Im s|\le X^\nu$, is at most
$$
 X^{(2\lambda_0+4\delta)w}(\log X)^{O(1)}. \tag{5}
$$
Here each character is counted just once. The following proof includes the dependence needed in the shrinking strip.

Use the classical [Pólya–Vinogradov bound](https://personal.science.psu.edu/rcv4/568s20/568chapter9.pdf#page=24) $O(\sqrt q\log(2q))$ for incomplete sums of any nonprincipal character modulo $q$. For clarity, in the primitive case finite Fourier inversion gives coefficients of magnitude at most $1/\sqrt q$ by the Gauss sum identity. Summing the geometric progression bound $O(q/\min(j,q-j))$ at nonzero frequencies gives the stated estimate. In the induced case with conductor $d$, inclusion-exclusion for the extra prime divisors costs at most $2^{\omega(q/d)}\le2\sqrt{q/d}$ multiplying the primitive bound.

For each such character choose one zero $s=\beta+i\gamma$. Partial summation of the remaining Dirichlet series gives
$$
 \left|\sum_{n\le M}\chi(n)n^{-s}\right|\ll X^{\lambda_0/2+\nu}M^{-1+w}\log X .
$$
Multiply by $\sum_{n\le M}\mu(n)\chi(n)n^{-s}$ of magnitude at most $O(M^w\log X)$, where $\mu$ here is the Möbius function. For sufficiently small fixed $w_0$ the product is $o(1)$ uniformly. Its constant term is one and all coefficients at $2\le n\le M$ vanish. The remaining coefficients before the character twist are the same $a_n$ for all characters, with $|a_n|\le d(n)$, the divisor count. On one of $O(\log X)$ dyadic intervals $N<n\le\min(2N,M^2)$, $N\ge M$, we must have
$$
 \left|\sum a_n\chi(n)(n/N)^{-s}\right|\gg N^{1-w}/\log X.
$$

For a fixed interval let $J$ be the number of characters assigned to it. The vectors with entries $\chi(n)(n/N)^{-s}$ have squared norm $O(N)$ and pairwise inner products $O(\sqrt q X^\nu\log X)$ by partial summation and Pólya–Vinogradov on the nonprincipal quotient character. The Gram matrix therefore has norm at most a constant times $N+J\sqrt q X^\nu\log X$ by its row sums. Since $\sum_{n\le2N}d(n)^2\ll N\log^3(2N)$ (use $d(n)^2\le d_4(n)$ and sum over four factors), we get
$$
 J N^{2-2w}/\log^2 X\ll N\log^3 X\,(N+J X^{\lambda_0/2+\nu}\log X).
$$
Shrink $w_0$ until $(\lambda_0/2+\delta)(1-2w_0)>\lambda_0/2+\nu$. The term involving $J$ on the right is absorbed. Summation over the intervals, using $N\le M^2$, proves (5).

## 3. The selected product

Take $\lambda=\rho(c)+3h$, $r=\lfloor\lambda t/\log z\rfloor$ and sample $r$ distinct primes uniformly from $\mathcal P$. Write $A$ for their product. Uniformly $\log A=\lambda t+O(t/l)$. Use a fixed $\lambda_0$ strictly between $\rho(c)$ and $1/a_0$, where $a_0=12/5$ classically or $30/13$ with CGL. Thus $A\le X^{\lambda_0}$ eventually. Fix $\delta,\nu,w_0$ as in Section 2 with $\nu<1/100$, $a_0(\lambda_0+\nu)<1$ and $\lambda_0+\nu<1/2$.

We claim that for some such $A$ every reduced class contains $\gg X/(A\log X)$ primes in $(X,2X]$. Use the [smoothed explicit formula and conductor deletions](../round9/analytic.md#checking-the-analytic-input-and-closing-a-uniformity-issue) with height $X^\nu$. In this pool a specified set of $j$ primes is included with probability at most $(r/|\mathcal P|)^j\le\exp(-jhl/2)$. By the [log-free estimate, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) the number of primitive zeros through conductor and height $X$ with $1-\Re s\le w$ is $O(X^{9w})$.

* For conductors $1<d\le X^\nu$ discard products divisible by a conductor with such a zero for $w\le\eta=hl/(100t)$. This costs $O(\exp(9hl/100-hl/2))=o(1)$ of the products. Through height $X^\nu$ the same log-free bound on the remaining small conductors is $O(X^{9\nu w})$. Summing the weights $X^{-w}$ on bins of width $1/t$ from $\eta$ costs $O(\exp(-(1-9\nu)\eta t))=o(1)$.
* For larger conductors dividing $A$, at least $\nu t/(2l)$ prime factors are necessary since $\log(2z)\le2l$. The inclusion probability is at most $\exp(-\nu h t/4)$. Discard products having such a conductor with a zero at $w\le\xi=\nu h/100$, costing $O(\exp(9\xi t-\nu ht/4))=o(1)$.
* For $\xi<w\le w_0$ apply (5) to characters modulo $A$. Each character has $O(X^\nu\log X)$ zeros through the chosen height, but the sum of absolute Mellin weights over them is only $O(\log X)$ by rapid decay and dyadic zero counting. In bins of width $1/t$ ending at or below $w_0$ (shorten the last bin if needed), the total normalized error is bounded by $(\log X)^{O(1)}\exp(-(1-2\lambda_0-4\delta)\xi t)=o(1)$.
* On $[w_0,1/2]$ use the [classical bounds (1.4)–(1.5), or CGL Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3). At each fixed $w<1/2$ the cumulative count is at most $X^{a_0(\lambda_0+\nu)w+o(1)}$. The CGL smoothness condition holds since $2z<X^\nu$. At $1/2$ use ordinary zero counting. A finite sufficiently fine fixed mesh now suffices, as in round 9.

The remaining terms are negligible by the same explicit formula, since $\lambda_0+\nu<1/2$. The prime number theorem for the principal character gives the claimed lower bound.

## 4. Counting rows

With this single product, CRT yields $\prod_{a\mid A,\ a\ \mathrm{prime}} |S_a|$ distinct reduced classes, using residues $(A/a)D_a\bmod a$. By (4) there are at least $\exp(c_2 t/K(X))$ for a constant $c_2>0$ depending on $c$. Their prime sets are disjoint. Hence the number of primes is at least
$$
 \exp(c_2 t/K(X))\, X/(A\log X)\gg X^{1-\rho(c)+c_2/(2K(X))},
$$
up to an absolute fixed multiplier in the first lower bound, because $h=o(1/K(X))$. For each prime apply the [large-prime wrap count](../round10/analytic.md#from-the-tests-to-a-prime-row) at $Q=X/(10Ar)$. The representatives have binary sums $O(a^2)$ and positive full and truncated tortoise counts at most $a$ because the series coincide and the counts come from a fresh lift. Both the log cardinality and log height are at least
$$
 r\log Q-O(r\log\log Q+r\log(2r))
 \ge R(p)\left(\frac{\lambda(1-\lambda)}{1+h}-O_c(1/l)\right).
$$
For the coefficient, $3(1-2\rho(c))-c>0$ since $\rho(c)<13/30$. Thus $\lambda=\rho(c)+3h$ gives a strictly positive margin of order $h$ above $c$ for all sufficiently large $X$. This proves (1) with a possibly smaller $\kappa_c$.

## 5. The typical size of the original formula

There is a sharper comparison at typical scales. For every fixed $B>0$, except for $O_B(X/t^B)$ primes $p\in(X,2X]$,
$$
 \log |E_p|\asymp_B\log M_E(p)\asymp_B t^{3/2}/\sqrt l . \tag{6}
$$
Here $E_p$ is precisely the [original single-level set](../round9/analytic.md#a-frequency-theorem), including its allowed **composite** odd labels. Write $E_n$ for the same formula at a general positive integer $n$. In the lower bound there are at least $\exp(c_B t^{3/2}/\sqrt l)$ values each at least as large. In particular the lower bound for typical unrestricted rows in [typical.md](typical.md) exceeds the typical single-level log height by a factor tending to infinity. This result uses neither CGL nor estimates on zeros.

### Upper bound

Put $L=\sqrt{tl}$ and $R=t/L$. In a prime event the $r$ labels are pairwise coprime, by reduction of the defining congruence at a shared prime. They have product $A\le 2X$. Each unordered tuple contributes at most $3X/A$ possible primes. For $s=1/L$ the sum of $1/A$ for allowed tuples of size $r$ is at most
$$
 \frac{(2X)^s}{r!}
 \prod_{q\ \mathrm{prime}}\left(1+\frac r{q^{1+s}-1}\right).
$$
Indeed a positive power of each prime can be assigned to only one of the $r$ ordered bins, and all valid tuples have $r!$ orderings. For $q\le r$ the product is at most $\prod_{j=1}^{r-1}(1+r/j)\le4^r$. For $q>r$ it is at most
$$
 \left(\prod_{q>r}(1-q^{-1-s})^{-1}\right)^r
 \le\left(\frac{C L}{\log r}\right)^r.
$$
Here $\zeta(1+s)\le1+L$ and the Euler product through $r$ dominates $\sum_{j\le r}j^{-1-s}\gg\log r$ uniformly for $2\le r\ll t$, as $s\log r=o(1)$. For $r\ge C_0R$ with large enough absolute $C_0$, the factorial gives a bound
$$
 \exp(R+o(1))\left(\frac{4eC L}{r\log r}\right)^r
 \le \exp(R+o(1))\,2^{-r}.
$$
Summing proves that $O(Xe^{-c_3 R})$ primes admit any such tuple, for some $c_3>0$. All smaller tuples give $\log T\le r\log(6p/A)=O(tR)$. This proves the upper bound.

The same argument at $r\gg_B t/(lK(X))$ gives $O_B(X\exp(-c'_B t/K(X)))$ exceptional primes for any fixed positive implicit lower constant on $r$. Indeed the parenthesized ratio is then $O_B(K(X)\sqrt{l/t})$, whose logarithm is at most $-l/3$ eventually. Thus even reaching the typical unrestricted lower threshold with the original formula is rare.

### Lower bound

Take $D_0=B+20$. Use all labels
$$
 a=P v,\qquad e^{2L}<P\le e^{3L}\text{ prime},\qquad
 1\le v\le e^L,\quad p\mid v\Longrightarrow p>t^{D_0}\quad(p\text{ prime}).
$$
Each representation is unique. The [prime number theorem](https://mathweb.ucsd.edu/~jverstra/261b-part7.pdf#page=4) and partial summation give $\sum 1/P\asymp1$. Also the reciprocal mass of these $v$ is $\gg_B L/l$. To see this, factor each positive integer through $e^L$ into its part supported at primes $\le t^{D_0}$ and its remaining rough part. The harmonic sum $\ge L$ is at most the desired rough sum times $\prod_{p\le t^{D_0}}(1-1/p)^{-1}\ll_B l$. For the last estimate compare the product through $Z=t^{D_0}$ to $\zeta(1+1/\log Z)\le1+\log Z$. The logarithmic difference on these factors is at most $(\log Z)^{-1}\sum_{p\le Z}\log p/(p-1)=O(1)$ by partial summation and the prime number theorem.

Thus $W_*=\sum_a1/a\gg_B R$. Under sampling proportional to $1/a$ each prime $p$ divides the label with probability $O(1/p)$ if $p>t^{D_0}$ and zero otherwise. For $v$, divide out one copy of $p$ and bound the remaining reciprocal sum by the original one. For $P$ use its total reciprocal mass. Each label has $O(L)$ prime factors. Choose $r=\lfloor c_B R\rfloor$ with $c_B>0$ small enough that $W_*\ge4r$ and $4rL\le t/100$. Among $2r$ independent draws the chance of any shared prime is $O(r^2 L t^{-D_0})\ll_B t^{-B-16}$.

For a coprime collection $I$ of $r$ labels write $A_I=\prod a$, $D_I=\sum (A_I/a)(a^2+6a+1)/4$. Then $A_I\le X^{1/100}$, and **the product and residue determine the entire collection**. The prime factors of $A_I$ greater than $e^{2L}$ are exactly the markers $P$. For each one,
$$
 4D_I\equiv A_I/a\pmod P,\qquad
 v\equiv (A_I/P)(4D_I)^{-1}\pmod P.
$$
This determines $v$ exactly since $1\le v<P$. Consequently the [outer second moment](typical.md#4-the-outer-second-moment-with-multiplicities) works here with same-auxiliary-prime multiplicity one. Indeed the unordered coprime collections have weight at least $W_*^r/(2r!)\ge2^r$, and the shared-prime probability across independent collections is $O_B(t^{-B-16})$ by conditioning. With the same extra prime $q\in(X^{1/10},2X^{1/10}]$ the probability of no event is therefore $O_B(t2^{-r}+t^{-B-15}+X^{-1/2})$ among all integers through $2X$. The argument for the larger endpoint changes only the rounding constants.

For $X<n\le2X$ in an event, the [wrap construction](typical.md#5-producing-distinct-values) now uses only standard seeds, including the extra prime, so every factor is exactly $a+4k$ as required in $E_n$. It gives at least $\exp(\Omega_B(rt))$ distinct values each at least that large. In particular this holds on the claimed prime set. Since $rt\asymp_B t^{3/2}/\sqrt l$, this completes (6).
