# The quarter with at most two prime factors

**Rudik Rompich · Round eighteen · proposed proof for review**

Write $R(n)=\log^2 n/\log\log n$. Let $\mathcal B_n$ denote the set of positive tortoise counts with positive hare count and binary hare cut sum $n$ on words of multiplicity at most two. Completion embeds this set in the double-occurrence row $\mathcal J_n$. This restriction matters because composite rows themselves are cofinite.

**Claim.** For every sufficiently large $X$, at least $X^{1/2-o(1)}$ squarefree integers $n\in(X,2X)$ have the following properties simultaneously.

* Either $n$ is prime or $n=p_1p_2$ with both primes greater than $X^{1/5}$.
* At least $\exp((1/4-o(1))R(n))$ distinct elements of $\mathcal B_n$ are each at least that large.

With the proposed [Round 17 prime pools](../round17/prime-colors.md) one can replace the exponent $1/2$ by $(1+\delta)/2$ for every $0<\delta<\beta_-/3$, or use [the new transfer](transfer.md) for any $0<\delta<s_*(\beta_-)$. The basic assertion uses neither. By [the squarefree upper bound](../round8/multiplicity.md) the coefficient is sharp for both binary statistics on this set. The proof below does not require the quantitative input flagged in [Round 8](../round8/almost-primes.md). It gives no separation of the two possible factorizations.

## 1. A uniform sieve at the square root

Take $q=X^{1/2+o(1)}$ a product of distinct primes in $(y,2y]$ with $y\to\infty$, $y=X^{o(1)}$, and take any reduced residue $a$. We prove that $\gg X/(q\log X)$ integers in this class satisfy the first bullet. All error exponents below have fixed slack and are uniform as soon as $|\log q/\log X-1/2|$ is sufficiently small. Work with a fixed nonnegative smooth $f$ supported in $(1,2)$, bounded by one and of integral $I>0$. For $(d,q)=1$ put
$$
 r(d)=\sum_{n\equiv a\ (q),\ d\mid n} f(n/X)-\frac{XI}{qd}.
$$
For arbitrary coefficients of magnitude $X^{o(1)}$ supported on integers prime to $q$ we claim
$$
 \sum_{u\le X^{.495},\ v\le X^{.125}}\alpha_u\beta_v r(uv)
   \ll X^{.499}. \tag{1}
$$
The factorization is essential. Estimating each remainder separately loses too much at level $X^{.62}$.

### Proof of (1)

Use dyadic boxes $u\asymp U,v\asymp V$. Poisson summation on the remaining variable $n/(uv)$ gives
$$
 r(uv)=\frac{X}{quv}\sum_{h\ne0}
 \widehat f(hX/(quv))\,e_q(ha\overline{uv}),\qquad e_q(t)=e^{2\pi i t/q}.
$$
Bars denote inverses. Fix $\eta=10^{-5}$ and put $H=X^\eta qUV/X$. The terms with $|h|>H$ are negligible to arbitrary powers by rapid decay. If $H<1$ there is nothing left. Otherwise, on each signed dyadic box $|h|\asymp K\le H$, the smooth weight after extracting $X/(qUV)$ has all fixed-order derivatives in $u/U,v/V,h/K$ bounded independently of the scale. This follows from the rapid decay of each derivative of $\widehat f$. Partial summation in the three variables thus reduces the estimate to rectangular subsums with that weight removed.

For one such sum $S$, Cauchy in $u$ followed by expansion gives
$$
 |S|^2\ll X^{o(1)} U\left(UVK+q^{1/2}(VK)^2\right). \tag{2}
$$
Indeed, each phase difference has numerator $a(hv'-h'v)$ times the unit $\overline{vv'}$ modulo $q$. If $hv'=h'v$, there are at most $X^{o(1)}VK$ such quadruples by the divisor bound, and we use the trivial length estimate. Otherwise completion of the interval of units in $u$ costs
$$
 O\big(q^{1/2}\tau(q)\log(2q)\,(hv'-h'v,q)^{1/2}\big)
$$
by the [Weil bound for Kloosterman sums, Maynard, Lemma 10.4](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2/files/s6w924c97m#page=26). Here $U<q$ eventually, and the normalized Fourier coefficients of an interval have absolute sum $O(\log(2q))$ by the geometric series. The sum of the gcd weights off the diagonal is $\ll X^{o(1)}(VK)^2$. Group by the two products, each of size $O(VK)$ with $X^{o(1)}$ representations. For each divisor $d\mid q$ a nonzero multiple of $d$ in the difference has $O(VK/d)$ choices and each difference has $O(VK)$ pairs. Sum with weights $\sqrt d$.

After restoring the prefactor in Poisson summation, divide by $X/q$. The two terms from (2) cost at most
$$
 X^{o(1)}\left(\sqrt{H/V}+Hq^{1/4}/\sqrt U\right)
 \le X^{-.0025+\eta+o(1)}.
$$
For the second term use $Hq^{1/4}/\sqrt U=X^{\eta-1}q^{5/4}\sqrt U V$. Summing the logarithmically many boxes gives (1).

## 2. Weighted lower bound

Use the ordinary linear sieve with well-factorable remainder in [Lichtman, Theorem 2.10 and Definition 2.1](https://arxiv.org/pdf/2109.02851#page=8), due to Iwaniec. We use both signs of that theorem, without the later modifications to the upper weights. For clarity the sieve dimension condition holds uniformly. With $g(p)=1/p$ for $p\nmid q$ and zero otherwise, the product $V(w)=\prod_{p<w}(1-g(p))$ satisfies
$$
 V(w)/V(z)=\frac{\log z}{\log w}(1+O(1/\log w))\quad (2\le w\le z).
$$
Indeed Mertens' product theorem gives this before exclusions. The deleted primes have reciprocal sum $O(1/\log y)$ and none are deleted if $w>2y$ in the ratio. For thresholds a fixed positive power of $X$, $V(w)\sim e^{-\gamma_E}/\log w$.

Take $D=X^b,z=X^l,Y=X^v$ with
$$
 b=31/50,\qquad l=b/4=31/200,\qquad v=2/5.
$$
Set $M=XI/q$. Use only integers with no prime below $z$. Let $S$ be their total $f$-weight in the class and $S_p$ the part divisible by $p$. For any fixed small sieve error $\epsilon>0$ the lower sieve gives
$$
 S\ge\frac{2M}{\log X}\left(\frac{\log 3}b-O(\epsilon)-o(1)\right)
$$
since $s=4$ and $sf(s)=2e^{\gamma_E}\log(s-1)$ in the lower sieve for $2\le s\le4$, writing $f(s)$ here for the sieve function. The upper sieve on prime blocks gives
$$
 \sum_{z\le p<Y}(1-\log p/\log Y) S_p
 \le\frac{2M}{\log X}\left(\int_l^v \frac{1-t/v}{t(b-t)}\,dt+O(\epsilon)+o(1)\right).
$$

Here are details on applying the cited theorem.

* Its signed remainder is a sum of a bounded number (depending on $\epsilon$) of well-factorable convolutions. Take level $D=X^{.495}X^{.125}$ in the lower bound. In a dyadic block $P\le p<2P$ clipped to $[z,Y)$ take level $D/(2P)$ and split as $(X^{.495}/(2P)) X^{.125}$, with $2P\le 2Y$. Both factors grow. The prime weight convolved into the first sequence is divisor bounded. Since $p\ge z$ no sieving prime divides $p$. The upper sieve parameter $(b-\log(2P)/\log X)/l$ ranges strictly above one and at most three (choose blocks starting at $z$). Thus $sF(s)=2e^{\gamma_E}$ throughout. Replacing $\log(2P)$ by $\log p$ makes a uniform $o(1)$ change in the normalized factor. Prime partial summation then gives the integral.
* One may sieve with the full set of primes below $z$, taking density zero at primes of $q$. Remainders there vanish. Equivalently impose coprimality with $q$ on each convolution factor. Use the same weights for all sequences with fixed sieve primes and parameters. To implement the restriction to divisors of the sieving product, restrict both factors individually to its divisors and impose their mutual coprimality by Möbius inversion. For each common divisor $e$ in this inversion, write $u=eu_0,v=ev_0$ in the proof of (1). In the upper sieve apply the restriction before absorbing $p$ into the first factor, which is valid since $p\ge z$. The unit phase gains a fixed factor $\overline{e^2}$, and (2) now uses $U/e,V/e$ in place of $U,V$ while the frequency cutoff and outer prefactor use the original lengths. Each restored error therefore gains $e^{-3/2}$, summable over $e$. Empty boxes can be discarded. Sieve inequalities extend to nonnegative weights by integration of indicators, or by applying their pointwise majorant and minorant. The theorem centers at the actual total mass. Replacing that mass by $M$ or the block sum of $M/p$ costs at most the corresponding remainder at sieve divisor one times $X^{o(1)}$, by summing the divisor-bounded coefficients divided by their index. These initial errors also satisfy (1) with a singleton second sequence. Thus all remainder costs summed over blocks are $o(M/\log X)$.

On the sifted set give each integer the additional weight
$$
 w(n)=1-\frac1{\lambda_X}\sum_{z\le p<Y,\ p\mid n}(1-\log p/\log Y),
 \qquad \lambda_X=3-\log(2X)/\log Y.
$$
The limiting lower margin in units of $2M/(b\log X)$ is
$$
 B=\log3-\frac{\log(v/l)+(b/v-1)\log((b-v)/(b-l))}{3-1/v}>0.025 .
$$
The [exact check](quarter.py) uses rational bounds on logarithms. Taking $\epsilon$ sufficiently small leaves at least $0.07 M/\log X$ in signed mass for all large $X$.

Repeated prime factors among sifted integers cost $O(X/(qz)+\pi(\sqrt{2X}))$ by a naive count, which need not be negligible. Instead for $z\le p\le X^{1/3}$ use $O(X/(qz)+X^{1/3})$. For larger $p$, write $n=mp^2$, $m\le2X^{1/3}$. Each $m$ coprime to $q$ fixes at most $2^{\omega(q)}=X^{o(1)}$ square-root classes by CRT, each with $O(1+\sqrt X/q)=X^{o(1)}$ possibilities. The total is negligible even in absolute weighted mass since $|w|=O(1)$.

For squarefree $n$ with at least three factors the sum in $w$ is at least $3-\log(2X)/\log Y$, so such terms are nonpositive. For a semiprime with smaller factor $p\le X^{1/5}$ its term alone is at least $1/2>\lambda_X$. All remaining weights are at most one. This proves the desired lower count uniformly in the class.

## 3. Application and the parity issue

Take $y=\log X$ and $r=\lfloor\log X/(2\log y)\rfloor$. Choose any $r$ distinct primes in $(y,2y]$, possible by the prime number theorem. Their product $q=X^{1/2+o(1)}$ supplies a reduced class by [the standard construction](../round8/construction.md). Its base binary ratio is $O(ry)$ and the prime wraps there give both claimed bounds since $\log(X/(10qr))\sim(\log X)/2$. This proves the basic claim. For the strengthened count use the proposed pool at this same scale, which excludes only a vanishing proportion of primes. The CRT gives at least $y^{\delta r}$ disjoint classes and the [general wrap proof](../round17/prime-products.md#3-a-bound-for-overlaps) works on each. There is no need to count overlaps across different moduli.

Here is a sufficient test aimed at prime rows. Use the same $q$ and any nonempty collection of $K$ attainable reduced classes above. Write $\mathcal L(n)=(-1)^{\Omega(n)}$. If over their union
$$
 \sum_{\substack{X<n<2X,\ P^-(n)\ge z\\ n\bmod q\ \text{in the collection}}}
 f(n/X)w(n)\mathcal L(n)\le 0.06 KM/\log X, \tag{3}
$$
then $\gg KM/\log X$ **primes** have the quarter conclusion. Indeed subtract this sum from the lower bound for the sum with weight $w$ before discarding nonpositive weights. Even numbers of factors cancel. Squarefree odd numbers of factors at least three contribute nonpositively, and squares or other repetitions are negligible. Each prime contributes at most two. This test permits some positive bias and only asks for one collection along an unbounded sequence to obtain the prime limsup. We have no bound proving (3). Estimating (1) with coefficients depending on the parity of the remaining factor would break the Poisson argument.

The opportunity is to exploit the actual CRT classes when estimating (3). The count at two factors alone cannot be read as a lower bound at one factor. No novelty claim is made about the standalone almost-prime sieve. For comparison see the [2026 Mathematika paper on the least almost-prime](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/mtk.70080). Here we need a count in a prescribed interval and restrict the smaller factor.
