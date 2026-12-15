# Full growth of normalized records at logarithmic order

**Rudik Rompich · proof draft for review**

Let $\alpha$ be the exponent in the [restricted-path growth theorem](../round14/pressure.md). Write $J_k(Y)$ for the number of distinct normalized records of order $k$ with
$$
 Y/2<H\le Y,\qquad \gcd(H,D)=1
$$
from restricted histories. As in [the sign-change result](../round15/rigidity.md), equivalence means agreement through degree $k$ at one up to multiplication by an integer power of $z$. Then an absolute $C$ suffices for
$$
 J_{\lceil C\log Y\rceil}(Y)=Y^{\alpha+o(1)}. \tag{1}
$$
The lower bound holds even with a common final ordinary shift at least $\exp(\sqrt{\log Y}/2)$. In particular the reciprocal mass on that interval is $Y^{\alpha-1+o(1)}$. This is a growing-order estimate. It does not prove fixed-order rigidity or a power excess at fixed order.

## 1. A bounded initial degree

Take $u$ maximizing $Z_\alpha(u)$ in the [growth theorem](../round14/pressure.md#1-statement), $z=(1-u)^{-1}$, $K=z-1+z^{-1}$. Write $w_{s,d}=z^{s+1}K^d/u$. The choice of $u$ stays fixed. For each fixed $1<\sigma<\alpha$ a finite shift cutoff has sum of $w_{s,d}^{-\sigma}$ larger than one, since $Z_\alpha(u)=1$ and every weight exceeds one.

Apply the [stopping and restoration argument](../round14/pressure.md#5-coprime-lower-bound) at
$$
 X=Y\exp(-\sqrt{\log Y}).
$$
It gives at least $Y^{\sigma-o(1)}$ incomparable stopped paths from $P_0=z^2+z^3$, each allowing a restoration by ordinary lifts to a unit record of count at most $X$. Before restoration the product of the letter weights is at most $X$ by the stopping threshold. Therefore **every stopped polynomial** has degree at most
$$
 3+\sum(s+d+1)\le 3+\frac{2\log Y}{\log z}. \tag{2}
$$
This estimate is uniform as $\sigma$ approaches $\alpha$, even though the cutoff size need not be.

The [elementary restoration](../round11/sieve.md#4-restoration-lemma) uses $O((\log Y)^{1/4})$ ordinary steps with shifts at most $\exp(O((\log\log Y)^2))$. Thus there are $Y^{o(1)}$ possible lists. Choose one restoration per path and retain a largest class with a common list. The restored polynomials have degrees bounded by $R=\exp(O((\log\log Y)^2))$.

## 2. One last common shift

By grouping the restored counts into $O(\log Y)$ intervals $[B,5B/4)$, retain $Y^{\sigma-o(1)}$ paths in one such interval. For a restored input of count $h$, mean exponent $\mu$ and variance $v$, choose the final ordinary shift $s$ in
$$
 3Y/(5B)\le s\le 7Y/(10B).
$$
Here $B\le X$ and $R^2=o(Y/B)$. The output count $h(s+\mu)$ belongs to $(Y/2,Y]$. It is possible to keep the output a unit on a fraction at least $\gg(\log Y)^{-2}$ of the integer shifts for each input. Indeed for the positive determinant $N=h^2 v\le Y^2R^2$, avoid one class modulo each prime dividing $N$ outside $h$, as in the [restoration lemma](../round11/sieve.md#4-restoration-lemma). The elementary Bonferroni estimate there applies with $n=\lceil\log Y\rceil$, since the interval length is $\gg\exp(\sqrt{\log Y})$ and the number of primes is $O(n)$. Averaging gives a single shift working for $Y^{\sigma-o(1)}$ paths.

The output mean is
$$
 \frac{s+\mu+3}{2}+\frac{v}{2(s+\mu)}.
$$
As $s$ is fixed, this ranges over an interval of length $O(R+1)$. Retain a largest subclass with common integer part of the mean. There are still $Y^{\sigma-o(1)}$ paths, and normalized agreement through any positive order now implies exact agreement through that order. Indeed the aligning integer is the difference of the means.

## 3. Why the large shifts cost no extra order

Two distinct stopped polynomials differ by the [full polynomial decoding](../round11/sieve.md#1-paths-and-orders-modulo-primes). The ordinary lifts of their common suffix act on $F=P/z$ by sending $z^j$ to $z+\cdots+z^{j+s+1}$. On a difference this amounts to translating indices, taking tail sums and truncating on the left. A nonzero difference stays nonzero by its highest term. The number of sign changes cannot increase, since reading the coefficients backwards, each new sign of the partial sums requires an entry of that sign.

By (2) the initial number of sign changes is bounded by $3+2\log Y/\log z$. A nonzero polynomial with at most $k$ changes of sign cannot vanish at one through order $k$, by the [sign test](../round15/rigidity.md#1-equal-doubled-counts). Thus any fixed $C>2/\log z$ suffices for all sufficiently large $Y$, independently of $\sigma$. This proves the lower bound in (1) by sending $\sigma$ to $\alpha$. The upper bound counts all restricted histories.
