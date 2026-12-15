# When additional factors make coprimality rare

Use the [side-factor construction](../round11/survival.md), starting at $P_0=L(B_4)$ and allowing **all** legal shifts, including those used during restoration. At each step independently choose any letter of [the restricted alphabet](pressure.md#1-statement) and
$$
 R=\prod_{2\le j\le24,\ j\ne6} B_j^{m_j},\qquad
 B_j=z^2+\cdots+z^{j+1},\qquad 0\le m_j\le4.
$$
Apply $P\mapsto L(z^s K^d R P)$ with $L(f)=z^2(f(z)-f(1))/(z-1)$. Let $A(Y)$ count histories through $H\le Y$ and $A_1(Y)$ those also satisfying $\gcd(H,D)=1$.

**Theorem.** For sufficiently large $Y$,
$$
 A(Y)\gg Y^{106/75},\qquad Y^{134/95}\ll A_1(Y)\ll Y^{127/90+o(1)} .
$$
Thus $A_1(Y)/A(Y)\le Y^{-1/450+o(1)}$. This differs from the [subpower loss](pressure.md) without side factors. Each counted history gives a distinct full polynomial by [decoding](../round10/polynomials.md#reading-a-step-backwards). The absence of a shift cap does not change that argument. The lower bound for $A_1$ uses a final fresh maximum and degree $Y^{o(1)}$.

## 1. A weighted upper bound

Let $e_p(j)=p^{\nu_p(j)}-1$ and $e_p(R)=\sum_j m_j e_p(j)$. These are the orders at one modulo $p$ of $B_j$ and $R$. One lift decreases the order of its input by at most one, and $K(1)=1$. Hence the final order is at least $\sum_i(e_2(R_i)-1)$. Coprimality requires final order at most one. For $0<r<1$ every coprime history therefore has weight
$$
 \prod_i r^{e_2(R_i)-1}\ge r .
$$
This inequality uses only the prime two.

Write $w_i=w_{s_i,d_i}R_i(z)$ for the evaluation weights. The corresponding one-step sum, including the extra weight, is
$$
 Z_{\sigma,r}(u)=\frac{Z_\sigma(u)}{r}
 \prod_j \sum_{m=0}^4 \left(B_j(z)^{-\sigma}r^{e_2(j)}\right)^m . \tag{1}
$$
If its maximum is below one, the weighted sum of $H^{-\sigma}$ over histories through $Y$ is $Y^{o(1)}$. Here are the changes required in the [block argument](pressure.md#2-a-lower-estimate-for-the-cost-of-a-block).

* Include each $B_j$ as an independent elementary factor in $A_i$. Under the tilt its degree distribution is a mixture of those of $z^a$ for $2\le a\le j+1$, with weights proportional to $z^a$. Its mean lies between $2u/(1-u)$ and $25u/(1-u)$, and its second moment is $O(u)$ for $0<u\le1/2$. The zero probability is $j/B_j\ge(1-u)^{25}$, so its negative logarithm is bounded by a constant times the mean. The total extra mean per letter is at most $2200u/(1-u)$. Take $1/(M+3000)$ for the lower endpoint of the tilt interval. The forced suffix may overshoot the desired mean by at most 25. All bounds in the block lemma persist with new absolute constants.
* Multiply each inverse power by its extra weight before summing. Each grid point now costs at most the maximum of (1). Replacing a medium shift by two leaves its weight unchanged in the extra factor. At a large position sum also over the fixed finite side choices at a bounded additional cost. The single-step count ratio is at least $s+2$, since the product has nonnegative coefficients and $R(1)\ge1$. This proves the weighted assertion by the same partition into intervals of log shifts.

The [certificate](side.py) gives $\max Z_{127/90,11/12}<1$. Dividing the weighted estimate by $r$ proves the upper bound for $A_1$.

## 2. The two supplies of paths

At $u=41/1000$ and $r=1$ the sum (1) exceeds $1.002$ at $\sigma=106/75$. Truncate the shifts at a sufficiently large fixed cutoff retaining a sum greater than one. Stop as in [the evaluation proof](pressure.md#5-coprime-lower-bound), with $V=Y$ and no restoration. The probabilities of the stopped prefixes are $O(Y^{-\sigma})$, proving the first lower bound.

For coprime histories take $u=9/200$, $r=917/1000$ and $\sigma=134/95$. Give each step probability proportional to $w_i^{-\sigma}r^{e_2(R_i)-1}$. The following bounds are [certified](side.txt):
$$
 Z_{\sigma,r}>1.0005,\qquad 0.998<\mathbb E e_2(R)<0.9999,\qquad
 \max_{p>2}\mathbb E e_p(R)<0.9 .
$$
Truncate the shifts at a fixed cutoff large enough to keep the strict first inequality. The other two are unchanged because (1) factors. Writing $Z'$ for the truncated sum and $\mathcal H$ for the entropy in natural units gives
$$
 \mathcal H-\sigma\mathbb E\log w
 =\log Z'+(1-\mathbb E e_2(R))\log r>0
$$
since $1.0005^{500}r>1$.

The [survival proof](../round11/survival.md#2-deterministic-drift-between-nonzero-evaluations) now applies. Explicitly replace the drift $1/25$ by $1/20000$ in its interval estimate and the forty threshold reductions. The bounded independent variables have mean slack exceeding this drift at each relevant prime, so the same exponential tail proof works. With shift cutoff $M$ use $D_0=M+3000$ as degree bound for step multipliers and replace $96+2$ in the denominator by $M+2$. Its degree is then at most $(2D_0+110)J$ as required there. The two shifts 2 and 3 still have positive conditional probabilities and all thresholds remain $n^{1/4-o(1)}$. Thus with probability tending to one the orders at all primes are at most $2\lceil n^{1/4}\rceil$ after $n$ draws. The elementary restoration of Section 5 there preserves the exponential rate, and the entropy argument of Section 6 gives the claimed lower bound.

## 3. Verification and consequence

Run the [exact checks](side.py) with Python 3. For the upper bound use $Z_\sigma\le2u^{\sigma-1}$ up to $1/4096$ and bound the additional factor by its value at zero. On each remaining interval combine the [restricted interval bound](pressure.md#6-numerical-certificate-and-scope) with the additional factor at its left endpoint. For the means each exponent $m_j$ has weights proportional to $1,t,\ldots,t^4$ for $t=B_j^{-\sigma}r^{e_2(j)}$. Its expectation increases with $t$ by differentiation (the derivative with respect to $\log t$ is the variance), so outward rounding encloses all means.

The [projection lemma](../round11/projection.md#1-one-fewer-coefficient) applies also to this family. For example a bound $O(Y^\gamma)$ on matching normalized triples within the constructed coprime subfamily, for some $\gamma<2(134/95)-1=173/95$, would imply positive power growth of $W$. Indeed Cauchy gives at least $Y^{\min(134/95,268/95-\gamma)-o(1)}$ distinct classes. The larger threshold comes with a different collision problem because side products can vary.
