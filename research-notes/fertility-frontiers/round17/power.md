# Fixed order suffices for a power of unit residues

**Rudik Rompich · Round seventeen · proposed proof for review**

For a word with multiplicities at most two let $H,T$ count hare and tortoise preimages. Write $P$ for its hare cut polynomial in $z=1/(1-u)$ on the families below. Then $b=P(1)=H$ and $D=P'(1)$ is the linear cut coefficient in $u$. A unit record requires $\gcd(b,D)=1$. A normalized record of order $k$ is the Taylor polynomial through degree $k$ at $z=1$, identified up to multiplication by an integral power of $z$ and truncation. At order one it is exactly $(b,D\bmod b)$.

Let $W(y)$ be the sum of $1/b$ over distinct unit records of order one with $2\le b\le y$, $T>0$, length at most $2b$. Write $V(y)$ for the same sum restricted to words whose two cut series coincide. Throughout we use the word operations and positivity statements in the [cut polynomial construction](../round10/polynomials.md#the-family) and [completion argument](../round8/construction.md).

## Results

For each sufficiently large $Y$, count normalized unit records with $Y/2<H\le Y$ and a unique final maximum above a nonempty positive prefix for both rules. In each assertion the order is **fixed independently of $Y$**.

* In the restricted family of [Round 14](../round14/pressure.md), for every $1<\sigma<\alpha$ there is $k=k(\sigma)$ giving at least $Y^\sigma$ distinct records of order $k$. Since the full history count is $Y^{\alpha+o(1)}$, this identifies the supremum over fixed orders of the lower growth exponents as $\alpha$. It improves the [logarithmic order](../round16/orders.md) needed previously to approach this exponent.
* With the side factors of [Round 11](../round11/survival.md), at some fixed order the number is at least $Y^{176/125}$. Using only ordinary letters and common cut series it is at least $Y^{32/25}$ at some fixed order.
* Consequently there is an absolute $\xi>0$ with
$$
 W(y)\ge V(y)\ge y^\xi
$$
for **all sufficiently large** $y$. Even the restricted family alone supplies a positive power for $W$. Neither of the preceding excess exponents $51/125,7/25$ is asserted at order one.
* Put $R(X)=(\log X)^2/\log\log X$. For each $B>0$ there exists $c_B>0$ such that, outside $O_B(X/(\log X)^B)$ integers $m\le X$, the double-occurrence row $\mathcal J_m$ contains at least $\exp(c_B R(X))$ distinct tortoise counts each at least that large. They already occur in the binary-cut subset $\mathcal B_m$. This removes the [remaining denominator](../round16/logarithm.md). In particular it applies to almost all primes. The coefficient $1/4$ on prime rows remains a separate question.

The proof below uses the [analytic separation argument](separation.md). A second approach to the inventory question uses [projections along a moment curve](roots.md). Neither requires a bound on all collision pairs in the original census.

## 1. The entropy requirement

Fix a finite law $p$ on regular letters $(s,d,R)$ as in the [separation lemma](separation.md). We require the conditional shift and prime-order hypotheses of [the block construction](survival.md#1-a-distribution-on-fixed-length-blocks), and at some fixed evaluation point $u_0\in(0,1)$ we require
$$
 \mathcal H(p)>\sigma \ell,\qquad \ell=\sum p_i\log W_i(u_0),\qquad
 W_i=z^{s_i+1}K^{d_i}R_i/u .
 \tag{1}
$$
Here $\mathcal H$ is entropy in natural units, $K=1+u^2 z$, $R=\prod B_l^{m_l}$, $B_l=z^2+\cdots+z^{l+1}$. We distinguish the individual weights $W_i$ from the inventory $W(y)$ by their subscripts.

**Restricted law.** Take $\sigma<\sigma'<\alpha$ and a maximizing $u_0$ at the pressure root $\alpha$ in [the pressure theorem](../round14/pressure.md#1-statement). On the restricted alphabet $R=1$ with a sufficiently large fixed shift cutoff, take probabilities proportional to $W_i(u_0)^{-\sigma'}$. The sum of these powers exceeds one, so $\mathcal H>\sigma'\ell$. The [certificate](laws.py) checks $Z_{147/128}(u)<1$ for $u\ge1/8$ by directed subdivision with the positive pressure formula. Since $\alpha>147/128$, we have $u_0<1/8$. The conditional shift probabilities in each mode are proportional to $q^s$, $q=(1-u_0)^{\sigma'}>(7/8)^{6/5}>4/5$. Already through cutoff 20 at ratio $4/5$ each mean exceeds three by direct summation. Increasing the ratio increases the mean by the variance formula, and further truncation endpoints only add larger shifts. Thus the shift hypotheses hold, with all modular side orders zero.

**Side factors.** Use shifts through 96 and $0\le m_l\le4$ for $2\le l\le24$ excluding 6. Put $e_p=e_p(R)$ as in [the block construction](survival.md) and take the law proportional to
$$
 W_i(u_0)^{-\sigma}\tau_2^{e_2}\tau_3^{e_3}
$$
with normalizing sum $Z$. The two parameter choices appear below.

| Modes | $\sigma$ | $u_0$ | $\tau_2$ | $\tau_3$ |
|---|---:|---:|---:|---:|
| Both | $176/125$ | $9/200$ | $9/10$ | $1$ |
| Ordinary | $32/25$ | $1/25$ | $41/50$ | $24/25$ |

The [rational checks](laws.txt) bound all conditional shift means below by three strictly, all expected prime orders above by a number strictly less than one, and give integers $m_2',m_3'$ with
$$
 m_p'\le100\,\mathbb E e_p,\qquad
 Z^{100}>\tau_2^{m_2'}\tau_3^{m_3'}.
$$
Thus $\mathcal H-\sigma\ell=\log Z-\sum_{p=2,3}\mathbb E e_p\log\tau_p>0$. The verification factors the distribution into the shift-mode choice and independent exponents for the side factors. Each inverse rational power is enclosed between consecutive multiples of $10^{-12}$ by raising to integer powers and clearing denominators. The separate pressure interval check uses [the earlier directed bounds](../round14/pressure.py).

In the ordinary case all steps, including the starting $B_2$, use only tight padding, separated joins and fresh maxima. These preserve coincident cut series by [the common-series identities](../round12/typical.md#1-the-invariant-and-the-cost-recurrence). The use of the doubled mode in the other two cases only requires positivity under both rules.

## 2. Keeping many regular lists

Fix a law from Section 1 with strict slack in (1). For any sufficiently small $\nu>0$ we can obtain at least
$$
 \exp(n(\mathcal H(p)-\nu)) \tag{2}
$$
distinct lists whose counts after restoration are bounded by $\exp(n(\ell+\nu))$. Here $n$ runs through all sufficiently large multiples of a fixed block length. We explain the order of choices, including the costs of making both ends common.

First fix a small seed coefficient $c>0$ and a small fraction $\delta>0$ at each end of the regular list. Include all possible feedback letters of the block construction in the finite alphabet now. Next choose $\epsilon>0$ for the number $\lfloor\epsilon n\rfloor$ of small ordinary letters, then the discrepancy tolerance $\eta>0$ sufficiently small, as in the separation lemma. Finally choose a large fixed block length $b$ and let $a$ be the divisible integer asymptotic to $cn$ in [the seed construction](survival.md#2-the-initial-shift). The seed and all lengths are fixed for each $n$.

Use independent blocks from [the distribution lemma](survival.md), followed by the independent small letters. The negative log probability of the regular list divided by $n$ is within any fixed tolerance of the block entropy per position with probability $1-o(1)$ by independence and boundedness at fixed $b$. The latter entropy is at least $\mathcal H(p)-o_b(1)$, where the error tends to zero as $b$ increases. With probability $1-o(1)$ the modular bound also holds and there is a restoration of $2\lceil n^{1/4}\rceil$ large ordinary steps. Thus the regular lists admitting some good small ending have total probability $1-o(1)$, with the per-list probability bound just given after restriction to the typical event. This yields at least $\exp(n(\mathcal H(p)-o_b(1)-o_n(1)))$ regular lists, using a vanishing tolerance sufficiently slowly. Choose one such ending and one restoration per list.

Retain a largest class with common first and last $\lceil\delta n\rceil$ regular letters, common totals of $s,d,m_l$, common small ending and common restoration. The log cost is at most
$$
 2\lceil\delta n\rceil\log|\mathcal A|+\epsilon n\log 2+O(\log n)+o(n),
$$
since there are polynomially many totals and $\exp(o(n))$ restoration lists. Here $\mathcal A$ is the enlarged fixed alphabet. For the count bound, evaluate at $u_0$ through the small ending. The seed contributes log cost at most $cn\log z(u_0)+o(n)$, the regular part at most $n\ell+O(\eta n+b)$ by the coordinate sums, and the small ending $O(\epsilon n)$. Use the [restoration size bound](survival.md#3-all-later-orders) for the final $\exp(o(n))$ factor. All implicit constants in the coefficients of $c,\eta,\epsilon$ here depend only on the fixed alphabet and evaluation. Taking each choice sufficiently small or $b$ sufficiently large in the stated order proves (2) and the count bound. All restored degrees are at most $\exp(O(\log^2 n))$.

## 3. Reaching the required interval

Take $\nu$ small enough that $(\mathcal H(p)-2\nu)/(\ell+2\nu)>\sigma$. For each large $Y$ round $\log Y/(\ell+2\nu)$ down to a multiple of $b$ for $n$. Then restored counts are at most $Y\exp(-\nu n)$. Group them in intervals $[B,5B/4)$ and keep a largest group. There are $O(\log Y)$ groups. As in [the final shift construction](../round16/orders.md#2-one-last-common-shift), one common shift
$$
 3Y/(5B)\le s\le7Y/(10B)
$$
puts the counts in $(Y/2,Y]$ and retains coprimality on at least an $\exp(-o(n))$ fraction. In detail the old mean exponent is at most the degree, hence negligible compared with $Y/B$. For each input avoid the single bad class at every prime of twice the positive variance determinant outside the count. The determinant has log size $O(n)$, so the [elementary Bonferroni estimate](../round11/sieve.md#4-restoration-lemma) gives a fraction $\gg n^{-2}$ in the interval of length $\gg\exp(\nu n)$, and averaging gives a common choice.

This extra shift is larger than the restoration lower bound and is covered by the [terminal lemma](order-saddle.md). If the restored mean and variance of the exponent are $\mu,v$, the new mean is
$$
 \frac{s+\mu+3}{2}+\frac{v}{2(s+\mu)}.
$$
The common $s$ may be exponential in $n$, but the range of this expression has length $\exp(o(n))$, since $\mu$ and $\sqrt v$ are at most the restored degree. Group by the integer part of the new mean at this additional log cost $o(n)$. Any normalized agreement through positive order in this group is exact, since a power of $z$ moves the mean by an integer.

By [separation](separation.md) all the remaining regular lists are distinguished at a fixed order $k$ since each pair agrees on the chosen ends and totals. Equality of the coefficients of $P$ through order $k$ is equivalent to equality for $F=P/z$ by the invertible change of variable and multiplication by a unit. The number retained exceeds $Y^\sigma$ for all large $Y$. The final fresh maximum supplies the required length and prefix conditions. This proves the two fixed-order assertions.

## 4. Projection and rows

The [one-order projection lemma](../round11/projection.md#1-one-fewer-coefficient) turns at least $x^{1+d}$ distinct normalized unit classes at order $k\ge2$ into at least $Y^{1+d'}$ at order $k-1$ for every $d'<d/(2+d)$, at all large cutoffs, when $0<d\le1$. The shifts there are ordinary, preserving common series when present and preserving the restricted family when starting there. Briefly, at target $Y=x^{2+d+\epsilon'}$ each input count $b$ has $(Y/b)x^{-o(1)}$ unit lifts. If two inputs with counts $b,c$ meet at count $a$ then $a$ divides $cN_b-bN_c$, where $N_b=bP''(1)+bD-D^2$ is the count squared times the variance. A nonzero integer of this size has $x^{o(1)}$ divisors. A zero determinant forces equal reduced fractions and hence equal counts, and equality through the new order then reverses to the old normalized agreement. Total duplicate cost is at most $x^{2+2d+o(1)}$ against $Yx^{d-o(1)}$ lifts, after thinning to $\lfloor x^{1+d}\rfloor$ inputs. Slack in the exponent and choosing $x$ as the corresponding real power of each desired cutoff give the asserted quantifiers.

There are only a fixed number of projections. For example one may replace $d$ by $d/4$ each time. At order one each distinct record contributes at least the reciprocal of the cutoff. This proves the power assertion. Finally apply [the typical-row criterion](../round10/residues.md#result), which uses only this power, word positivity and the length bound. Its scale is $R(X)$ with a fixed coefficient depending on the power and $B$. No exponent in the proof depends on a growing Taylor order after Section 3. The proof supplies existence without a practical numerical value for $k$ or $c_B$.
