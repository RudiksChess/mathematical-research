# Stress test of analytic separation and two larger finite alphabets

**Rudik Rompich · Round eighteen · proof draft for review**

I find the chain [survival](../round17/survival.md), [separation](../round17/separation.md), [terminal tests](../round17/order-saddle.md), [assembly](../round17/power.md) consistent under the uniform quantifiers below. The most delicate points are the early orders modulo two, the conditioning used to count chains of later orders, the nonvanishing of the limiting parent, and the uniform independence of the terminal tests. Here are details and stronger numerical inputs. This is an internal mathematical audit. It does not certify a numerical separating order.

**Claim.** With the same eligibility, unit condition and normalization as in [the fixed-order statement](../round17/power.md#results), at some fixed Taylor order and every sufficiently large $Y$ there are at least

* $Y^{33/25}$ distinct records in $Y/2<H\le Y$ with common cut series,
* $Y^{57/40}$ distinct records in that interval with both counts positive.

One can take the larger of the two orders. The powers here concern the number of records at that fixed order. They give no numerical excess exponent at order one by themselves. The restricted-history conclusion of Round 17 is unchanged.

## 1. Where the larger alphabet breaks and how to repair it

Use $z=(1-u)^{-1}$, $K=z-1+z^{-1}$, $B_j=z^2+\cdots+z^{j+1}$ and $M=z^s K^d R$, $R=\prod B_j^{m_j}$. Allow every $2\le j\le150$, $0\le m_j\le8$, and $0\le s\le300$, omitting $s=1$ for $d=0$ and $s=0$ for $d=1$. For common series keep only $d=0$. Impose
$$
 d m_2 m_3=0. \tag{1}
$$
The factor $B_6$ would cause exact collisions without a convention. Indeed
$$
 K B_2 B_3=z B_6,
$$
so even infinity of Taylor data would fail to distinguish the doubled letter at shift one with $B_2B_3$ from the ordinary one at shift two with $B_6$.

Here is the precise inverse for (1). After recovering the product $M P_{\rm par}$, evaluate radial orders at primitive roots of degrees $l=150,\ldots,2$. Assume the parent has nonzero continuous values at those roots and order two at zero. Write $K=zB_6/(B_2B_3)$. The radial order at $l$ is the sum over $l\mid j$ of the signed multiplicities
$$
 a_j=m_j+d(\mathbf1_{j=6}-\mathbf1_{j=2}-\mathbf1_{j=3}).
$$
Descending subtraction determines every $a_j$. If either $a_2$ or $a_3$ is negative then $d=1$, otherwise $d=0$ by (1). This recovers the actual multiplicities. Finally
$\operatorname{ord}_0(MP_{\rm par})=2+s-d+2\sum m_j$
recovers $s$. These origin and boundary orders only require continuity and a nonzero limit for the parent at the roots, even when its own derivative there is unknown. All side factors are realizable by [tight words and fresh maxima](../round10/polynomials.md#the-family) for any $j\ge2$.

## 2. Certificate for the law

For $W_i=zM_i/u$ and $e_p=\sum_j m_j(p^{\nu_p(j)}-1)$ give each letter probability proportional to
$$
 W_i(u)^{-\sigma}\prod_p\tau_p^{e_p}.
$$
Let $Z$ be the normalizing sum. Take the following exact rationals, with all omitted tilts equal to one.

| Modes | $\sigma$ | $u$ | $1000\tau_2$ | $1000\tau_3$ | $1000\tau_5$ |
|---|---:|---:|---:|---:|---:|
| Ordinary | $33/25$ | $1/50$ | 782 | 913 | 987 |
| Both | $57/40$ | $37/1000$ | 885 | 992 | 1000 |

The [certificate](analytic.py) gives the [exact bounds](analytic.txt)
$$
 \begin{array}{c|c|c|c}
 &\max_p\mathbb E e_p \text{ below}&
 (r_2,r_3,r_5)& Z^{1000}/\prod_p\tau_p^{r_p}\text{ at least}\\
 \hline
 \text{ordinary}&98858/100000&(988,988,984)&7167441/1000\\
 \text{both}&99887/100000&(998,996,0)&131/100 .
 \end{array}
$$
Here $r_p\le1000\mathbb E e_p$. The shift law depends only on $d$, has atoms at two and three and conditional mean greater than three for each mode. Thus the entropy is strictly larger than $\sigma\mathbb E\log W_i$ by expanding the logarithm of the probability.

For reproducibility, each inverse rational power is enclosed by clearing denominators and taking integer powers. Multiplication by a tilt is rounded outwards. Sum jointly over $(d,m_2,m_3)$ with (1) enforced, using the corresponding shift totals, before handling the other independent side factors. For expectations divide a lower numerator by an upper denominator or conversely. The lower bound on $Z$ is rounded down after each multiplication. Every relevant prime through 150 is tested. Run `python3 -B analytic.py | diff -u analytic.txt -` in this directory.

These laws also work for the [private-prime inputs](../round17/private.md#5-the-input-and-an-explicit-consequence) before the analytic projection. One can use the [independent construction](../round11/survival.md#2-deterministic-drift-between-nonzero-evaluations) starting at $L(B_4)$. Replace 24 by 150, 96 by 300, the degree bound by $D_0=100000$, and the drift $1/25$ by $1/2000$ throughout, including in the threshold recursion. The mean margin is greater than this drift for both laws. In the candidate polynomial take $z^{302J}$ to clear shift denominators. With $C_0=1000(D_0+5)$ its total degree stays below $k/2$. The conditional shift bounds persist upon fixing modes and sides. Apply the inverse of Section 1 also after restoration, whose shifts may be larger than 300. This supplies the stronger exponents under the same polynomial restoration sieve as in the private-prime proof. That application uses full polynomial decoding and does not require the terminal saddle argument.

## 3. Adversarial checks on the modular argument

**The seed matters.** Dropping the divisibility requirement on $a$ really can produce an enormous order immediately. Modulo two the seed polynomial is $z^{a+2}$. If $a=2^r-2$, a first ordinary shift zero yields $z^2(z-1)^{2^r-1}$ in that characteristic. Thus even an active step can produce order $\asymp a$. The prescribed power of two dividing $a$ avoids this failure.

In the notation of [the seed proof](../round17/survival.md#2-the-initial-shift), write $a_0=(z-1)/z^2$ and let $S$ be the reversed sum from the seed to time $t\le k/C_0$. Its common denominator can be taken as $z^{2t}\prod_{j\le t}M_j$. Each summand has degree at infinity at most zero, so the same bound on numerator degree follows even after cancellations. The high-order assumption gives
$$
 z^a(1+z)=2+a_0 S+O((z-1)^{k-D_0t+1})
$$
as a local identity over the finite field. In odd characteristic division by $1+z$ is allowed. In the rational approximation descent the derivative identity forces all multiplicities away from zero and infinity divisible by the characteristic $p$. After removing $z^h$ with $h=\operatorname{ord}_0 R$, the degrees on both sides of the fraction do not increase. Taking a $p$th root therefore reduces their bound from $D$ to $\lfloor D/p\rfloor$. The order after $i$ descents is at least $\lceil K/p^i\rceil>4\lfloor D/p^i\rfloor$ when the latter degree is positive. This justifies every further derivative identity. The monomial conclusion is impossible since $(1+z)z^h$ has limit zero, one or infinity at infinity, while $2+a_0S$ tends to two. At two use $z^a=1+O((z-1)^{4k_0})$ instead. Then $1+z-a_0S$ vanishes to higher order than its numerator degree and cannot be identically zero at infinity.

**No independence at a random endpoint is presumed.** Condition on all modes and sides, and write $\mathcal F_t$ for the shifts through $t$. The next active index $g$ is known at an active index $i$ from the deterministic inactive recursion, since $h_r=R_r(1)P_{r-1}(1)$ is independent of the current shift given the past. For a link at scale $j$ expose through $l=g-H_j-1\ge i$. The possible endpoint $t$ has $t-l\le2J_j$. Compare any two successful continuations of possibly different lengths. Their reversed rational sums have numerator and denominator degrees at most $2J_j(D_0+3)$, and their difference has order at least $k_j-2J_jD_0$. Cross multiplication forces equality even when the denominators have zeros at one. The degree at infinity of the first nonzero term then fixes **one integer value** for $\sum_{r=l+1}^g s_r$ given $\mathcal F_l$. Small characteristic does not reduce this integer modulo $p$.

At least $H_j/b-O(1)$ independent reserved coins remain in that interval of the regular list, where $b$ is the fixed block length. Moving across the junction with the small-letter suffix preserves the bound, using differences of two instead of one for the latter coins and conditioning on the shorter part. Feedback never observes a reserved coin in its own block and resets before the next one. The conditional probability is therefore $O_b(H_j^{-1/2})$. The endpoint of a prescribed active rank is a stopping time. The event that the link qualifies is measurable there, so the tower property multiplies these bounds. Conditioning on the absence of other bad windows would be unjustified and is unnecessary.

The initial candidate count for chains can even be simplified. At a proposed earliest index $i$ of level 40 condition through $i$. Its count has log size $O(n)$, so only $O(n)$ primes can have positive order there. The pre-window candidate polynomial is still needed for the separate many-active-step bound. Its largest relevant exponent $\lfloor k/2\rfloor$ is below the seed degree. The factor $z^2-z+1$ becomes $1+x+x^2$ under $z=1+x$, so the indicated coefficient is positive. These checks leave the chain bound $n^{2-40/8+o(1)}$ intact.

## 4. Signed differences and the contour

Here is a uniform reading of [the separation claim](../round17/separation.md#1-letters-and-parameters). Fix the alphabet, law, end fraction $\delta$, seed ratio $c>0$, small-letter fraction $\epsilon$, discrepancy $\eta$ and additive constant $C$ in that order. There are $K,N$ such that the conclusion holds for all $n\ge N$, $|a/n-c|\le1/N$, and all final lists of $A$ ordinary steps for which every shift is at least $N(1+A)^2$. Otherwise choose a counterexample for $K=N\to\infty$. These are exactly the asymptotic hypotheses used in the subsequence argument. The assertion also covers an empty final list. Thus a final extra shift chosen adaptively after partitioning causes no uniformity problem.

Three checks on the proof are useful.

1. At the last difference $j$ the seed saddle $x$ stays in a compact subset of $(0,u_*)$ since $a/j$ stays bounded above and away from zero. For the lower estimate on $H_{j-r}$ the seed degree is the sum of the reversed increments $1-k_i$, not their absolute sum. Conditional on forcing a fixed number of last draws to vanish, the rest still have positive cumulative drift on every sufficiently long interval. The conditional mean differs from $ax/(1-x)$ by $O(1)$, including omission of the last $r\le5$ draws. If the required seed degree is $h$, the single contribution $[u^{h+1}]z^a$ supplies the tilt factor $z(x)^a x^{-h-1}$ times a probability $\gg n^{-1/2}$. The $x^{-h}$ combines with $\prod_i x^{-k_i}$ to make $x^{-(j-r)}$. Thus the common scale $Q$ works on both sides even when their last few letters differ.
2. On $|z|>1$, the potentially signed factor satisfies $z^2 K/(z-1)=z^2+1+1/(z-1)$. This gives the radial inequality together with the positive side factors. All additional side roots remain on the unit circle, so the harmonic level argument is unchanged. On the collar of $\Gamma$ and on $|z|=r_b$, each correction in the signed difference is bounded by a constant times $\exp(-g(j-i))$ using the discrepancy on the **trailing interval** $[i+1,j]$. The unrestricted initial terms cancel by the totals. These bounds extend by the maximum principle since $P/z$ is a polynomial in $z$. To justify gluing, take a connected thin collar inside both domains. It meets the open segment neighborhood at the positive crossing $r_b$. The germ equality propagates along that segment and then on the whole collar. Only equality on this collar is needed to produce an entire function by using the inside and outside formulas on their respective sides. The outside series tends to zero by geometric domination beyond a large circle.
3. Nonvanishing for each finite parent alone would not imply nonvanishing of its limit. The ratio bounds on recent counts control the first moment of the normalized parent, giving an $O(1/m)$ tail above degree $m$. This gives uniform convergence on the closed unit disk after extraction. For any fixed primitive root $\zeta\ne1$, the two consecutive early coefficients contribute a uniform deficit since $2-|1+\zeta|>0$. For the large-$|\zeta-1|$ doubled case the extra factor is controlled by $3/g_t$. Discrepancy guarantees some positive shift in each sufficiently long fixed interval, and the mean inequality retains at least half the excess over three per subsequent step. Thus $g_{j-2}$ exceeds three by a fixed positive amount. The last parent has a nonzero limit at every required root, even with the larger finite alphabet. Its coefficient at $z^2$ remains positive by the same count bounds. The inverse of Section 1 now forces a nonzero signed limit.

## 5. Terminal determinants and the projection

In [the terminal argument](../round17/order-saddle.md) the hard requirement is that *all* derivatives through a fixed order can be tested, with coefficients bounded independently of the small-letter sequence and of the possible extra large shift. The following checks concern this point.

* For one large step with $S=s+1$ layers, interlacing matrices have nonnegative minors. Serializing one layer by moving smaller coordinates first never creates a tie. With $N'$ the number of unit moves to the leading tuple, the comparison for a column displacement $b'>0$ costs at most
$$
 \frac{(N')!}{(N'-b')! S^{b'}}
 \frac{\prod_{j=0}^{N'-b'-1}(1+j/S)}
      {\prod_{j=0}^{N'-1}(1-j/S)} .
$$
Impossible endpoints contribute zero. Since $N'\le(k+1)(A+1)$, the product ratio is $1+o(1)$ for every fixed $k$. Cauchy–Binet weights each comparison by nonnegative minors of the preceding reversed steps. Cramer's rule then gives the geometric tail bound in the normalized row basis. No upper bound on individual shifts enters.
* For small letters use $x=r_n$ and $D_{jj}=x^{-j}$. The single-position kernel on nonnegative states is $D^{-1}L_s D/V_s(x)$, with killing. On all integers Cauchy–Binet with the columns $1,j,\ldots,j^k$ yields the Vandermonde identity because the translated expected powers are monic. The tuple transition uses the ratio of terminal to initial Vandermonde. For a forced climb of $L_0$ steps its minor has diagonal equal to the no-drop probability. Thereafter the unrestricted endpoint determinant is bounded by the sum over independent permutations, and the second moment of the Vandermonde ratio grows only polynomially in elapsed time, uniformly in $L_0$ by translation invariance. Negative displacement has a uniform exponential bound because $x$ stays strictly below $1/4$. A union bound over all later times after choosing $L_0$ large gives a uniform positive survival probability. This proves the determinant lower bound even for adversarial chronological orders of the small steps.
* Angular differentiation inserts $(-j)^v$ up to the factor $i^v$ in column $v$. The determinant of the pure-row logarithmic derivatives therefore has absolute value $x^{-\sum_{\ell=0}^k\ell}\Delta(0,\ldots,k)$ times that survival probability. Dividing by the common analytic product contributes only its diagonal power under the triangular product rule. The error from the normalized large-step basis is $o(1)$ for every fixed derivative, since the discarded positive powers have a geometric majorant on a neighborhood of the saddle. This lower bound and the entrywise bounds give a uniformly bounded inverse.
* The signed forward difference may converge arbitrarily slowly. For a nonzero limit germ of vanishing order $k$, the maximum of the first $k+1$ scaled Taylor coefficients is $\gg n^{-k/2}$. Division by that maximum and subsequence extraction therefore give a nonzero limiting polynomial. On the rescaled short arc each Taylor remainder is bounded by a constant times $(1+|t|)^{k+1}$ after scaling. Gaussian domination and the exponentially small complementary arc then justify testing the resulting polynomial against its conjugate. This is the contradiction required for a fixed separating order.

Finally the entropy selection and common-shift argument of [the assembly](../round17/power.md#2-keeping-many-regular-lists) apply. The alphabet is huge but fixed before the end fraction and discrepancy are chosen. The strict entropy slack absorbs the common ends, the small ending and the seed. The restoration costs $\exp(o(n))$ possibilities. Although the last shift may be exponential, it is common and the remaining range of output means is $\exp(o(n))$. Grouping by their integer parts reduces normalized agreement to exact agreement. This proves the two claims. Repeating the one-step projection a fixed number of times still gives only an unspecified positive power at order one without an effective bound on the separating order.
