# A necessary prefix exponent of eleven thirteenths

**Rudik Rompich · research draft prepared with OpenAI Codex**

This strengthens the [five-sixths inventory](../frontiers/tree.md). The two extra ingredients are a rate floor for double lifts and a correction for entire families of parents with known child balances. The correction applies even to parents whose output is too large for the finite catalogue. Neither the number of large children nor the depth of successive branchings is bounded.

## Statement

Use positive prefixes $Y$ under both maps, with each letter present at most twice. Write $h,D,E$ for the constant, linear and quadratic coefficients of their weak hare cut series. Count $1/p$ once per pair $(p,E\bmod p)$ with $D=p\le y$ prime, the offset nonzero, admitting at least one witness with $h\le B$. Write the sum as $U_{\le B}(y)$.

**Proposed bound.** For an absolute $\eta>0$,
$$
 U_{\le B}(y)\ll (1+\log y)B^{13/11-\eta}\qquad(1\le B\le y).
$$
The moving cutoff $h\le p^{11/13}$ therefore contributes $O(y^{1-11\eta/13})$ by dyadic summation. Even without the continuity improvement $\eta$, at $h\ll p^{0.846}$ the exponent is at most $5499/5500$. Thus *any* construction with the prefix size of the [six-factor test](../frontiers/six.md) is insufficient on its own to supply $U(y)=y^{1-o(1)}$, even with unrestricted labels, perfect prime placement and no collisions. The earlier, stronger estimate for the particular sparse six-factor family still applies. The new consequence is independent of its sparsity.

The argument uses the same [spare-code description and balance bound](../upper-new.md#1-encoding-a-spare-vertex). The finite certificate checks inequalities after those structural inputs. This is a mathematical draft with no Lean verification.

## 1. A better floor for a second lift

Put $z=(1-u)^{-1}$, $C=1-u+u^2$, $K=zC=1+u^2z$, $S(Q)=(Q-Q(0))/u$, $L=zS$. Each spare code has $d$ children in a multiset. Set $P=z^n C^j\prod_i G_i$ where $G_i$ are child series. Use $n=0$ or $n\ge2$, $d+\lfloor n/2\rfloor\ge1$, $0\le2j\le d+\lfloor n/2\rfloor$. The first mode gives $L(P)$ and the second gives $L(CL(P))$. The second requires strict inequality and omits $(d,n)=(0,2)$ by the [series identity](../large/upper.md#1-two-parameters-of-a-spare-code). Put $e=1$ for a first mode with strict inequality and zero otherwise. The balance cap is $\alpha=\min(e,A)$ where $A=1-j+\sum_i\alpha_i$.

A nonnegative series $Q$ has rate $r$ if $(1-u)Q'\succeq rQ$ coefficientwise. Rates add on products. The shift $S$ sends rates $r\ge1$ to at least $(r+1)/2$ by comparing adjacent coefficients as in [the earlier rate proof](../large/upper.md#1-two-parameters-of-a-spare-code). Use the bin $v$ to certify rate $v/4-1$ for $G/z$, and put $m=n-j+\sum_i v_i/4$. The input $P$ has rate at least $m$ by factoring off $K^j$. For $h=G(0)$ we may use

| Mode | Output bin $v$ | Lower bound $f(m)$ on $h/\prod h_i$ |
|---|---|---|
| First | $\min(512,\lfloor2(m+3)\rfloor)$ | $m$ |
| Second | $\min(512,\max(12,\lfloor m+7\rfloor))$ | $m(m+1)/2$ |

The new floor of 12 in the second line follows without assuming any extra tortoise eligibility. When the inequality is strict, $P$ is a nonempty hare word series. This follows by realizing the suppressed leaves on disjoint alphabets and joining them and the children using $j$ ternary joins and the requisite binary joins. Thus $P=\sum_{i\ge0}c_i u^iz^{i+2}$ for nonnegative nonempty cut counts $c_i$. After removing $z$, the second output is
$$
 S(KS(P))=S^2(P)+z(P-P(0)).
$$
On $z^2$ this gives $z+z^2+z^3$. On $u z^3$ it gives $z+z^2+z^3+u z^4$. On $u^iz^{i+2}$ for $i\ge2$ it gives $u^{i-2}z^{i+2}+u^iz^{i+3}$. All three cases have rate at least two. Indeed the rate-two residual for the first sum is $z^3-z\succeq0$. For $u^a z^b$ with $b\ge2$ the residual is $a u^{a-1}z^{b-1}+(b-2)u^a z^b$, omitting the first term at $a=0$. Taking the positive combination proves the floor.

## 2. Correcting the weight of all parents built from selected children

Use $\sigma=24/11$, $\lambda=18/25$ and $w(T)=\lambda^{-\alpha}h^{-\sigma}$. The uncorrected charge is
$$
 c(T)=\lambda^{j-1} f(m)^{-\sigma}\prod_i w(T_i)
     =\lambda^{-A}\left(f(m)\prod_i h_i\right)^{-\sigma}.
$$
It dominates $w(T)$ since $\alpha\le A$. The initial family $\mathcal F$ consists of all codes of count at most 512. Iterate all allowed parents with children from the previous family, including empty multisets. The families are increasing because $\mathcal F$ is closed under taking children. Use [the finite catalogue argument](../frontiers/tree.md#details-of-the-certificate), which depends on $v_i/4\ge5/2$ and the true counts, unchanged by the new bins.

Select the set $\mathcal R$ of parents with at most nine children, all from $\mathcal F$ and with child caps in $\{0,1\}$, and $t=n-j<80$. Every such parent occurs in every iteration after the initial family, even when its count exceeds 512. If exactly $\ell$ children have cap one, write
$$
 b(T)=\lambda^{\max(0,1+\ell-j-e)}.
$$
Then $c(T)b(T)\ge w(T)$ by using the exact cap. Use $b(T)=1$ outside $\mathcal R$. In each bin subtract from the upper sum of charges
$$
 \sum_{T\in\mathcal R} c(T)(1-b(T))+
 \sum_{T\in\mathcal F}\left(c(T)b(T)-w(T)\right),
$$
where both sums only include parents in that bin. This split avoids double subtraction on the intersection. In the second sum the adjusted charge uses exponent $-\alpha$ for members of $\mathcal R$, and $-A$ otherwise.

For each of caps zero and one separately, compute a lower bound on the weight sums for multisets of selected children grouped by size and total bin index. Convolve the table for $\ell$ ones with that for $d-\ell$ zeroes. The parts come from disjoint child sets, so there is no choice of positions. For a fixed $d,\ell,t$, the applicable first correction multiplier for each mode is the sum over allowed $j$ of
$$
 \lambda^{j-1}\left(1-\lambda^{\max(0,1+\ell-j-e)}\right).
$$
Convolving over $4t$ shifts the bin index sum to $4m$. Multiply by $f(m)^{-\sigma}$, then group in the parent bins above. This computes a lower bound for the first sum using only nonnegative quantities.

## 3. The finite check

Let $x_v$ be the supplied [vector](inventory_vector.txt) divided by $10^9$. It is nonnegative, supported on bins 10 through 512, and sums to $4.234748976<9/2$. At each iteration assume the bin totals are at most $x_v$. The multiset recurrence for total bin index $s$ and size $d$ is
$$
 d M_{d,s}=\sum_{k=1}^d\sum_v P_{k,v} M_{d-k,s-kv},\qquad M_{0,s}=\mathbf{1}_{s=0}.
$$
Here $P_{k,v}$ is the sum of the $k$th powers of child weights in bin $v$. The recurrence follows by logarithmic differentiation of the multiset generating function. It preserves upper and lower bounds separately. For the upper charge use $x_v$ for $k=1$. For $k\ge2$ use
$$
 P_{k,v}\le \sum_{T\in\mathcal F_v}w(T)^k+
 x_v(\lambda^{-1}513^{-\sigma})^{k-1}.
$$
The estimate for the second term uses completeness through count 512. To see why the catalogue covers this range, the minimum possible first-mode count for a given child product with constant and linear terms $a,b$ is bounded below by $b-a\lfloor d/2\rfloor$. Adding a child increases $b/a-\lfloor d/2\rfloor$ by at least $3/2$. The second-mode count is at least the first by the rate inequality at index one. Every parent costs at least twice each child. Ordering by increasing count, singling out the last child by insertion order and appending other children up to that index in nondecreasing order enumerates each multiset once. The least padding before excluding $n=1$ is $\max(0,4j-2d)$, whose difference with $j$ increases once $2j\ge d$. These are exactly the pruning tests in the code. The retained coefficient lengths $2+2\lfloor\log_2(512/h)\rfloor$ cover the loss of at most two indices per step.

For $d<38$, sum $t$ from $-\lfloor d/2\rfloor$ to 539. For each $t$ the range $\max(0,-t)\le j\le\lfloor(2d+t)/3\rfloor$ is subject to the exclusions above. Sum the charges by the same convolution as in Section 2, using the multiplier $\sum_j\lambda^{j-1}$ for each mode. The omitted terms are bounded as follows.

* For $t\ge540$ both bins saturate. Put $C_*=1/(\lambda(1-\lambda))$. The second cost relative to first is at most $(2/541)^\sigma<0.001$. By integrating a decreasing power, add to the last bin at most $1.001 C_*\frac{11}{13}\sum_{d<38,s} M_{d,s}(539+s/4)^{-13/11}$.
* For $d\ge38$, $m\ge2d$ and summing the inverse powers over all shifts costs less than one per mode before the geometric factor $C_*$. The total mass over multisets of size $d$ is bounded by $m_d=[x^d] (1-x/3)^{-27/2}$ because the sum of child weights is below $9/2$ and every weight is below $1/3$. This follows by replacing each power sum by $(9/2)(1/3)^{k-1}$. The ratio $(27+2d)/(6(d+1))$ is below $1/2$ from 38 onward. Add $4 C_*m_{38}$ to every bin.

The [program](inventory.py) uses integer scale $10^{16}$ with directed rounding. The two charge corrections use lower bounds and the uncorrected sums use upper bounds. All fractional powers use integer eleventh roots checked in both directions. Packed polynomial products use 128-bit slots, with a test that the product of the coefficient sums is less than the base. This avoids carries. The vector was found numerically and verified independently by integer arithmetic. Run from this directory with Python 3.9 or later.

    python3 -B inventory.py | diff -u inventory.txt -

As a second check, run `python3 -B inventory_audit.py`. The [audit](inventory_audit.py) generates entire polynomials in $z$ by increasing height, independently of the truncated weak-cut recurrence and the main insertion order. It uses $m\ge 2d+3n/4$ to bound the padding and child product and the doubling of counts to bound the height. Through count 48 it agrees on all 832 codes including multiplicities, bins, balance data, surrogate counts and correction membership. It also checks the three product threshold identities below by rational arithmetic. This compares algorithms only on the indicated range.

The [transcript](inventory.txt) gives 150,349 finite codes, minimum initial slack $0.0000250003486037$ and minimum induction slack $0.0000198720940602$. Thus the induction closes. Before directed rounding, these finitely many inequalities depend continuously on the exponent near $24/11$. The tail estimates still apply with $\sigma'>2$ near $24/11$ by replacing $11/13$ by $1/(\sigma'-1)$ and $-13/11$ by $1-\sigma'$. The individual weight cap $1/3$ stays strict. In particular the same induction works with $\sigma'=24/11-\eta$ for some $\eta>0$, still leaving strict slack.

## 4. Charging large side branches inside arbitrary trees

The slack also handles a different question. Suppose a construction has *many* large branches, but a substantial part of its count comes from a fixed family of subtrees with relatively few distinct series. One can discount that part even if those branches occur deep inside an unrestricted tree.

Let $\mathcal A$ be a fixed collection of distinct spare series with counts $h_A$ and
$$
 \sum_{A\in\mathcal A} h_A^{-s}<\infty,\qquad 0<s<24/11.
$$
Fix $\sigma'\in(s,24/11]$ sufficiently close to $24/11$ for the strict certificate. Consider disjoint spare subtrees of a prefix, anywhere below or at its top spare vertices, whose series belong to $\mathcal A$ and whose counts exceed a sufficiently large constant $N=N(\mathcal A,s,\sigma')$. Put $M$ equal to the product of their counts, allowing the empty product. Disjointness means no marked root is an ancestor of another.

**Discount lemma.** On $X<p\le2X$ the reciprocal mass of pairs admitting a witness with $h\le B$ and $M\ge R\ge1$ satisfies
$$
 \sum_{\rm pairs}1/p\ll B^{\sigma'-1}R^{-(\sigma'-s)}.
$$

To prove it, stop the encoding at each marked root. Introduce a separate terminal symbol for its series with bin 10, cap one and weight $\lambda^{-1}h_A^{-s}$. Every spare has the required rate and balance bounds, even if two representatives of the same series have different balances. Let $\delta>0$ be the smaller of the initial and induction slacks in bin 10 at $\sigma'$. Take $N>512$ so large that
$$
 N^{-s}\le513^{-\sigma'},\qquad
 \lambda^{-1}\sum_{A\in\mathcal A,\ h_A>N}h_A^{-s}<\delta.
$$
The first inequality ensures the same single-weight bound for the tail, and the second expression is the total added mass. Such a cutoff exists by convergence.

Initialize with the original finite catalogue and the terminal symbols. At each iteration retain the terminal symbols and form all ordinary parents of previous codes. Charge an ordinary code $T$ with marked descendants by
$$
 w'(T)=\lambda^{-\alpha(T)} h(T)^{-\sigma'}M(T)^{\sigma'-s}.
$$
This formula also agrees with the assigned terminal weights. Since $M(T)\le h(T)$ by the multiplicative count lower bound and disjointness, every code with a mark has weight at most $\lambda^{-1}N^{-s}$. All other codes outside the finite catalogue still have count at least 513. Consequently the power-sum bound of Section 3 applies unchanged with exponent $\sigma'$. The correction terms of Section 2 remain available in full on the original unmarked parents. In particular no discount is subtracted twice. The new factor is multiplicative over children, so the same uncorrected parent charge bounds $w'$ using the new child weights. The extra terminal mass fits into the reserved slack. This proves the inductive bounds independently of the depths and number of the marked branches, first with any finite selection of terminal symbols and then by monotone convergence.

At the top forest the series has form $z^n C^j\prod_i G_i$ and $h=\prod_i h_i$. The [top balance inequality](../large/upper.md#4-from-the-weighted-inventory-to-prime-offsets) gives $0\le j\le\sum_i\alpha_i\le d$ for a witness with $d$ top spares. Replacing a marked cap by one can only increase the propagated caps. Hence
$$
 h^{-\sigma'} M^{\sigma'-s}\le\prod_i w'(T_i).
$$
For fixed top forest, $p=h(n-j)+\sum_i(h/h_i)D_i$ lies in one class modulo $h$ and determines $n-j$. Since $p\ge2h$, the reciprocal mass of integers in the class in this interval is $O(1/h)$. There are at most $d+1$ choices of $j$ and thus at most $d+1$ offsets at each hit. Use
$$
 h^{-1}\le B^{\sigma'-1}R^{-(\sigma'-s)}\prod_i w'(T_i)
$$
and sum over forests. The size bound $m_d$ in Section 3 is summable even with the factor $d+1$. This proves the lemma. The empty marked family gives the stated prefix bound after summing over dyadic intervals.

## 5. Two consequences for the choice of large side branches

Suppose the number of distinct series from $\mathcal A$ of count in $(H,2H]$ is at most $H^{s_0+o(1)}$ with $0<s_0<24/11$. Then every fixed $s>s_0$ gives convergence. For $0\le\gamma<\beta\le1$, offsets admitting a witness with $h\ll p^\beta$ and $M\gg p^\gamma$ have a power saving if
$$
 \boxed{\ \frac{13}{11}\beta-\left(\frac{24}{11}-s_0\right)\gamma\le1.\ }
$$
Indeed the exponent in the lemma is $(\sigma'-1)\beta-(\sigma'-s)\gamma$. First decrease $\sigma'$ slightly, which strictly improves the exponent since $\beta>\gamma$. Then take $s$ sufficiently close to $s_0$ from above, fix the cutoff, and sum dyadically. This also works when summability at $s_0$ itself is known.

* **One or a few choices per count.** For $H^{1+o(1)}$ distinct series per dyadic interval take $s_0=1$. Even with no additional prefix restriction, the product of disjoint marked counts is below $p^{2/13}$ after one removes pairs admitting any witness violating that inequality, at a power-saving cost.
* **The mixed grammar embedded inside arbitrary branching.** [The mixed-tree weight argument](../frontiers/mixed.md#a-rigorous-stopping-rule-for-this-family) gives summability at $s_0=47/25$. The discount coefficient is $83/275$, so at $\beta=1$ one may delete pairs having witnesses with $M\ge p^{50/83}$. At $\beta=9/10$ the analogous cutoff is $p^{35/166}$. The surrounding parts of the tree can use the full unrestricted grammar.

For the first example take $\sigma'=24/11-\eta$ and $s=1+\eta$ for sufficiently small fixed $\eta>0$. At $\beta=1$, $\gamma=2/13$, the exponent is exactly $1-9\eta/13$. Thus the strict saving at the endpoint survives both adjustments. For [the two-choice donor family](cube.py), each donor count $q=D+rH$ fixes $r$, so there are at most two donor series per $q$. The added mass beyond $N$ is at most $2N^{-\eta}/(\lambda\eta)$ for integer $N$. In a pairwise coprime donor list, the product of omitted counts at most $N$ is bounded by $N!$. Thus the $p^{2/13}$ test can use the product of **all** donors for such a list, up to a fixed multiplicative constant depending on $\eta$.

All statements fix the family and cutoff before letting the prime grow. The cutoff need not be small and depends on the summable tail. Reusing the same subtree at nested depths does not multiply the discount. These restrictions concern the reciprocal mass of pairs possessing at least one specified witness. They give no upper bound on the branching depth or number of representatives of an individual pair. A useful test is to count distinct *full series* at the large side branches before counting normalized records at their parents. Exponential growth in the number of assembly histories alone need not pass this test.
