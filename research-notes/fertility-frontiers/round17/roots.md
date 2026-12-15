# Projection along a moment curve with varying logarithmic scale

**Rudik Rompich · Round seventeen · proof draft for independent review**

This note proposes a fixed-power bound for the [common-series inventory](../round12/frequency.md#1-a-quantitative-supply-of-small-prime-labels). The main estimate concerns arbitrary finite sets of integer vectors. We choose **one common shift** at every order. Its cost in log size and the resulting loss in log cardinality are both summable over the orders. We do not try to reconstruct the shift from a record. This bypasses both charges in [the previous schedule](../round16/barrier.md).

All logarithms in Sections 1–5 are base two. Use Shannon entropy in bits. The absolute constants below do not depend on the dimension. The argument is finite apart from averaging a real parameter on a compact interval.

## 1. The projection estimate

Let $k$ be a sufficiently large integer, $L\ge k^{30}$, $W=L/k^{3/2}$, and $X$ uniform on a nonempty finite set $\mathcal X\subset\mathbb Z^{k+1}$ with
$$
 \log |\mathcal X|\le L,\qquad 0\le X_i<2^{2L}\quad(0\le i\le k).
$$
For each positive integer $s$ let $Y_s(X)$ identify exactly the affine lines parallel to
$$
 (1,-s,(-s)^2,\ldots,(-s)^k).
$$
Thus $Y_s$ can be taken to consist of the last $k$ coordinates after subtracting $X_0$ times this vector. For each real $w\in[W,2W]$ let $I_w$ be the integers in $[2^w,2^{w+1})$. Given $X=x$, allow any subset $I_w(x)\subset I_w$ of at least $|I_w|/L^3$ shifts. Assume measurability in $w$.

**Claim.** There is a single $s$ in some such interval for which, among inputs allowing $s$, the number of distinct images is at least
$$
 |\mathcal X|\,2^{-C L/k^{3/2}}. \tag{1}
$$

For each fixed $w$ choose $S$ conditionally uniform in $I_w(X)$. In this joint law $X$ is still uniform, and
$$
 H(X\mid S)\ge H(X)-3\log L
$$
by subtracting $H(S\mid X)$ from $H(S)$. It suffices to prove
$$
 \frac1W\int_W^{2W} H(X\mid S,Y_S(X))\,dw
 \ll \frac{L^2}{k^3 W}+\frac{kL}{W}. \tag{2}
$$
Indeed the conditional entropy of the image given $S$ is $H(X\mid S)-H(X\mid S,Y_S(X))$, bounded above by the log size of the largest allowed image. Both terms of (2) and $3\log L$ are $O(L/k^{3/2})$.

We use two separated sets of consecutive indices
$$
 J_- =\{0,\ldots,\lfloor k/4\rfloor\},\qquad
 J_+ =\{\lceil3k/4\rceil,\ldots,k\}.
$$
Set $B=2\lfloor W/20\rfloor$, $h=B/2$ and $\rho=2^{-B/(100k)}$. A level $b$ runs over multiples of $h$. Write
$$
 G_J(x;w,b)=\left(\left\lfloor x_i 2^{-\lfloor b+iw\rfloor}\right\rfloor\right)_{i\in J}
$$
and $G$ for all indices. The partitions are nested as $b$ decreases. For a cell of the partition define its information at $x$ by
$$
 R_J(x;w,b)=-\log\Pr\{G_J(X;w,b)=G_J(x;w,b)\}.
$$
The probability refers to the original uniform distribution. It does not depend on any conditioning on the shift. Thus $0\le R_J\le L$.

## 2. A bound on the number of directions inside a small collection of cells

Fix $w,b$ and one group $J=J_-$ or $J_+$. Inside a given $G_J(w,b)$ cell take any collection of at most
$$
 2^{c k B},\qquad c=1/1000,
$$
of its finer cells at level $b-B$. Connect two distinct finer cells with color $s\in I_w$ if they contain restrictions of two vectors $x,y$ with
$$
 Y_s(x)=Y_s(y),\qquad |x_0-y_0|\ge 2^{b-h}. \tag{3}
$$
The vectors need not be in $\mathcal X$. Coordinates in $J$ are normalized by dividing coordinate $i$ by $2^{b+iw}$. Take the normalized lower corner as representative of each cell. On traversing an edge of color $s$, the displacement of representatives has coordinates
$$
 \alpha(-t)^i+O(2^{-B}),\qquad t=s2^{-w}\in[1,2),\quad |\alpha|\ge2^{-h}. \tag{4}
$$
Indeed $\alpha=(y_0-x_0)2^{-b}$ and the normalized finer side lengths are at most $2^{-B}$. In particular (3) cannot occur within one finer cell, since $t\ge1$.

**Claim.** In every nonempty subset of the vertices, one vertex has at most $\rho |I_w|$ incident colors within the subset.

Suppose otherwise. Set $m=\lfloor |J|/2\rfloor\ge k/10$ for large $k$, $\lambda=\rho/(100k)$. Starting from a fixed vertex in the subset, walk $m$ steps using edges in the subset, keeping all the corresponding $t$'s at mutual distance at least $\lambda$. At each step at most $m(2\lambda 2^w+2)$ colors are forbidden by this separation, leaving at least $\rho |I_w|/2$ choices. Pick one possible neighbor per color whenever a choice is needed. There are at least $(\rho |I_w|/2)^m$ distinct ordered color lists.

If two lists land at the same vertex, (4) gives
$$
 \sum_{j=1}^m \alpha_j t_j^i-\sum_{j=1}^m\beta_j (t'_j)^i=O(m2^{-B})\qquad (i\in J)
$$
after multiplying by $(-1)^i$. For any fixed $j$ test these equations with the polynomial
$$
 T^{\min J}\prod_{a\ne j}(T-t_a)\prod_{a=1}^m(T-t'_a).
$$
Its monomial degrees lie in $J$ and the sum of absolute coefficients is at most $3^{2m}$. All terms but the one at $t_j$ disappear. Since $t_j\ge1$,
$$
 \prod_{a=1}^m |t_j-t'_a|\le 2^{-B+h+O(k)}\lambda^{-(m-1)} .
$$
All distances except a nearest one are at least $\lambda/2$. Therefore each $t_j$ is within $2^{-B/2+O(k)}(2/\lambda)^{2m}\le2^{-B/3}$ of some $t'_a$, using $B\gg k\log k$ with ample room. For each endpoint fix a reference list. The number of lists reaching it is at most
$$
 \left(m(2\cdot 2^{w-B/3}+2)\right)^m.
$$
Dividing into the lower bound on lists gives at least $2^{mB/4}$ endpoints for large $k$, a contradiction. This proves the claim.

Delete such vertices successively, orienting edges from earlier to later in the deletion order. Each vertex now has outgoing edges of at most $\rho |I_w|$ different colors. The argument needs no bound on the number of neighbors of a given color.

## 3. Information loss in one band

Call a group $J$ light at $x,w,b$ when
$$
 R_J(x;w,b-B)-R_J(x;w,b)< c k B.
$$
Otherwise it is heavy. Let $A(w,b)$ be the event that both groups are heavy. We claim
$$
 H(G(X;w,b-h)\mid S,Y_S(X),G(X;w,b))
 \le C_1 k+C_1 B\Pr(A(w,b)) . \tag{5}
$$

First include a three-way flag as side information, paying at most $\log 3$ bits. It indicates that the low group is light, that only the high group is light, or that both groups are heavy. Given the variables after the conditioning bar in (5), all candidate points are on the same line and their coordinate zero varies over length at most $2^b$. In an interval of length $D$ for this coordinate, the number of distinct level $b-h$ arrays on this line is at most
$$
 1+\sum_{i=0}^k\left(1+D s^i 2^{-\lfloor b-h+iw\rfloor}\right). \tag{6}
$$
Each coordinate is monotone, and we count crossings of its grid planes. For $D=2^b$ the logarithm of (6) is at most $h+O(k)$. For $D=2\cdot2^{b-h}$ it is $O(k)$. This suffices for the heavy case.

For either light flag use its indicated group $J$. In each coarse $G_J(w,b)$ cell the occupied finer $G_J(w,b-B)$ cells of light points number at most $2^{c k B}$ by their conditional probabilities. Orient their graph as in Section 2, separately in each coarse cell. These orientations depend on $w,b$ and the original distribution, independently of the realized shift.

Given the flag and all the conditioning variables, take an independent second sample $X'$ from the same conditional distribution as $X$. On a light flag and the event $|X_0-X'_0|\ge 2^{b-h}$ the two fine cells are joined in the graph of that group by the color $S$. At one endpoint this is an outgoing color. By symmetry the unconditional probability of this event with that flag is at most twice the probability that the first endpoint carries the chosen outgoing color. Given $X=x$ before conditioning on the line, the probability of any such set of colors is at most $L^3\rho$ by the definition of the law of $S$. Thus for the two light flags together the contribution of far pairs has probability at most $4L^3\rho$.

Including $X'$ as further side information does not change the conditional entropy, by conditional independence. Use one bit to indicate whether the pair is far. For a near pair (6) with $D=2\cdot2^{b-h}$ applies around the reference sample. For a far pair use $D=2^b$. The cost of far pairs on light flags is $O((h+k)L^3\rho)=o(1)$ since $L\ge k^{30}$. This proves (5).

## 4. Charging both groups over all scales

Fix $x$. For either group, $R_J(x;w,b)$ is nonincreasing in $b$, and for $w'>w$ one has
$$
 R_J(x;w,b+\max J\,(w'-w))
 \le R_J(x;w',b)\le
 R_J(x;w,b+\min J\,(w'-w)). \tag{7}
$$
Indeed coordinatewise larger thresholds correspond to coarser cells for this same point $x$. For this comparison extend $b$ to all real numbers using the original floors.

Say a threshold $t\in[0,L]$ is crossed for group $J$ at $w,b$ if
$$
 R_J(x;w,b)< t\le R_J(x;w,b-B).
$$
For fixed $t$ and fixed $w$, at most three multiples of $h$ can have this property. If the same threshold is crossed at $w,b$ and at $w',b'$ with $w'>w$, (7) and monotonicity give
$$
 b- B-\max J\,(w'-w)< b'<b+B-\min J\,(w'-w).
$$
In fact if $b'+\max J\,(w'-w)\le b-B$, the earlier lower-scale information forces $R_J(x;w',b')\ge t$. The other inequality follows by using $b'-B$ in the upper bound of (7).

For two fixed thresholds $t_-,t_+$, a simultaneous crossing at a common $w,b$ and again at a common $w',b'$ thus requires
$$
 (\min J_+-\max J_-)(w'-w)<2B .
$$
All slopes admitting a simultaneous crossing therefore lie in an interval of length at most $4B/k$. There are at most three choices of $b$ at any such slope. On the other hand, if both groups are heavy at $x,w,b$, the area of threshold pairs crossed there is at least $(ckB)^2$. Integrating over the square $[0,L]^2$ gives
$$
 \sum_b\int_W^{2W}\mathbf1_{A(w,b)}(x)\,dw
 \le \frac{12 B L^2}{k(ckB)^2}. \tag{8}
$$
The pointwise argument is important because the two groups need to be heavy at the same input.

Sum (5) over consecutive levels from just above $2L+1$ down to below $-2kW-1$, rounded outwards to multiples of $h$. The first partition is trivial and the last determines the whole integer vector. There are $O(L/B)$ terms since $kW\le L$. By the chain rule the left side sums to the entropy in (2). Integrate, average over $X$ in (8), and divide by $W$. The first term of (5) costs $O(kL/B)$ and the second $O(L^2/(k^3 W))$. Since $B\asymp W$, this proves (2) and (1).

## 5. Applying the estimate to ordinary lifts

Return to polynomials $P(z)$ with nonnegative integer coefficients and the ordinary lift
$$
 Q=\frac{z^2}{z-1}\left(z^s P-P(1)\right).
$$
Set $X_i=((z\,d/dz)^i P)(1)$, the integer raw moments of the exponent multiset. For a common shift $s$, equality of the output moments through order $k-1$ is equivalent to
$$
 P-P'\equiv (P(1)-P'(1)) z^{-s}\pmod{(z-1)^{k+1}}.
$$
This follows by multiplying the lift identity by $(z-1)/z^2$ and dividing by $z^s$. Substitution $z=\exp(v)$ proves that this is exactly equality of the line images $Y_s$. In particular (1) supplies **exact**, unnormalized output records. Keep these exact records throughout the descent, with one realizing polynomial per record.

We can demand unit linear residue at every step. For an input write $b=P(1)$, $D=P'(1)$ (here the prime denotes differentiation), $N=bX_2-D^2>0$. Assume $\gcd(b,D)=1$. The new count $a=sb+D$ satisfies $2bQ'(1)=a^2+3ba+N$. Avoiding the primes of $2N$ in $a$ suffices. At primes outside $b$ this removes one class each and primes dividing $b$ are automatically avoided. If $\log(2N)=O(L)$ then the [elementary sieve](../round15/terminal.md#3-retaining-reciprocal-mass) leaves $\gg |I_w|/L^2$ shifts, sufficient for Section 1. Indeed one uses the primes through $L^4$, an odd Bonferroni cutoff at least $200\log L$ and of size $O(\log L)$, and then the remaining $O(L)$ primes. The CRT error $\exp(O((\log L)^2))$ is negligible since $w\ge L/k^{3/2}\gg(\log L)^2$. All shifts are at least two. The ordinary word construction preserves the common series and positivity of variance.

## 6. A fixed power for the common inventory

We continue to write $\log=\log_2$ in the budgets and use $\ln$ for the natural logarithm. The following are the only input conditions, written with a log mass parameter $U\to\infty$ and an absolute $A\ge10$.

* For each large $U$ there is a finite family of common-series unit records with mass $\sum 1/H\ge2^U$, $\log H\le AU$, positive variance and nonnegative integer polynomials. The records are distinct through normalized order $k_0$.
* We have $k_0\to\infty$, $k_0\le (AU)^{1/30}$ and initial $\log\deg P\le AU/k_0^{3/2}$.

These hold for [the unlifted products of round sixteen](../round16/logarithm.md#1-stopping-the-initial-construction-just-before-the-lift), using the natural-log mass target $U\ln 2$. Only [Sections 1–3 of the supply argument](../round15/products.md) are needed. Normalized distinctness implies exact distinctness. A separate [explicit budget](rootbudget.md) gives one numerical choice of $A$.

We give details also for explicit constants. Use $C=10^{12}$ in (1) for $k\ge10^6$. To verify this, $B\ge W/11$, $B\ge k^{20}$ imply the walk estimates in Section 2 with the displayed exponents. Indeed the two walks have error at most $4m2^{-B}$ per monomial, and the logarithm of the loss from the polynomial and separations after using $2^{-B+h}$ is at most
$$
 \log(4m)+2m\log 3+2m\log(200k)+2mB/(100k)\le B/6 .
$$
The forbidden-color estimate uses $|I_w|\ge2^{w-1}$, and the ratio of the lower list count per step to the upper count per endpoint per step is at least $\rho 2^{B/3}/(16m)\ge 2^{B/4}$. In (6) one can use $h+3k$ and $3k$ for the logarithms, respectively. Then (5) holds with $C_1=10$ since $4L^3\rho(h+3k)<1$ by $L\ge k^{30}$. Use at most $20L/B$ terms in the chain rule. The two costs on the right of (2) are at most $120\cdot10^6 L^2/(k^3 W)+2200 kL/W$. Together with $3\log L$ these fit the stated $C$.

Set
$$
 L=4AU,\qquad K_*=\left\lceil (10^4 C A)^2\right\rceil.
$$
Select a dyadic count interval $(2^{l-1},2^l]$ of mass at least $2^U/(AU+2)$, $l\le AU+1$. Keep exactly $\lceil 2^{l-1+U}/(AU+2)\rceil$ inputs there. This is possible by the mass bound and the reciprocal weight per element. The log cardinality is at most $L$ and exceeds $l+U-O(\log U)$. Descend one order at a time for $k=k_0,k_0-1,\ldots,K_*+1$, using (1) and one representative per exact output. At order $k$ write $W_k=L/k^{3/2}$.

Here are uniform checks for that descent. The degree increases by at most $s+1$ at one lift. As $W_k$ increases during the descent, the degrees at and just after this step are at most
$$
 2^{W_k} + k_0(2^{2W_k+1}+1)\le 2^{3W_k}.
$$
The count ratio is $s+D/b\le 2^{4W_k}$. In particular
$$
 \sum_{k>K_*} C W_k\le 2 C L/\sqrt{K_*}< U/100,qquad
 \sum_{k>K_*} 4 W_k< U/100.
$$
Thus the log count remains below $l+U/100<L/2$. All raw moments at the current order have log magnitudes bounded by $L/2+3kW_k<2L$, with zero allowed. Also $\log(2N)\le 1+2\log H+2\log\deg P=O(L)$ at every step. The sieve is uniform since $W_k\ge L^{19/20}$ and $L\to\infty$. The cardinality never increases. These bounds verify the hypotheses used inductively.

At the fixed order $K_*$ the log cardinality is at least $l+0.98 U$ for large $U$. To normalize now, a class has at most $2^{3L/K_*^{3/2}}+1$ possible exact truncations. Indeed the difference of means is the aligning integer, all means lie between zero and the degree bound, and specifying the mean fixes the exact truncation in a class. Since $3L/K_*^{3/2}<U/100$, this leaves normalized mass at least $2^{0.9U}$.

For clarity on the fixed-order finish, start with log count and degree bounds $L$ and a mass target $2^{U/2}$. At any order $j\ge2$ with bounds $B_0\ge L$, thin to mass $S$ between $2^{U/2}$ and $2^{U/2}+1$ if necessary. Use [the determinant projection](../round15/products.md#4-projecting-the-remaining-coefficients) at $Y=2^{4B_0}$. Its proof works from $j$ to $j-1$. A collision at count $a$ forces $a\mid cN-bN'$ for counts $b,c$. Vanishing determinant would give $b=c$ by reducedness and equal exact output means by the variance formula, hence exact equality at the output through order $j-1$. The lift identity would force identical normalized inputs through order $j$, impossible. A nonzero determinant has size $O(2^{5B_0})$. With the fixed roughness cutoff of that proof there are only boundedly many possible $a$ per pair, so collision removal loses $O(2^{-2B_0} S^2)$. The sieve keeps at least a fixed inverse power of $B_0$ in relative mass. Alternatively, before the very last step one may use just the elementary unit sieve and the elementary divisor bound $2^{o(B_0)}$ in the collision estimate. Use the new common log bound $5B_0$ since the count is at most $Y$ and degree at most $Y+1$.

There are only $K_*-1$ steps. After an initial thinning to the indicated target one can retain all outputs unless the mass again exceeds that target, so the total loss beyond thinning is $O_{K_*,A}(\log U)$ bits. In particular the last interval has mass at least $2^{U/3}$. Using $B_0=5^{K_*-2}L$ at the last step, choose $U$ so $4 B_0=\log y$. This proves for every sufficiently large $y$
$$
 V(y)-V(y/2)\ \ge\ y^{\delta},\qquad
 \delta=\frac{1}{48 A\,5^{K_*-2}} . \tag{9}
$$
Here $V$ is the [common-series mass](../round12/frequency.md#1-a-quantitative-supply-of-small-prime-labels). Every last lift ends above a nonempty prefix positive for both maps and supplies the length bound. The last roughness sieve can retain the bounded prime-factor and individual prime-inclusion controls of [the original product proof](../round15/products.md#5-from-the-inventory-to-prime-rows), since its last log bound dominates $U$ by an arbitrarily large fixed constant if $K_*$ is enlarged. For (9) itself only the elementary unit sieve is needed, including at the last step.

The exponent in (9) is intended as a positive absolute constant. Its numerical value from this budget is extremely small.

### A comparison of growing and fixed orders

The same argument applies with no product structure. Suppose $\alpha>0$ is fixed and, for each sufficiently large $Y$ in a given sequence, a family has at least $Y^{\alpha-o(1)}$ distinct **exact** records of order $k_0=k_0(Y)\to\infty$, where
$$
 k_0\le(\log_2 Y)^{1/30},\quad
 H\le Y,\qquad \log_2\deg P\le(\log_2 Y)/k_0^{3/2}.
$$
Require positive variance, nonnegative integer polynomial coefficients, unit linear residues, and closure of the allowed word operations under ordinary lifts with shifts at least two. For every fixed integer $K\ge10^6$ there are normalized unit records of order $K$ satisfying
$$
 H\le Y^{1+8C_\alpha/\sqrt K},\qquad
 \deg P\le Y^{3C_\alpha/K^{3/2}},\qquad
 \#\text{ records}\ \ge\ Y^{\alpha-(2C+4)C_\alpha/\sqrt K-o(1)},
 \qquad C_\alpha=4(1+\alpha).
$$
If the starting records have common series or come from the restricted path family, the new ones retain the corresponding property. They end at a fresh maximum above a nonempty positive prefix for both rules whenever the original representatives are nonempty and positive under both rules.

Indeed take $L=C_\alpha\log_2 Y$, thinning at the start to at most $Y^{\alpha+o(1)}$ representatives while keeping the lower bound. Run the descent only to $K$. With this cutoff the count increase in bits is at most $8L/\sqrt K$, still giving a log count below $L/2$. All coordinate, degree and sieve bounds apply without a dyadic restriction. The log cardinality decreases by at most $2CL/\sqrt K$. Normalizing costs at most $3L/K^{3/2}+1$ further bits, as in Section 6. This yields the stated estimates. In particular, after measuring the exponent at the new cutoff, the loss is $O_\alpha(1/\sqrt K)+o(1)$. The comparison requires an initial order in the specified range and does not convert full history counts alone into fixed-order counts.

## 7. A common-root consequence on the original products

We can control the [three-polynomial test](../round16/barrier.md#2-a-test-that-would-bypass-both-charges) on the actual unlifted products with two changes. The offsets have a broader range of sizes, and we count roots at which the input belongs to a fiber of moderate size. We bound the exceptional fraction of input and root pairs. The original unrestricted second moment at its prescribed scales is still open.

Use the original dyadic family $\mathcal P$ there, with natural-log target $U$, $n=|\mathcal P|$ and normalized order $k_0=C_0\log^* U$. Thus $\log_2 n=O(U)$ after the initial mass cap from [the unlifted family](../round16/logarithm.md#1-stopping-the-initial-construction-just-before-the-lift), the log counts are $O(U)$, and the log degrees are $O((\ln U)^4)$. We use **all** representatives in this bin and do not thin between lifts. Let $J=\lfloor e^{\sqrt U}\rfloor$ and $d=k_0-2$. Apply $d$ ordinary lifts with shifts $s_i=c_i+t$, $1\le t\le J$, then two test lifts at shifts $J+t$. For $P\in\mathcal P$ define
$$
 n_{c,t}(P)=\#\{Q\in\mathcal P:H_i(Q;t)=H_i(P;t)\text{ for }i=d,d+1,d+2\}.
$$
Here the three counts are the polynomials of the test. This is the exact order-two fiber at time $d$, since each test lift shifts the next coefficient down with leading multiplier one.

**Claim.** For each fixed $0<\epsilon<1$ there is a product distribution on positive integer offsets $c_i$, independent of $P,t$, with all resulting log counts $O_\epsilon(U)$, such that for **each** $1\le t\le J$
$$
 \mathbb E_c \frac1n\sum_{P\in\mathcal P}\log_2 n_{c,t}(P)\le \epsilon^3 U . \tag{10}
$$
Consequently one fixed offset list has the following properties.

1. At least $(1-\epsilon)n$ inputs each have at least $(1-\epsilon)J$ parameters $t$ with $n_{c,t}(P)\le2^{\epsilon U}$.
2. The number of ordered distinct pairs with a common integer root $t\in[1,J]$ at which the fiber has size at most $2^{\epsilon U}$ is at most $nJ2^{\epsilon U}$.
3. From these inputs one can keep at least $(1-\epsilon)n/(1+J2^{\epsilon U})$ for which **every retained input is separated from all other retained inputs at each of its good parameters**. The good parameter sets need not be the same for different inputs.

Indeed average (10) over $t$, then choose a list with no larger average. Markov's inequality first bounds the fraction of bad pairs $(P,t)$ by $\epsilon^2$, and then the fraction of inputs exceeding $\epsilon J$ bad parameters by $\epsilon$. Each input has at most $J2^{\epsilon U}$ other inputs sharing a good root, giving the second conclusion and a graph of at most that maximum degree. Greedy independent-set selection proves the third.

**Proof of (10).** Take $L=C' U$ large enough to satisfy the cardinality and count margins of Section 6. Use a fixed terminal order $K\ge10^6$ chosen large in terms of $C',\epsilon$. For each earlier step at order $k>K$, draw $w$ uniformly on $[W_k,2W_k]$, independently across steps, and $c_i$ uniformly from the integers in $[2^w,(3/2)2^w)$. Since $\sqrt U=o(W_{k_0})$, each shifted distribution at a fixed $t$ is uniform on a subset of $I_w$ of size at least $|I_w|/3$ for all sufficiently large $U$. The size induction in Section 6 holds on increasing $K$ if necessary, including the bound $2^{2L}$ on the raw moment coordinates.

Conditional on previous offsets, the current exact record is the image of a uniform input under a deterministic map. Every positive atom therefore has mass at least $1/n$. The proof of (2) works unchanged for this distribution since the only bound needed on $R_J$ in Section 4 is $R_J\le\log_2 n\le L$. In this paragraph the group subscript on $R$ refers to the index sets of Section 1. Since the shift is independent of the input, the expected entropy lost by that step is at most $C L/k^{3/2}$. The chain rule telescopes these losses after averaging the previous offsets. The total down to order $K$ is at most $2CL/\sqrt K\le\epsilon^3 U$ for a sufficiently large fixed $K$.

For the remaining steps from $K$ to two choose deterministic offsets. If all current log degrees and log counts are at most $L_1\ge L$, use $c_i=\lceil2^{3L_1}\rceil$, then replace $L_1$ by $5L_1$. These bounds hold for each $t$ by the count ratio and degree increment formulas. If two exact input records at current order $k\ge3$ gave the same output, the difference of the order-$k$ raw moments would be $(-s_i)^k$ times the difference of counts. Its magnitude is bounded by $2^{1+(k+1)L_1}<s_i^k$, forcing equal integer counts and then identical input records by Section 5. Thus these steps lose no information. There are only $K-2$ such steps and two test lifts, preserving the claimed $O_\epsilon(U)$ budget. Finally the entropy lost from a uniform initial input under a deterministic map is precisely the mean log fiber size, proving (10). This auxiliary experiment does not impose coprimality along the common offset list. Sections 5–6 treat the unit inventory separately.

## 8. Finite checks

Run [roots.py](roots.py) with Python 3 to reproduce [roots.txt](roots.txt). It compares exact lift images and the line test on coprime products of standard labels, with constructed signed differences split into nonnegative polynomials to supply deliberate collisions. It checks the elementary arithmetic of separated walks and the two-group threshold crossings, and runs short descents choosing common shifts on the product sample. The deliberately colliding polynomials are algebraic controls and need not be realized by words. The finite checks do not establish the asymptotic inequalities.
