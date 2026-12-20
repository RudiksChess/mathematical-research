# Decoding additional branches and retaining entropy through balanced trees

**Proof candidate for Rudik Rompich, developed with OpenAI Codex.**

I get a proposed typical coefficient of **0.01577**, up from [0.01426](../frontiers/letters.md). There are two logically separate results. A low-coefficient test enlarges the decodable side branches. A balanced construction preserves the resulting exponential rate even with two independently chosen, arbitrarily large branches at every internal vertex of a complete tree. The second argument is an injection for full polynomials. It supplies no bound by itself for the number of residues.

Use the [definitions of the typical quarter](../README.md), in particular $S_p$ and $U(y)$. Subject to the proof dependencies in Section 5, the proposal is
$$
 U(2y)-U(y)\ge y^{0.063087}
$$
at all sufficiently large $y$. On $(X,2X]$ all but $O(X^{1-\eta})$ integers $n$ for some $\eta>0$ would then have at least $\exp(0.01577(\ln X)^2/\ln\ln X)$ distinct tortoise counts on double-occurrence words at hare count $n$, each at least that large. The conjectural coefficient remains $1/4$.

## 1. Add one more independent branch per step

As in [the earlier alphabet](../frontiers/letters.md) let
$$
 z=(1-u)^{-1},\quad A=z-1+z^{-1},\quad
 \mathcal L(f)=z^2(f-f(1))/(z-1),\quad B_j=\mathcal L(z^j).
$$
Use a new optional donor
$$
 D=\mathcal L(z^t A^b B_j),\qquad 2\le j\le70,\quad 0\le t\le38.
$$
For $b=0$ exclude $t=1$. For $b=1$ require $t\ge1$, and exclude $j=2$ with $3\mid t+1$ and $j=3$ with $2\mid t+1$. Put $a(D)=t+3-b$. If absent use $D=1$ and $a(1)=0$. There are 5,212 nonempty options.

Each donor is a genuine word. Start with a tight word of parameter $j$ followed by a fresh maximum, then use the ordinary or doubled step of the earlier alphabet. In particular $D(1)=j(j+2t+3)/2$. It has no unit-circle zero. Indeed the input has nonnegative coefficients by the formula for $AB_j$ in the earlier note. Equality with its value at one at a unit point requires every supported exponent to give phase one. For $b=0$ these include consecutive exponents. For $b=1$ the first is $t+1$. When $j\ge4$ the gaps from it include two and three. For $j=2$ the only gap is three and for $j=3$ the gaps are two and four. These are exactly the exclusions above. Positivity at one settles the point one.

Choose $m$ letters independently by the law below. A letter includes $D_i$, a raw shift $s_i$, a mode $d_i$ and the side product $R_i=\prod_{j=2}^{150} B_j^{m_{ij}}$ of the earlier alphabet. Keep $0\le m_{ij}\le8$, $0\le s_i\le300$, $0\le d_i\le12$. For $d_i=0$ forbid $s_i=1$. Otherwise require $s_i\ge d_i$, $\min(m_{i2},m_{i3})=0$ and
$$
 d_i\le 1+\sum_j m_{ij}+\mathbf1_{\{D_i\ne1,\ b_i=0\}}.
$$
The extra unit is available because an ordinary donor ends in a single fresh maximum with a positive prefix. This allows the matched join of [Section 1](../frontiers/letters.md#1-make-one-attached-branch-pay-for-each-additional-correction) exactly as for $B_j$. The doubled donor only uses the ordinary separated join. All counts remain positive with multiplicities at most two.

Let $a_i=a(D_i)$ and set $a_{m+1}=0$. From $P_*=\mathcal L(B_4)$ form $P_0=\mathcal L(z^{a_1}P_*)$. Then
$$
 P_i=\mathcal L(F_i),\qquad F_i=z^{s_i+a_{i+1}} A^{d_i} R_i D_i P_{i-1}.
$$
Every positive $a_i$ is at least three, so the actual shifts are legal. For $d_i>0$ each of the first $d_i-1$ corrections pairs with an eligible donor. For an ordinary $D$, $AD$ has nonnegative coefficients because $D$ is a sum of $B_k$ with $k\ge2$. Thus the proof of positive coefficients, consecutive terms in degrees two and three, mean above three, monicity and absence of unit-circle zeros for the $P_i$ in [Section 2](../frontiers/letters.md#2-why-higher-powers-do-not-spoil-decoding) applies without change. In particular the count grows at least threefold per step.

## 2. Decode from the bottom of the coefficient list

Recover $F_i=[z^2]P_i+(z-1)P_i/z^2$. The signed multiplicities at roots of unity recover $d_i$ and $R_i$ as before, since neither $D_i$ nor $P_{i-1}$ has such a root. Specifically $A=z B_6/(B_2B_3)$ and $d_i$ is the larger of zero and the negative of the smaller signed multiplicity at indices two and three after subtracting proper multiples.

Divide away $R_i A^{d_i}$, strip the monomial at zero and normalize the remaining constant to one. Every $P$ or nonempty $D$ here has lowest degree two and equal first two coefficients. Therefore the linear coefficient of this normalized product is one for an absent donor and two for a present one. Its pre-normalization order at zero now gives $s_i+a_{i+1}$.

For a present donor let $h=t+2-b$. For a polynomial $\mathcal L(G)$ with $G(0)=0$, its normalized low coefficients after removing $z^2$ are exactly those of
$$
 \frac{1-G(z)/G(1)}{1-z}.
$$
The input of $P_{i-1}$ has order at least $2+a_i=h+3$, including when $i=1$. The donor's input has order $h$, leading coefficient one, next coefficient $1-b$ and value $j$ at one. Hence the normalized product agrees with $(1-z)^{-2}$ through degree $h-1$. Its first two deficits from that series at $h,h+1$ are
$$
 1/j,\qquad (3-b)/j.
$$
These recover $h,j,b$, and then $t=h-2+b$. Divide out the donor and the actual monomial to recover the preceding polynomial. The already decoded next donor determines $a_{i+1}$, so the raw shift is recovered too. This proves injectivity on histories of fixed length.

The same method allows any finite upper limits on $j,t$, with a correspondingly adjusted shift support and degree bound in the probabilistic argument. The finite calculation below uses only the stated range.

## 3. Entropy and modular orders

Evaluate at $u=27/1000$, put $\sigma=53/34$, $(\tau_2,\tau_3)=(0.797,0.948)$ and assign letter probabilities
$$
 Z^{-1} W^{-\sigma}\tau_2^{e_2}\tau_3^{e_3},\qquad
 W=\frac zu z^{s+a(D)} A^d R D,\qquad
 e_p=\operatorname{ord}_{z=1}(R D\bmod p).
$$
The padding is charged to the letter requiring it. The product of all evaluation bounds is unchanged by moving this charge one position earlier, including $a_1$ at the preliminary step. Indeed each lift costs at most $z/u$ times its multiplier. The initial extra lift contributes a constant factor independent of $m$.

For the donor order test, set $x=z-1$ and $G=z^t A^b B_j$. For $i\ge1$,
$$
 [x^i]G(1+x)
 =\binom{j+t+2}{i+1}-\binom{t+2}{i+1}
 +b\left(\binom{j+t+1}{i-1}-\binom{t+1}{i-1}\right).
$$
Find the first nonzero term modulo $p$ and subtract one from its index. This follows by writing $A=1+x^2/z$. A prime of positive donor order divides $j(j+2t+3)/2$, so only primes through 150 are needed.

[typical.py](typical.py) extends the [earlier calculation](../frontiers/letters.py). After the side product, convolve with two buckets according as the donor allows zero or one extra matched join. Bucket zero of the original array, reserved for both $m_2,m_3>0$, still blocks all positive modes. For each independent product the weighted order sum is the sum of each factor's weighted order times the other factor's mass. Directed rational bounds at scale $10^{12}$ give
$$
 0.760599091089\le Z\le0.760599118070,\qquad
 \max_p\mathbb E e_p\le0.994792,\qquad
 \min(\mathbb E e_2,\mathbb E e_3)\ge0.994.
$$
Thus $Z^{1000}/(\tau_2\tau_3)^{994}\ge144.126$. With $\ell=\mathbb E\log_2 W$, entropy exceeds $\sigma\ell$ by the strictly positive surplus $\log_2 Z-\sum_{p=2,3}\mathbb E e_p\log_2\tau_p$.

For [the all-primes argument](../large/review.md#3-the-entropy-input-and-the-all-primes-issue) the following details are important.

* The drift variables $e_p$ are independent across letters. The actual shifts overlap adjacent letters, but conditional on all side choices, donors and modes they are independent translated truncated geometric variables. They have common positive atoms at 55 and 56 and largest atom uniformly below one. The preliminary polynomial is then fixed and its degree is bounded independently of $m$.
* Each multiplier has degree below $10^6$. In the forced sums the known degree contribution includes $\deg D_i$ and $a_{i+1}$. In a window of length $J$ use $z^{343J}\prod_i(z^2-z+1)^{d_i}R_i D_i$ over that window to clear all shifts and denominator powers. This has nonnegative coefficients after $z=1+x$, and $343$ suffices since the actual shifts are at most 341. Orders at one still depend only on $R_i D_i$. Thus the same candidate-prime bounds, sequential shift exposure, backward chain and restoration argument apply. Final ordinary restoring steps can be stripped without the padded decoder.
* The entropy inequality is strict, so the argument with $m=\lfloor n/(\ell+\delta)\rfloor$ and sufficiently small fixed $\delta>0$ yields at least $2^{(\sigma+\epsilon_0)n}$ distinct unit polynomials for some fixed $\epsilon_0>0$. A unit means $\gcd(P(1),P'(1))=1$. Their counts are between $2^{\kappa n}$ and $2^n$ for some $\kappa>0$. The restoring shifts give degree at most $2^{2(\log_2 n)^4}$. These conclusions rely on the earlier stopping proof.

## 4. Balanced large branches with no entropy loss in the limit

Here is an independent way to turn the supply in Section 3 into full trees. It uses a variation on the [complex root argument](../large/review.md#4-recovering-factors-and-projecting-to-fixed-order) that accommodates different shifts. All bit logarithms in this section are binary.

Suppose $P$ is a monic nonnegative integer polynomial of degree at most $E$, with consecutive positive coefficients, $b=P(1)\le2^N$, and $\gcd(b,P'(1))=1$. Choose an integer $s$ in
$$
 [4NE,4NE+E).
$$
Assume $E,N$ integral, $E\ge2$. Let $U_{P,s}=(z^s P-b)/(z-1)$. These are monic, and any two belonging to different pairs $(P,s)$ are coprime over $\mathbb Q$ **provided the input polynomials at this level have a common lowest degree**.

Indeed a common complex root $\xi$ is nonzero and has all conjugates of modulus greater than one. Inside the unit circle strict inequality follows from $s>0$, on it the consecutive support gives strict inequality except at one, and $U_{P,s}(1)>0$. For $s\ge t$ the root satisfies
$$
 Q(1)z^{s-t}P(z)-P(1)Q(z)=0 \quad\text{at }z=\xi.
$$
This polynomial is nonzero by common lowest degree and monicity unless $(P,s)=(Q,t)$. Its degree is at most $2E$. The norm of the algebraic integer $\xi$ is at least two in absolute value. Taking norms of $\xi^s P(\xi)=b$ gives $2^s\le b^{2E}\le2^{2NE}$, impossible. The common lowest degree is essential to exclude exact translates.

To combine ordered inputs $P,Q$ use shifts in the lower and upper halves of this same interval respectively. Choose each to make its lift $\mathcal L(z^sP)=z^2 U_{P,s}$ a unit. Write $d=P'(1)$ and $V=b((z\partial_z)^2P)(1)-d^2>0$. The lifted count is $q=sb+d$ and twice $b$ times the lifted derivative is $q^2+3bq+V$. Exclude $q\equiv0$ at primes dividing $2V$ outside $b$. At primes dividing $b$, $q$ is already nonzero modulo that prime. For the second lift also exclude divisors of the first lifted count by the same one-class test. There are $O(N)$ such primes in the applications below, since $\log E=o(N)$. [The elementary shift sieve](../large/review.md#2-a-sieve-adequate-for-the-new-scales) supplies admissible shifts provided each half has length at least $2^{(\log N)^4}$. Choose the least allowed shift in each half.

The product of the lifts is realized by a separated join. It is a unit by the product rule and coprimality of the two counts. It has lowest degree four, is monic and has consecutive coefficients. The map on ordered input pairs is injective. Cancel the factor $z^4$ and apply pairwise coprimality to the two products, whose factors all have positive degree. The two disjoint shift ranges identify the order. Thus the two inputs may be drawn independently, even if equal.

For an explicit large family take $r=2^{\lfloor(\log N)/2\rfloor}$ leaves, each from Section 3 with budget $n=\lfloor(1-\xi_0)N/r\rfloor$ and a small fixed $\xi_0>0$ with $(\sigma+\epsilon_0)(1-\xi_0)>\sigma$. Start with degree bound $E_0=\lceil2^{1.2(\log N)^4}\rceil$, more than sufficient since $\log n\sim(\log N)/2$. Set $E_{i+1}=16NE_i$. This bounds each parent degree and $\log E_i\le1.2(\log N)^4+O((\log N)^2)$ through all $\log r$ levels. The log count added at each single lift is at most $\log(4NE_i+2E_i)=O((\log N)^4)$ by the degree bound. Across the whole tree this costs $O(r(\log N)^4)=o(N)$, so all intermediate counts obey the assumed $2^N$ bound. The initial inputs have lowest degree two, even after restoration, and at later levels all have lowest degree four.

Consequently at least $2^{\sigma N}$ distinct realizable unit polynomials remain, of count between $2^{\kappa' N}$ and $2^N$ for some $\kappa'>0$, and degree below $2^{2(\log N)^4}$. Even the smallest leaf has exponentially many preimages in $\sqrt N$. Both children of the last join have log count of order $N$. The two lifts are actual spare vertices with separate large inputs. This conclusion concerns the **existence** of such representations. Smaller representations of individual offsets are not excluded.

## 5. Transfer and limitations

The private-prime stage of [the earlier projection](../large/review.md#4-recovering-factors-and-projecting-to-fixed-order) only requires monicity, nonnegative coefficients with consecutive support, unit counts with the exponential cutoffs, and the degree bound just obtained. Its lifted factors have the required fresh terminal maximum. Thus either the single-history family or the balanced family can serve as input. Use those estimates and the fixed-order descent of [Section 6](../large/review.md#6-a-stronger-third-bin-bound) with $T=4L/\sigma$, $K=2^{240}$ and $\epsilon=10^{-5}$. The cost inequalities $800/\sigma<600$ and $2400/(\sigma\sqrt K)<\epsilon$ still hold.

The [exact schedule](typical_schedule.py) keeps the same order caps and changes the initial count cost to $(1/\sigma+\epsilon)L$. It gives log count and log degree bounded by $A_0 L$ with $A_0=2.6616$. The reciprocal mass exponent exceeds $s_0=0.35846$ since $1-1/\sigma-2\epsilon>s_0$. For prime placement use $Y=5.6819$, so $Y-2A_0-s_0=0.00024$ and $s_0/Y>0.063087$. The [prime and collision estimates](../audit/inputs.md#3-prime-distribution-and-collisions) would give the stated dyadic exponent. Apply [the transfer](../transfer.md) with $\theta=0.063083$, $\delta=0.063085$, $\lambda=0.499999$, $\epsilon'=10^{-7}$. Then $2(\lambda+\epsilon')<1$ and $\theta\lambda(1-\lambda-\epsilon')>0.01577$.

The earlier coefficient calculation in [letters.md](../frontiers/letters.md) appears consistent with its inputs. I found no failure in its correction pairing, signed multiplicity inversion or order calculation. This new result inherits the all-primes stopping argument, growing and fixed-order projections, uniform prime estimate and typical transfer. None of those are proved by the finite checks here. In particular the [five-sixths obstruction](../frontiers/tree.md) still rules out reaching exponent one with the small-prefix placement used in Section 5. The balanced construction improves structural flexibility, and its full-polynomial injectivity alone gives no low-order injectivity.

## Reproduction

Run from this directory with Python 3.9 or later.

    (python3 -B typical.py && python3 -B typical_schedule.py && python3 -B typical_check.py) | diff -u typical.txt -

The [direct checks](typical_check.py) test the two low-coefficient deficits for every donor, compare all 182,420 modular orders against the actual output coefficients, verify four weak coefficients and positivity under both maps on 57 donor and matched or ordinary joined examples, and test 100 ordered pairs for coprime unit lifts. They also reproduce unit-circle roots in the two excluded classes. The [transcript](typical.txt) is a numerical and finite algebra audit. The asymptotic claims await independent review.
