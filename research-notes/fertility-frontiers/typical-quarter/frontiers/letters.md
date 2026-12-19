# More distinguishable branches and a proposed typical coefficient of 0.01426

**Research draft for Rudik Rompich · 19 December 2026 · prepared with OpenAI Codex**

The local result is a larger decodable family of positive cut polynomials and an exact entropy certificate. The asymptotic conclusion also uses the earlier projection, arithmetic and transfer arguments, which remain research drafts. The finite checks below cannot verify those arguments.

Write $H,T$ for the numbers of preimages under hare and tortoise. A prefix $Y$ has each letter at most twice and $H(Y)T(Y)>0$. For a prime $p$ let $S_p$ collect the nonzero three-piece cut counts modulo $p$ at two-piece cut count $p$, as in the [transfer](../transfer.md). Subject to the dependencies in Section 4, the proposed improvement is
$$
 \sum_{y<p\le 2y}|S_p|/p\ge y^{0.05706}
$$
for all sufficiently large $y$. In particular for some $\eta>0$ all but $O(X^{1-\eta})$ integers $n$ in $(X,2X]$ would have at least
$$
 \exp\!\left(0.01426\frac{(\ln X)^2}{\ln\ln X}\right)
$$
distinct tortoise counts at hare count $n$ on double-occurrence targets, each at least this large. This includes a relative density one set of primes. The earlier figure was [0.01298](../large/review.md). The goal remains $1/4$ with arbitrary fixed slack.

## 1. Make one attached branch pay for each additional correction

Use $z=(1-u)^{-1}$, $A=z-1+z^{-1}=1+u^2z$, $\mathcal L(f)=z^2(f-f(1))/(z-1)$ and $B_j=\mathcal L(z^j)=z^2+\cdots+z^{j+1}$. Write the weak hare cut series as a polynomial $P(z)$. Begin with $\mathcal L(B_4)$. One step replaces $P$ by
$$
 Q=\mathcal L(MP),\qquad M=z^s A^d R,\qquad R=\prod_{j=2}^{150} B_j^{m_j}.
$$
Take $0\le m_j\le8$, $s\le300$. Use either

* $d=0$, $s=0$ or $s\ge2$, or
* $1\le d\le12$, $s\ge d$, $d\le1+\sum m_j$, and $\min(m_2,m_3)=0$.

The earlier alphabet had $d\le1$. The key is to use the [extra constructor in the every-prime draft](../next/typical.md) **inside** a history. An ordinary separated join multiplies two series. Each $B_j$ is a donor $Yv$ with $Y$ tight of series $z^j$ and $v$ a new maximum. For a positive word $W$ on a higher disjoint alphabet, the word $WvYvmm$ with fresh largest $m$ has series
$$
 z A\,G_W B_j.
$$
Indeed both interior boundaries force hare cuts, so the three-block rule contributes $(1-u+u^2)z^2=zA$ in addition to the donor and $W$. Tortoise has the positive split $W\mid vYv$ before the final maxima. The donor uses its second $v$, and no other existing multiplicity changes.

For $d>0$ use this operation on $d-1$ of the donors in any fixed order, and ordinary joins on the rest. The result has series $z^{d-1} A^{d-1} R P$. Follow it on a lower alphabet by a tight word of parameter $s-d+2\ge2$ and append a doubled fresh maximum. The [two-block rule](../../round10/polynomials.md#the-family) sends a series $G$ paired with a tight word of parameter $a$ to $\mathcal L(Az^{a-1}G)$. This gives the stated $Q$ with positive tortoise count. For $d=0$ use the earlier ordinary step. All letters occur at most twice. Different orders of assembling the same letter are never counted separately.

## 2. Why higher powers do not spoil decoding

For $j\ge2$,
$$
 A B_j=z(1-z+z^2)(1+\cdots+z^{j-1})
       =z\left(1+\sum_{i=2}^{j-1} z^i+z^{j+1}\right).
$$
Thus for $d>0$ we can write $MP=A f$ where $f=z^s A^{d-1}RP$ is a product of monic nonnegative polynomials. Each correction inside $f$ is paired with a distinct side factor. In particular every exponent in $f$ is at least three since $P$ starts in degree two and $s\ge1$. For $d=0$ set $f=MP$. Its exponents are at least two.

On a monomial $z^j$, the ordinary output is $B_j$. For the final corrected lift it replaces $z^{j+1}$ in $B_j$ by $z^{j+2}$. Thus $Q$ is monic, nonnegative, with positive coefficients in degrees two and three and lowest exponent two. The coefficient-weighted mean $g(f)=f'(1)/f(1)$ exceeds three by induction, starting with $g(B_4)=7/2$. All extra factors in $f$ have nonnegative mean. The mean after lifting is at least $(g(f)+3)/2$ by size bias, and the count grows by at least a factor three.

For $|\zeta|=1$, $\zeta\ne1$, induct on $P(\zeta)\ne0$ and $|A(\zeta)P(\zeta)|<P(1)$. Since $f/P$ has nonnegative coefficients, both modes satisfy $|(MP)(\zeta)|<(MP)(1)$, using consecutive coefficients for ordinary mode. This gives $Q(\zeta)\ne0$. For $h=|\zeta-1|$ we have $A(\zeta)=1-h^2$. Up to $h=\sqrt2$ use consecutive support of $Q$ at degrees two and three. For larger $h$, $|A(\zeta)Q(\zeta)|/Q(1)\le 2(h^2-1)/(hg(f))\le3/g(f)<1$. The initial lift from $B_4$ satisfies the same calculation directly.

Since $MP$ has zero constant term, $Q$ recovers $MP$ as $[z^2]Q+(z-1)Q/z^2$. Use $A=zB_6/(B_2B_3)$. Orders at primitive roots for $j=150,\ldots,2$ determine the signed multiplicities $a_j$ of the $B_j$ by descending subtraction of proper multiples. There is no contribution from $P$. Then
$$
 d=\max(0,-\min(a_2,a_3)),\qquad
 m_2=a_2+d,\quad m_3=a_3+d,\quad m_6=a_6-d.
$$
All other multiplicities are unchanged. The order at zero is $2+s-d+2\sum m_j$, so $s$ is determined and division recovers $P$. This is an inverse at each step of a fixed-length history. Allowing $m_2,m_3>0$ simultaneously in positive mode would break it, already for $z A B_2B_3=z^2 B_6$.

## 3. Entropy and preservation of units

Take $u=38/1000$, $z=(1-u)^{-1}$ and $\sigma=46/31$. Give each allowed letter probability
$$
 Z^{-1} W^{-\sigma}\tau_2^{e_2}\tau_3^{e_3},
 \qquad W=zM(z)/u,\quad (\tau_2,\tau_3)=(0.834,0.979),
 \qquad e_p=\sum_j m_j(p^{\nu_p(j)}-1).
$$
The evaluation grows by at most $W$ since $\mathcal L(MP)(z)=(z/u)((MP)(z)-(MP)(1))$. At 1 modulo any prime, $A$ and $z$ are units, so the order of $M$ is exactly $e_p$.

[letters.py](letters.py) uses the [earlier rational power routine](../../round18/analytic.py). Its array stores weight and weighted order sums separately for every prime through 150. After handling $m_2,m_3$, bucket zero is reserved for the case both are positive. All other buckets record $\min(12,1+\sum m_j)$, the largest allowed $d$. Add one factor at a time by convolution, adding its order times the old weight before multiplying by its weight. At the end sum over all allowed modes and shifts. Rounding each nonnegative sum and product outwards at scale $10^{12}$ gives
$$
 0.821587085475\le Z\le0.821587105403,\quad
 \max_p\mathbb E e_p\le0.996051,\quad
 \mathbb E e_2\ge0.996,\quad\mathbb E e_3\ge0.994.
$$
Consequently $Z^{1000}/(\tau_2^{996}\tau_3^{994})\ge215.884>1$. With $\ell=\mathbb E\log_2 W$, entropy in bits exceeds $\sigma\ell$ since the entropy surplus is $\log_2 Z-\sum_{p=2,3}(\mathbb E e_p)\log_2\tau_p$.

For application of the [all-primes argument](../large/review.md#3-the-entropy-input-and-the-all-primes-issue), the following details change.

* The conditional shift distribution given side and mode is a truncated geometric law with a common positive mass at **12 and 13**. These replace two and three in the fair-coin decomposition. The maximum atom is uniformly below one. The mean is above three for every mode.
* $M=z^{s-d}(z^2-z+1)^dR$ is polynomial, monic, with degree below $10^6$. The forced-sum argument still compares leading degrees $s+d+\deg R$ in the successive denominators. In a window of length $J$, $z^{302J}\prod_i(z^2-z+1)^{d_i}R_i$ clears the shifts. The factor $1+x+x^2$ after $z=1+x$ still has nonnegative coefficients in all powers. Hence the positivity and small-degree alternatives for the candidate-prime test are unchanged.
* The negative drift needed for inactive runs follows from the strict order margin above. The proof of restoration uses only positive variance, monicity, the degree bound and the ordinary shift identity. The $\sqrt m$ restoration steps for a history of length $m$ are understood with the factor two and rounding in the earlier proof. Their positions are fixed, and their arbitrary large shifts are decodable by the ordinary inverse.

It follows by the same stopping and restoration argument that the supply of distinct unit polynomials at count at most $2^n$ is at least $2^{(46/31)n}$ eventually, with the same lower exponential count cutoff and degree bound as there. This is an input before projection. It is not a count of distinct residues.

## 4. Conditional transfer of the gain

Use [Sections 1–6 of the earlier audit](../large/review.md) with $\sigma=46/31$, $T=4L/\sigma$, $\epsilon=10^{-5}$ and $K=2^{240}$. No origin or primitive-root decoding is needed after the final restoring steps. The private-prime argument only uses monic nonnegative inputs with consecutive positive coefficients, the unit property, degree $2^{2(\log_2 n)^4}$ or less and exponential count bounds. The growing-order costs still fit since $800/\sigma<600$. The fixed-order schedule depends on the initial cardinality cap one, so the same three-lift bins work. The schedule's log-count cost starts lower, at $(1/\sigma+\epsilon)L$.

The [exact schedule](schedule.py) gives $A=2.694$ for the final upper bounds on log count and log degree per $L$. The reciprocal mass exponent exceeds $s_0=0.32606$ since $1-1/\sigma-2\epsilon>s_0$. At $Y=5.7142$, $Y-2A-s_0=0.00014$. Thus the [prime placement and collision calculation](../audit/inputs.md#3-prime-distribution-and-collisions) has strict slack and $s_0/Y>0.05706$. Apply [the transfer](../transfer.md) with $\theta=0.05705,\delta=0.057055$, $\lambda=0.499999$, $\epsilon'=10^{-7}$. The exact inequalities $2(\lambda+\epsilon')<1$ and $\theta\lambda(1-\lambda-\epsilon')>0.01426$ give the stated coefficient.

The proof still depends on the earlier modular stopping argument, private-prime recovery, growing and fixed order projections, prime estimate and typical transfer, including the [uniform progression estimate](../transfer.md#2-distribution-of-the-auxiliary) used there. No formal verification of that chain is claimed. This alphabet permits many more local attachments, but the new side donors have bounded size and the history is still a single spine. The [unrestricted obstruction](tree.md) explains why this cannot settle the typical quarter on its own.

[Direct word checks](wordcheck.py) compare four cut coefficients against the binary inverse recurrence on 270 distinct one-step polynomials, every positive mode at its minimum padding and a history that changes modes. Those checks test realizability independently of the floating-point search used to choose the law.
