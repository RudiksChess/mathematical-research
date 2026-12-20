# Independent changes at one prime, and disjoint families of offsets

**Rudik Rompich · research draft prepared with OpenAI Codex**

Let $h,d,e,f$ denote the first four coefficients of the weak hare cut series. For a both-positive prefix with at most two of each letter and $d=p$ prime, a nonzero $e\bmod p$ belongs to [the target set](../transfer.md) $S_p$. An $r$-dimensional cube here means the $2^r$ *distinct* residues $a+\sum_i\epsilon_i w_i$ with independent binary digits. The weights are elements of a cyclic group. No vector space independence is assumed.

**Finite result.** At one certified 86-digit prime the construction gives 53,248 different nonzero offsets with exactly the same prefix count $b>p^{17/18}$. There are twelve independently adjustable branches, each with count above five million. The [transcript](cube.txt) records the prime and the extremes. This counts offsets in $S_p$. Converting such offsets into row entries is a separate problem.

**Conditional asymptotic result.** Assuming the normalized record supply and prime estimate used in [the typical-row draft](typical.md), on each sufficiently large dyadic interval there are disjoint cubes inside the $S_p$, disjoint at each prime, of dimension $\gg\log y/\log\log y$, with
$$
 \sum_{y<p\le 2y}\frac{\#\{\text{selected cubes at }p\}}p
 \ \ge\ y^{0.063087}.
$$
Here the exponent counts whole cubes. The proof below uses the slack in the existing placement, so the typical coefficient stays at $0.01577$. The asymptotic construction has small prefixes compared with the [new necessary range](inventory.md). One large-prefix example does not change that.

## 1. A switch one coefficient deeper

Use $z=(1-u)^{-1}$ and $A=1+u^2 z$. The [ordinary and matched joins](../large/high/words.md) on a word ending in a fresh maximum with both-positive nonempty prefix multiply its series by $z^3$ or $z^3 A$ respectively. They retain positivity under both maps. A separated join multiplies the series, and a tight word adds a factor $z^s$ for $s\ge2$. All joins below use disjoint alphabets in descending order before appending a new maximum.

Start with the respective words
$$
 I=(7,3,4,5,2,2,6,7,1,8,8,9),\quad
 J=(8,7,8,5,5,4,4,6,9,9,10,2,2,1,3,11,12).
$$
Their first four coefficients are $(216,1201,4692,15194)$ and $(216,1633,8606,37019)$. The counts under tortoise are 54 and 132, and before the fresh last letter they are 5 and 11. These words arose by searching for equal $h$, equal $d\bmod h$, and equal $e\bmod h$ **after aligning** $d$ by translations. Here $z^2 I$ and $J$ have the same first two coefficients, with quadratic difference $-4\cdot216$. Thus four factors $A$ reconcile the quadratic coefficients. Their cubic difference after this correction is $-578$.

Take three additional words. Start at $(1,2)$, use a tight shift of size $0,3,4$ respectively (zero means no change), then lift by a fresh maximum. Their counts are $5,11,13$. Apply the matched option to $I$ and all three auxiliaries and include the extra shift two on $I$. In the other construction use the ordinary option on $J$ and each auxiliary. Join the four words in each construction. The common factor $z^{12}$ times the three auxiliary series multiplies the cubic difference by $715$. The resulting first four coefficients are
$$
 (H,D,E,F+\epsilon\Delta)=(154440,4849747,80243121,929662893-413270\epsilon)
$$
for $\epsilon=0,1$. The [independent word recurrence](cube.py) checks this directly. In particular $\gcd(H,D)=1$.

Pad either word by $s\ge2$ and append a fresh maximum. The lift on weak series $P$ is $z(P-P(0))/u$, so the new record has the form
$$
 (q,d_s,e_s+\epsilon\Delta),\qquad q=D+sH,\quad
 d_s=q+E+sD+\binom{s+1}2H .
$$
In particular $2H d_s=q^2+3Hq+K$ with $K=2HE-D(D+H)\ne0$. This gives arbitrarily many pairwise coprime choices with $\gcd(q,d_s\Delta)=1$. For example, choose sufficiently large primes $q\equiv D\bmod H$, using the prime number theorem in a fixed reduced progression. Composite $q$ satisfying the same gcd conditions work too.

## 2. Recovering the digits

Select $r$ such donors and put $b=\prod_i q_i$, $D_*=\sum_i (b/q_i)d_i$. Combine them, reserving $3r$ tight units for the ordinary or matched options on the donors themselves. Each matched choice adds $q_i$ to its quadratic coefficient relative to the ordinary option, by the formula for $A$. At any prime $p=D_*+tb$ with $t\ge3r+2$ use the remaining tight shift $t-3r$. The possible offsets, before deleting zero, include
$$
 E_*+jb+\Delta\sum_{i=1}^r \epsilon_i b/q_i \pmod p,\qquad 0\le j\le r.
$$
Only the number $j$ of matched choices matters. If $rb+|\Delta|\sum_i b/q_i<p$, equality of residues gives integer equality. Modulo $q_i$ all other terms vanish in the difference. Its own weight is a unit, so the digit agrees. Then $j$ agrees. Hence at most one of the $(r+1)2^r$ outputs is lost at zero.

The [program](cube.py) uses $r=12$ and $t=21598$. It proves primality by the following elementary order certificate. For each prime divisor $\ell$ listed for $p-1$, it verifies a base whose $(p-1)$st power is one modulo $p$ and whose power at $(p-1)/\ell$ differs from one by a unit modulo $p$. Thus every prime divisor of $p$ has predecessor divisible by the full listed prime powers. Their product exceeds $\sqrt p$. Recurse on the listed primes, using trial division at the leaves. The program checks both seeds, all 48 separate donor words and the final convolution, then enumerates the residues. It does not invert each full long word. Negative controls repeat a donor and shrink the modulus. Both changes destroy injectivity in the tests.

[Cube.lean](Cube.lean) verifies the two difference identities and digit recovery for any finite index set, including the extra slope. The theorem assumes the weight divisibilities, unit conditions and width bound. The [axiom output](lean.txt) covers these arithmetic lemmas only.

### Prescribing arbitrary branching depth

For every fixed depth $k$ and every $r\ge1$ there are infinitely many primes with at least $(r+1)2^r-1$ nonzero offsets at a common prefix count, each admitting a representation with $r$ branches carrying complete binary subtrees of depth $k$. There is no prefix exponent guarantee in this assertion.

Indeed take a unit subtree $W$ from the [two-root induction](../audit/distinct.md) with $m=H(W)$ coprime to $H$. In the last step, include the fixed prime divisors of $H$ in the forbidden list for the lifted count. If such a prime already divides the earlier product count then its derivative is a unit there, so no new restriction is needed. One can start at depth at least one and retain any desired smaller depth inside it. The [direct check](depth.py) uses this avoidance at every step.

Join $W$ to each of the two aligned seeds before padding. The common count becomes $mH$ and the common derivative becomes $mD+H D(W)$, coprime to $mH$ by reduction at the two factors. The first difference stays at order three, now $m\Delta$. Section 1 therefore supplies arbitrarily many distinct large prime donor counts for the modified pair. Each donor retains the subtree of $W$. Fix $r$ such counts. Since $(D_*,b)=1$, the fixed progression $D_*+tb$ contains infinitely many primes, and all sufficiently large ones obey the width condition in Section 2. This proves the assertion. The [depth transcript](depth.txt) checks actual words through depth three and coefficient arithmetic through depth ten, with 1,024 large leaves. It makes no primality claim for the depth-ten sample.

## 3. Planting whole cubes before prime placement

Take binary logs, $A_0=2.6616$, $s_0=0.35846$, $Y=5.6819$, $\mu=0.000002$, $L=(\log_2 y)/Y$. Use the [normalized supply before placement](typical.md#5-transfer-and-limitations). Each record has count $h\le2^{A_0L}$, degree at most this large, derivative $d$ coprime to $h$ and invariant $N=2he-d(d+h)$. Retain one representative per $(h,d\bmod h,N)$, with total reciprocal mass between $2^{s_0L}$ and $2^{s_0L}+1$. This uses the equivalence with normalized order-two records, since the derivative can be translated to a common representative and $N$ then recovers $e$.

Set $r=\lfloor10^{-6}L/\log_2 L\rfloor$. Choose a pool of $\lceil 4L/\log_2 L\rceil$ donor primes $q\equiv D\bmod H$ in $(CL,2CL]$ for a sufficiently large fixed $C$. The fixed-modulus prime number theorem suffices. Each $h$ misses at least $r$ pool primes by the count budget. Assign a valid $r$-subset to each record. There are $2^{o(L)}$ subsets, hence one fixed choice retains mass $2^{s_0L-o(L)}$ or more. Its product $b\le 2^{\mu L}$ eventually.

Join the donors to each retained word without the extra matched options of Section 2. The joined count and derivative are $m=bh$, $d'=bd+hD_*$, coprime by reduction at $h$ and at each $q_i$. Every prime $p\equiv d'\bmod m$ in the target interval admits a shift $(p-d')/m\ge2$ for large $L$, because $d'/m\le 2^{A_0L}+O(rL)$ and $Y>2A_0+\mu$. All digits share this progression. The uniform [prime estimate and partial summation](../large/review.md#5-referee-checklist-for-the-rest-of-the-proof) apply since $Y/2>A_0+\mu$. Summing over records, the reciprocal mass of hits before removing collisions is at least
$$
 2^{(s_0-\mu)L-o(L)} .
$$
Here one hit counts once per record regardless of its $2^r$ digit choices. Their offsets differ by the weights $h\Delta b/q_i$ and have total span below $p$ for large $L$.

**Keeping entire cubes disjoint.** For a choice $v$ of digits let $N_v$ denote the donor product invariant. The joined invariant is $N'=b^2 N+h^2 N_v$ by multiplication of weak series. A tight shift leaves it unchanged and the offset is $N'/(2m)\bmod p$. Since $N'\equiv-(d')^2\bmod m$, the fraction $N'/m$ is reduced and nonzero.

Two records hitting at one prime can give identical rational fractions only if their joined counts agree, hence $h$ agrees. They then have the same $d\bmod h$ by the common hit. Comparing invariants gives $b^2\mid N_v-N_w$. But
$$
 N_v-N_w=2b\Delta\sum_i(v_i-w_i)b/q_i .
$$
All donor primes are large and odd. Dividing by $b$ and reducing modulo each $q_i$ forces identical digits. Thus $N$ agrees as well, giving the original record back.

For different rational fractions equality of offsets forces the prime to divide the nonzero cross difference. All numbers have $O(L)$ bits by the degree and count bounds, so only $O(1)$ primes above $y$ can do this per pair. The same bound applies to zero offsets. Delete an entire cube at a prime whenever one of its vertices is zero or involved in a collision. There are at most $2^{(A_0+s_0)L+O(1)}$ records, and $2^{2r}=2^{o(L)}$. Thus the removed reciprocal mass is at most
$$
 2^{(2A_0+2s_0-Y)L+o(L)}=o(2^{(s_0-\mu)L-o(L)})
$$
since $2A_0+s_0+\mu<Y$. Finally $s_0-\mu>0.063087Y$. This proves the conditional assertion. The numerical margins and a small independent product test are in [plant.py](plant.py).

## 4. Why the construction still has a ceiling

In the pure family of Section 2 each $q$ specifies its shift. The choices of donors with distinct counts form a subset of the integers in a fixed progression. At a fixed product $b$ the possible factorizations into pairwise coprime counts can be numerous, so counting divisors alone would be unsafe. Instead for every $\epsilon>0$ the sum over unordered subsets of $b^{-1-\epsilon}$ is bounded by $\prod_{q\ge2}(1+q^{-1-\epsilon})<\infty$. Even allowing four local options per count replaces the summand in each factor by $4q^{-1-\epsilon}$ and keeps convergence. Each progression contributes $O(1/b)$ on a dyadic interval. Hence this family alone has reciprocal mass $O_\epsilon(y^\epsilon)$, despite its large fibers. The [discount lemma](inventory.md#4-charging-large-side-branches-inside-arbitrary-trees) restricts use of these same donors even inside much larger trees. To attack the typical quarter one needs a source of many different low-order records as well as independently adjustable offsets.
