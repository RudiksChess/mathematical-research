# Prescribing cut coefficients on almost every prime row

**Research draft for Rudik Rompich, developed with OpenAI Codex.** The first two results below are independent of the previous entropy and prime-supply drafts. Section 5 assumes a supply of prime labels. These proofs await independent review. No claim of priority or Lean verification is intended.

## 1. Statements

Let $G_W(u)=\sum_{j\ge0}c_j u^j$ count weak cuts of a word, with $c_j$ the sum of products of hare fertilities over splits into $j+1$ consecutive pieces, empty pieces allowed. Write $h,d,e$ for $c_0,c_1,c_2$. All words here are nonempty, positive for both sorting rules and have at most two copies of each letter. At $d=p$ prime, $e\bmod p\ne0$ gives a member of [the project's offset set](../research-notes/fertility-frontiers/typical-quarter/transfer.md) by appending a fresh maximum.

Fix $k\ge2$. A modulus $m\ge2$ is **allowed** if all its prime factors exceed a constant depending only on $k$. At $k=2$ we can take **every** $m$ coprime to six.

**A. Local prescription.** For every allowed $m$ one can prescribe $c_0,\ldots,c_k$ modulo $m$ arbitrarily subject to $c_0$ being a unit. At order two exactly **eleven** standard donors suffice in the worst case, followed by tight padding. At higher orders $2k+1$ suffice above a prime cutoff depending on $k$. The representation count in (2) over prime fields has relative error $O_{k,r}(\ell^{-1/2})$.

**B. Prime rows without a prior growth hypothesis.** Fix $B>0$ and $0<\eta<1/(k+2)$. Put $L=\log\log X$. For a relative density tending to one of the primes $p\in(X,2X]$, the following holds simultaneously for every allowed $m\le L^\eta$ and every assignment
$$
 c_0\equiv H,\quad c_2\equiv E_2,\ \ldots,\ c_k\equiv E_k\pmod m,\qquad (H,m)=1.
$$
There are witnesses with **exactly** $d=p$ giving at least $L^B$ distinct nonzero offsets modulo $p$ for each assignment.

**C. Power version under a prime-label hypothesis.** Suppose for $y^{1-o(1)}$ primes $b\in(y,2y]$ we have at least $y^\alpha$ distinct unit derivative labels at count $b$, with $0<\alpha<1$, as specified in Section 5. For every $0<\delta<\alpha/(2+\alpha)$ there is $\nu>0$ for which B holds with $X^\nu$ in place of $L^\eta$, and $X^\delta$ in place of $L^B$, with a power saving in the exceptional set. The hypothesis is needed at every large $y$ for this conclusion at every large $X$.

These are prescriptions for integer coefficients **before** reducing $e$ modulo $p$. They do not imply equidistribution of the least positive representatives of $S_p$ modulo $m$. Distinctness is asserted within each assignment. Do not add the lower bounds over assignments.

## 2. A curve obtained from one family of words

Use the [cut identities and standard donor](../research-notes/fertility-frontiers/round8/construction.md). A separated join puts the higher alphabet first and appends a fresh maximum. It multiplies series. Tight padding by $s\ge2$ multiplies by $z^s$, $z=(1-u)^{-1}$. For odd $q\ge9$ start with the word $12$, pad by $(q-5)/2$, and append a fresh maximum. Its series, written in the variable $z$, is
$$
 P_q(z)=\frac{z^2}{z-1}\left(z^{(q-1)/2}+z^{(q+1)/2}-2\right).
$$
In particular
$$
 h=q,\qquad d_q=(q^2+6q+1)/4,\qquad (q,d_q)=1.
$$
For a series of unit count $h$ put $z=\exp t$, $u=1-\exp(-t)$ and define
$$
 \lambda_j(G)=[t^j]\log(G(1-\exp(-t))/h).
$$
All series expressions are truncated at order $k$. Denominators here involve only primes $\le k+1$ and factors of $2h$. These coordinates add under joins. Padding adds $s$ to $\lambda_1=d/h$ and leaves all subsequent coordinates unchanged. Each $\lambda_j$ is $c_j/h$ plus a function of earlier normalized coefficients, since $u=t+O(t^2)$. Thus for fixed unit $h$ and specified $d$, controlling orders $2,\ldots,k$ is exactly the required prescription.

Write $f_j(q)$ for $[t^j]\log(P_q(\exp t)/q)$. We have
$$
 P_q(\exp t)=\exp(2t)\frac{2\exp(qt/2)\cosh(t/2)-2}{\exp t-1}.
$$
The coefficient of $t^i$ before division by the count is polynomial in $q$ of degree at most $i+1$. After division by $q$ each positive coefficient has at most a simple pole at zero. For $i=1$ its residue is $1/4$. In the logarithm only the product of $j$ linear terms can create a pole of order $j$. Consequently
$$
 f_j(q)=\frac{(-1)^{j-1}}{j4^j}q^{-j}+\sum_{i=1-j}^j a_{ji}q^i. \tag{1}
$$
Distinct pole orders rule out cancellation in any nonzero linear combination. At order two direct expansion gives
$$
 V(q)=2f_2(q)=\frac{q^2+2-3q^{-2}}{48},\qquad
 2\lambda_2(G)=\frac{2he-d(d+h)}{h^2}.
$$

### Exactly eleven standard donors suffice at order two

The minimum here is a **uniform** number for the specific family $z^s\prod_{i=1}^r P_{q_i}$. Counts $q_i$ are odd integers at least nine. They need not be prime for this local statement. The lower bound does not apply to all words.

To prescribe $(h,d,e)$ it suffices to prescribe the product $H$ of the $q_i$ and the sum $v$ of their $V(q_i)$, then pad to fix $d$. Indeed $e=(h^2 v+d(d+h))/(2h)$.

First let $\ell\ge17$ be prime. Take one donor at $H$ and five inverse pairs $(x,1/x)$ modulo $\ell$. Each pair adds $(4-2(x^2+x^{-2}))/48$. For $z=x^2$ running over the nonzero squares, $z+1/z$ identifies exactly inverse orbits. The unrestricted image $A$ has size $(\ell+3)/4$ if $\ell\equiv1\bmod4$, and $(\ell+1)/4$ otherwise, by counting fixed points. Restrict the first pair to $x^4\ne1$, losing respectively two or one image values to give $A_*$. In the two cases
$$
 |A_*|+4|A|-4=(5\ell-9)/4\quad\text{or}\quad (5\ell-15)/4,
$$
both at least $\ell$. The [Cauchy–Davenport theorem](https://www.math.cmu.edu/~af1p/Teaching/AdditiveCombinatorics/PolynomialMethodClassNotes.pdf#page=32) therefore fills the field. This first pair supplies two independent columns in the Jacobian of product and sum. After scaling, the columns are $(1,qV'(q))$, with $qV'(q)=(q^2+3/q^2)/24$ different at $x$ and $1/x$.

For the four smaller primes the following exhaustive recurrence checks nonsingularity. Put $w(x)=x^2+3/x^2$. Start with $R_1=\{(x,V(x),w(x)):x\ne0\}$. At each step, for every state $(h,v,a)$ and each nonzero $x$, insert
$$
 (hx,v+V(x),\,a\ \text{if }a=w(x)\text{ and }\bot\ \text{otherwise}).
$$
Here $\bot$ is absorbing and records two different column slopes. By induction the states are exactly the attainable products and sums with the indicated rank data. The numbers of states with last entry $\bot$ at step eleven are $20,42,110,156$ at $\ell=5,7,11,13$, respectively, each $\ell(\ell-1)$. The [executable recurrence](local_branching.py) uses only integer arithmetic.

Lift the **eleven individual variables** as in Section 3. The inverse pairs only choose an initial point modulo the prime. Keeping them paired would prevent adjustment of the product.

**Why ten fail.** Modulo $25$ target product one and variance sum ten. Modulo five, let $j$ count the nonsquares among the ten units. Product one forces $j$ even. The variance is zero on squares and a single nonzero value on nonsquares modulo five, so $5\mid j$. Thus every input is congruent to $\pm1$, or every input is congruent to $\pm2$, modulo five.

In either case write $q_i=\pm a(1+5t_i)$ modulo $25$ with common $a=1$ or $2$. The product constraint fixes the sign product and $5\sum t_i$ modulo $25$. For $a=1$ these are $+1,0$ and for $a=2$ they are $-1,0$ since $2^{10}\equiv-1\bmod25$. By evenness and first-order expansion the variance sum is $10V(a)$, respectively zero or five modulo $25$. Neither equals ten. Any shorter tuple could be extended by a donor congruent to one with zero variance. Thus eleven is sharp. For example the forbidden raw triple is $(h,d,e)=(1,1,6)\bmod25$.


**An actual prime witness.** Use the eleven donors in order
$$
 (13,17,23,37,43,47,53,67,83,113,9)
$$
and pad by $180$. Direct inverse recursion on the resulting 448-letter word and separate multiplication of the individual series give
$$
 (h,d,e)=(113929939008990351,\ 36782753232731927851,\ 5995848244954836912481).
$$
This realizes the missing triple modulo $25$. The offset is $259468019532672768$. The script verifies primality of $p=d$ by completely factoring $p-1$ by small certified primes and checking that $11$ has order $p-1$ modulo every prime divisor of $p$. Indeed it checks $11^{p-1}=1\bmod p$ and $\gcd(11^{(p-1)/t}-1,p)=1$ for each prime $t\mid p-1$. Every prime divisor is thus at least $p$.

## 3. Arbitrary fixed order via mixed character sums

On $G_\ell=\mathbb F_\ell^\times\times\mathbb F_\ell^{k-1}$ use multiplication in the first coordinate and addition in the rest. Write $\gamma(q)=(q,f_2(q),\ldots,f_k(q))$. For $\ell>2k+3$ every nontrivial character has
$$
 \left|\sum_{q\ne0}\chi(q)\exp\left(\frac{2\pi i}{\ell}\sum_{j=2}^k a_j f_j(q)\right)\right|
 \ll_k \sqrt\ell .
$$
If the additive part vanishes this is orthogonality. Otherwise (1) gives a pole of order between two and $k$ at zero, impossible for an Artin–Schreier difference plus a constant because any pole of such a difference has order divisible by $\ell$. The rational functions have bounded degrees. Apply the rational mixed sum bound in [Cochrane and Pinner, equation (1.4)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2), with multiplicative argument $q$. Omitting a regular point at infinity costs at most one.

For $r\ge2k+1$ fixed, Fourier inversion on $G_\ell$ counts ordered representations of every target as a product of $r$ curve points. The count is
$$
 \frac{(\ell-1)^r}{(\ell-1)\ell^{k-1}}+O_{k,r}(\ell^{r/2}). \tag{2}
$$
The sum has fewer than $|G_\ell|$ error terms before division by $|G_\ell|$. This proves the claimed relative estimate.

We also need nonsingular representations. After column scaling by $q$ and normalizing the product row, a Jacobian column is $(1,q f'_2(q),\ldots,q f'_k(q))$. A proper hyperplane contains at most $2k$ parameters, by (1) and clearing $q^k$. The number of hyperplanes through zero is $O_k(\ell^{k-1})$. Hence the singular tuples number $O_{k,r}(\ell^{k-1})$ even before fixing the target. For $r=2k+1$ the main term has order $\ell^{k+1}$. Thus every target has a nonsingular representative for large enough $\ell$.

To lift from $\ell^j$ to $\ell^{j+1}$, correct each variable by $\ell^j v_i$. Dividing the discrepancy by $\ell^j$ gives a linear system modulo $\ell$ with the same full-rank matrix up to invertible scalings. This works for all powers. Combine the chosen input residues coordinatewise by CRT. Every unit residue has an odd representative $q\ge9$. Choose the final padding in the required class modulo $m$ to fix $d$. This proves A. Use $r_0=11$ for the elementary version and $r_0=2k+1$ for the general proof. Extra donors may be fixed in advance, adjusting the target by their inverse in the group.

## 4. Proof of B by averaging over primes

An assignment and the residue of the desired $p$ modulo $m$ determine an element of $G_m=(\mathbb Z/m)^\times\times(\mathbb Z/m)^{k-1}$ by the triangular change of coordinates. We prove the assertion simultaneously for **all** these group targets. There are at most $m^k$ of them, independently of the possible values of $p$.

Choose a fixed $r\ge r_0$ with $r(1-\eta)>B$. Give each of $r$ positions its own disjoint interval
$$
 I_i=(\exp((\log X)^{a_i}),\exp((\log X)^{b_i})],\qquad
 0<a_1<b_1<\cdots<a_r<b_r<1.
$$
For each target choose one tuple of unit residue classes from A (before padding). Take **all primes** $q_i\in I_i$ in those classes modulo $m$. By [Siegel–Walfisz, Corollary 11.19](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24) and partial summation,
$$
 W_i=\sum_{q_i}\frac1{q_i-1}
 =(1+o(1))\frac{(b_i-a_i)L}{\varphi(m)}
 \gg L^{1-\eta}.
$$
Indeed $m\le L^\eta$ is smaller than any fixed positive power of the log of the lower endpoint. The integrated error from a prime-counting error $O(x/\log^3 x)$ is $O((\log X)^{-2a_i})$.

Write $h=\prod q_i$, $D=\sum(h/q_i)d_{q_i}$. The congruence $p\equiv D\bmod h$ is reduced. Let $F(p)$ count the tuples hitting $p$ and average over the primes in $(X,2X]$. Then
$$
 \mathbb EF=\mu+o(1),\qquad \operatorname{Var}F\ll_r \mu^2 L^{-1+\eta},
 \qquad \mu=\prod_i W_i.
$$
Here are the averaging details. The [Bombieri–Vinogradov theorem in prime counting form](https://www.math.uni-bonn.de/people/assing/lectures/gaps_in_primes.pdf#page=15) at both endpoints replaces each reduced class by $1/\varphi(h)$ in the prime average. The total absolute error over distinct moduli with bounded multiplicity is $O_{A,r}((\log X)^{-A})$ for any fixed $A$, since all moduli including pairwise least common multiples are $X^{o(1)}$. A modulus determines its tuple, and a pair modulus allows at most $2^r$ ordered pairs by the disjoint intervals. Incompatible pairs contribute zero. For tuples with no common positions the main term for the pair is the product of their main terms. For a nonempty set $J$ of shared positions the upper bound, ignoring incompatibility, is
$$
 \prod_{i\in J} W_i\prod_{i\notin J} W_i^2.
$$
Summing proves the variance estimate. Chebyshev and a union bound over $m$ and targets give exceptional prime proportion $O_r(L^{-1+(k+2)\eta})=o(1)$.

### From a hit to an offset

Let $G$ be the joined series before the last padding and put $N=2he-D(D+h)$ using its own $e$. For any hit the padding $s=(p-D)/h$ is integral and eventually at least two since $h,D=X^{o(1)}$. It changes $D$ to $p$, preserves $N$, and gives
$$
 e_s\equiv N/(2h)\pmod p. \tag{3}
$$
Since $N\equiv-D^2\bmod h$, the fraction $N/h$ is reduced and nonzero. Distinct tuples have distinct $h$. The integers $N$ and the nonzero cross differences $h'N-hN'$ are $X^{o(1)}$ by the variance formula above. Thus none is divisible by $p>X$ for large $X$. Every hit survives and the offsets at that prime are distinct. This proves B.

## 5. Power version with large side branches

**Input.** For arbitrarily large $y$ assume a set of $y^{1-o(1)}$ distinct primes $b\in(y,2y]$, each with $J=\lfloor y^\alpha\rfloor$ words of count $b$, length at most $2b$, and distinct nonzero derivatives modulo $b$. This follows at all large scales if the [earlier prime-pool argument](../research-notes/fertility-frontiers/round17/prime-colors.md) and its [positive power input](../research-notes/fertility-frontiers/round17/power.md) hold with $\alpha$ below their supplied exponent. One can equally use any other supply satisfying this hypothesis. No coefficient from the latest entropy schedule is assumed.

Fix $0<\delta<\alpha/(2+\alpha)$. Choose $\epsilon>0$ small enough that $\delta(2+\alpha+\epsilon)<\alpha$. Put
$$
 X=y^{2+\alpha+\epsilon},\quad r=r_0,\quad Q=y^a,\qquad 0<a<\min(1/2,\epsilon/(8r)).
$$
We use $Z=y^\zeta$ with a sufficiently small fixed $0<\zeta<a/4$ and then $m\le y^\tau$ with $\tau>0$ chosen last. All implicit powers lost below are independent of $m$ and the target.

### Producing many corrections

For each base word independently divide the group target by its coordinates in $G_m$, legal since $b>m$. By A choose $r$ unit classes $u_i\bmod m$ implementing that correction. Use all ordered pairwise coprime $q_i\in(Q,2Q]$ with $q_i\equiv u_i\bmod m$ and every prime factor greater than $Z$.

Each class supplies $\gg Q/(m\log Q)$ choices. To see this, apply the [banded inclusion-exclusion proof](../research-notes/fertility-frontiers/round17/prime-transfer.md#2-rough-first-lifts) omitting primes of $m$. The counting progression for a squarefree test divisor $d$ coprime to $m$ has $Q/(md)+O(1)$ members. In the bands $(Z^{2^{-j-1}},Z^{2^{-j}}]$ use even truncations $2(K+j)$ and odd truncations one higher. The reciprocal sum per band is bounded, so the sum of relative gaps between upper and lower products is bounded by a constant times $\sum_{j\ge0}C^{2(K+j)+1}/(2(K+j)+1)!$, less than $1/2$ for fixed large $K$. The lower bound follows by subtracting the sum of single-band gaps times the other upper bounds from the product of upper bounds. Mertens' product bound gives main term $\gg Q/(m\log Z)$. All divisors used are at most $Z^{C_K}$ since $\sum_j(2(K+j)+1)2^{-j}<\infty$, with $O((1+\log\log Z)Z^{C_K})$ rounding cost. Choose $\zeta C_K<a/2$ and $\tau<a/4$. To avoid prime factors of previous choices costs $O_{a,\zeta,r}(Q/Z+1)$ per position, harmless for $\tau<\zeta/2$.

Write $C=\prod q_i$, $h=bC$. With $d_b$ the actual seed derivative, the joined derivative is
$$
 D=C d_b+b\sum_i(C/q_i)d_{q_i}.
$$
It is a unit modulo $h$ by pairwise coprimality. Keep one path per $(h,D\bmod h)$. The only prime factor of $h$ above $y$ is $b$, and $C$ has at most $O_{a,\zeta,r}(1)$ prime factors with multiplicity. Its ordered factorizations are bounded in number. Once $C,b$ are known, the derivative modulo $b$ identifies the base label. Thus this thinning loses only a constant. For a fixed target write $\mathcal I$ for the retained paths. We have
$$
 |\mathcal I|\le O_r(y^{1+\alpha}Q^r),\qquad
 \mu=\sum_{\mathcal I}1/h\ge y^{\alpha-r\tau-o(1)}. \tag{4}
$$

### The shared-factor estimate

Average $F(n)=\sum_{\mathcal I}{\bf1}_{n\equiv D\bmod h}$ over all integers $n\in(X,2X]$. Its mean differs from $\mu$ by $O(|\mathcal I|/X)$. For the variance, subtract the coprime main terms and bound the rounding errors by $O(|\mathcal I|^2/X)$. Incompatible pairs have nonpositive main covariance. Compatible pairs with $g=(h,h')>1$ cost at most $g/(hh')$ each.

For fixed $C$, the elementary bound
$$
 \sum_{Q<q'_i\le2Q}(C,C')\ll_{a,\zeta,r} Q^r \tag{5}
$$
holds even with no restrictions on the primed tuple. Indeed majorize the gcd by $\sum_{d\mid C,\ d\mid C'}d$. Allocate the prime powers of $d$ among the positions to obtain $\prod d_i=d$, $d_i\mid q'_i$. There are boundedly many allocations and divisors. For each allocation there are at most $(2Q)^r/d$ tuples.

* **Same base prime.** Fix the first path and the primed tuple. Compatibility modulo $b$ forces at most one primed label since $C'd'_b\equiv C d_b\bmod b$. Here $g=b(C,C')$. By (5), summing $g/(hh')$ over the second paths costs $O(1/(yQ^r))$ per first path, hence $O(y^\alpha)$ altogether.
* **Different base primes.** Now $g=(C,C')>1$. Take any prime $t\mid g$, so $t>Z$. The tuple on each side has exactly one entry divisible by $t$, say $q_i,q'_j$. As $4d_{q'_j}\equiv1\bmod t$, compatibility forces
$$
 b'(C'/q'_j)\equiv b(C/q_i)\pmod t .
$$
The coefficient of $b'$ is a unit. Hence for fixed first path and primed tuple there are $O(y/Z)$ possible $b'$ even counting integers, with at most $J$ labels each. Equation (5) bounds the total contribution by $O(y^{2\alpha}/Z)$.

It follows that
$$
 \frac{\mathbb E(F-\mu)^2}{\mu^2}
 \ll y^{2r\tau+o(1)}
 \left(y^{-\alpha}+y^{-\zeta}+y^{2ra-\alpha-\epsilon}\right). \tag{6}
$$
The same argument with the second moment expanded about $\mu$ absorbs the first-moment rounding term since $\mu\le|\mathcal I|$. Chebyshev gives many hits outside a power-saving exceptional set of integers, which also bounds the exceptional primes.

### Distinctness and the quantifiers

The [cut coefficient bound](../research-notes/fertility-frontiers/round9/transfer.md) gives $d_b=O(y^2)$ and $e_b=O(y^3)$ on the seeds. Thus $D/h=O(y+rQ)$, $D=O(y^2 Q^r)=o(X)$ and all invariants have polynomial size. Use the last padding and (3). Two different retained paths hitting the same prime have distinct counts, since otherwise their derivative classes would agree. Hence $N/h$ differs as a reduced fraction. For each pair with unequal counts its nonzero cross difference costs only $O(1)$ primes $p>X$, as does a zero offset per path. Across all primes the number of lost hits is $O(|\mathcal I|^2)$. At most
$$
 O(|\mathcal I|^2/(X\mu))\le y^{2ra-\epsilon+r\tau+o(1)}
$$
of the interval **as a proportion** can lose $\mu/4$ or more hits. This is a deletion estimate, independent of (6).

Choose $\tau$ small enough that $(2r+k+1)\tau<\min(\alpha,\zeta,\epsilon-2ra)$, $r\tau<\alpha-\delta(2+\alpha+\epsilon)$ and the earlier sieve conditions hold. The union over all moduli and targets costs at most $O(y^{(k+1)\tau})$. Both error bounds still save a fixed power, even after converting from integers to relative prime density. Taking $\nu=\tau/(2+\alpha+\epsilon)$ and retaining at least $\mu/4$ offsets proves C.

## 6. What to try to falsify

The main structural step is the saving at a shared donor prime in (6). It uses the **first** derivative of the standard donor, even though higher coefficients select its class. A replacement family must retain that compatibility restriction or pay for its loss.

The count $h$ in C is below $X^{1/2}$. The [inventory obstruction](../research-notes/fertility-frontiers/typical-quarter/branches/inventory.md) for the full quarter concerns substantially larger prefixes. The next question is whether a large, already diverse collection can supply the local distribution internally, with a second moment at product counts above the square root. This proof spends extra count on corrective branches and still pays for pairs by a trivial integer rounding estimate.

Small primes genuinely matter. Five standard donors hit just 30 of 42 group targets at order two modulo seven, and seven donors hit 1,192 of 1,210 at order three modulo eleven. These checks exclude extending the large-prime formula with no prime cutoff.

The [finite checks](local_branching.py) exercise the formulas and their failure modes. Run from the repository root with Python 3.9 or later.

    python3 -B literature/local_branching.py | diff -u literature/local_branching.txt -

[Transcript](local_branching.txt). The calculations cannot certify asymptotic bounds.
