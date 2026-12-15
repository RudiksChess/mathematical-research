# Reusing eligible offsets in the planar transfer

**Rudik Rompich · Round eighteen · proposed proof for review**

Use natural logarithms and the [inventory and lift conventions](../round17/prime-transfer.md). Write
$\beta=\liminf_{y\to\infty}\log(1+W(y))/\log y$. Define $s=s(\beta)$ by
$$
 (1-\beta)s^2+(5+\beta)s=2\beta,\qquad s\ge0.
 \tag{1}
$$
For every fixed $0<\delta<s$ and $A>0$, all but $O_A(z/(\log z)^A)$ primes in $(z,2z]$ have at least $z^\delta$ eligible unit offsets. This works on **every sufficiently large scale**. The same assertion holds with the common-series inventory and common-series outputs.

Consequently the [centered typical-row theorem](../round17/exceptions.md) gives **every**
$$
 0<c<s(\beta)/4
$$
with its original exceptional set. Namely, apart from $O(X\exp(-b\sqrt{\log X\log\log X}))$ integers $m\le X$, the row $\mathcal J_m$ contains at least $\exp(cR(X))$ distinct values each at least that large, with $R(X)=\log^2 X/\log\log X$. The prime-pool exceptional bound above is weaker than the one in the [original planar theorem](../round17/prime-colors.md). It suffices to take $A=2$ for this consequence. For $0<\beta<1$ the new coefficient exceeds $\beta/12$, and $s(\beta)/4\sim\beta/10$ at zero. At $\beta=1$ this still gives only $c<1/12$. For the [previous numerical input](../round17/rootfinish.md) $\beta\ge10^{-13}$, one may for instance take $c=9.99\cdot10^{-15}$.

[Section 6](#6-a-stronger-coefficient-by-splitting-on-a-common-divisor) improves the admissible prime exponent further to the nonnegative root $s_*$ of $(4-\beta)s_*^2+(10+\beta)s_*=4\beta$, giving $c<s_*/4$. It uses Sections 1–4 with two different sizes of auxiliary interval.

The idea is to allow many residues at each auxiliary count $q$. We prove the transfer on rough integers so that most auxiliaries themselves admit the previous transfer. The principal difficulty is that two different auxiliaries sharing $h>1$ no longer force $h\mid b-b'$. We replace that condition by an average over $h$ of conditional collision probabilities. This allows arbitrary sets of unit residues on the auxiliaries.

## 1. The implication to iterate

Say $P(d)$ holds if, for every fixed $A>0$, all but $O_A(z/(\log z)^A)$ integers $m\in(z,2z]$ with least prime factor greater than
$$
 L(z)=\exp(\log z/\log\log z)
$$
have at least $\lfloor z^d\rfloor$ eligible unit offsets. Use the prime-offset definition at composite counts too, including the fresh maximum and positive prefix. The [standard word](../round8/construction.md) gives $P(0)$ since these counts are odd. All estimates may depend on fixed exponents.

Fix $0<\alpha<\beta$ and $0\le d\le1$ with $P(d)$. We prove $P(d')$ for any
$$
 0<d'<\frac{\alpha+d(1-\alpha)/2}{3+d(1-\alpha)/2}. \tag{2}
$$
Put $t=\log y$, $\kappa=(1-\alpha)/2$, and take $0<\epsilon<1/10$ sufficiently small. Use
$$
 Z=y^{\kappa+\epsilon},\qquad
 T=\exp(100t/\log t),\qquad
 H=\lfloor Z^d\rfloor,\qquad
 z=y^{3+d(\kappa+\epsilon)+4\epsilon}.
$$
Choose a bin $u/2<b\le u\le y$ and thin its distinct unit records to total reciprocal mass $y^\alpha\le W\le 2y^\alpha$. This is possible by the strict exponent gap and dyadic summation. Choose a word per record $i=(b,D)$, using the actual binary sum. Sample with weights $w_i=1/(bW)$. Write $q$ for **all** integers in $(Z,2Z]$ with least prime factor greater than $T$ and $V=\sum_q1/q$. Call $q$ good if it supplies $H$ unit offsets, retaining that many and one representative per offset $E$ there. Since $T>L(Z)$, the number of bad $q$ is $O_M(Zt^{-M})$ for every fixed $M$. Sample $q$ with weight $1/(qV)$ and, if good, sample $E$ uniformly.

Keep only good $q$ with $(b,q)=1$. The separated word has count $B=bq$ and binary sum $R=qD+bE$, a unit modulo $B$. For a fixed factorization $B=bq$, the residue recovers both input residues. Keep the [independent prime colors](../round17/prime-colors.md#1-parameters-and-events). Color the primes above $T$ through $2y$ independently blue or red with equal probabilities. Define
$$
 C_b=2^{\omega_T(b)}\mathbf1_{\text{all primes above }T\text{ in }b\text{ blue}},
 \qquad U_q=2^{\omega_T(q)}\mathbf1_{\text{all primes in }q\text{ red}},
$$
where $\omega_T$ counts distinct prime factors above $T$. Both weights have mean one and are $t^{O(1)}$ since $\log(2y)/\log T=O(\log t)$. For fixed colors a positive weight recovers $q$ as the whole red part of $B$, so the retained positive-weight records are distinct. Importantly, two such records must have $(bb',qq')=1$, excluding crossed common divisors as well.

For a uniform integer $m\in(z,2z]$, define
$$
 F(m)=\frac1{WVH}\sum_{i,q,E}^{*}C_b U_q\mathbf1_{m\equiv R\pmod B},
 \qquad G(m)=\sum_i w_i C_b\frac b{\varphi(b)}\mathbf1_{(m,b)=1},
$$
where the star imposes the two restrictions. Averaging over colors and integers, we will prove
$$
 \mathbb E(F-G)^2\ll_M t^{-M}\quad\text{for every fixed }M>0. \tag{3}
$$

## 2. The planar estimates with a higher roughness threshold

Use primes on symbols for independent copies. For $g\mid(b,b')$, let $\ell_g$ be the shortest nonzero length in the lattice
$$
 rD\equiv sD'\pmod g .
$$
We use the following version of the [mean discrepancy and box bounds](../round17/prime-colors.md#2-the-congruence-lattice):
$$
 \mathbb E_{i,i'}\sum_{g\mid(b,b')}g/\ell_g\le y^{o(1)}\sqrt{u/W},\qquad
 \#(\Lambda'\cap J)=\frac{|J|}{\det\Lambda'}+O(B_0/\ell_g). \tag{4}
$$
Here $\Lambda'$ is any finite-index sublattice and $J$ any axis-parallel rectangle in $(B_0,2B_0]^2$. The first bound sums over **all** common divisors. Indeed for fixed $i$ and $g\mid b$ the proof there bounds $\Pr(g\mid b',\ell_g\le a)$ by $\min(1,O(u\tau(g)a^2/(Wg^2)))$ for $1\le a<g$, without needing exactness of the gcd. Integrating at $a=g/v$ and summing gives (4). The box bound uses parallel sections in the direction of a shortest sublattice vector. When its length exceeds $3B_0$ the box contains no lattice point.

Write $P_T=\prod_{p\le T}(1-1/p)\gg 1/t$. Uniformly for every fixed $M$,
$$
 V=(\log 2)P_T(1+O_M(t^{-M})),\qquad
 g\Pr_{q,q'}(qD\equiv q'D'\bmod g)
 \le (1+O_M(t^{-M}))g/\varphi(g)+O(y^{\epsilon/3}g/(Z\ell_g)).
 \tag{5}
$$
As in [the planar sieve](../round17/prime-colors.md#3-rough-auxiliaries-in-the-plane), on the lattice forbid divisibility of either coordinate by $p\le T$, imposing only one test when $p\mid g$. Joint divisibility densities are products of the individual $1/p$ by CRT in the two free lattice coordinates. The model survival density is $P_T^2\prod_{p\mid g,p\le T}(1-1/p)^{-1}$.

Here the single Bonferroni truncation would be too short. Use the [dyadic bands in log prime](../round17/rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) $(T^{2^{-j-1}},T^{2^{-j}}]$. In each band the sum of test probabilities is at most 32 and the model survival probability at least $e^{-64}$. Take the even upper sum through $2K$ tests and the first omitted unsigned term as the error, $K=\lfloor\epsilon\log t/10^5\rfloor$. The product of upper sums bounds survival from above. Subtracting the sum of products with one upper sum replaced by its error gives a lower bound by telescoping. In the model the relative error is $O_M(t^{-M})$ for every fixed $M$, since there are $O(\log t)$ bands and $(32e/(2K+1))^{2K+1}$ bounds each omitted expectation.

Each term in the expansions is indexed by two squarefree integers, one per coordinate, of product at most $T^{4K+2}$ since $\sum_j2^{-j}=2$. Their ordered pair determines the test sets. Thus even allowing a factor $O(\log t)$ for the different expansions there are at most $y^{\epsilon/4}$ terms, by summing the harmonic series. Apply (4) to every subrectangle and twice partially sum for weights $1/(qq')$, giving total error $O(y^{\epsilon/4}/(Z\ell_g))$ before normalizing. The one-dimensional calculation has error $O(y^{\epsilon/4}/Z)$ and gives $V$. This proves (5).

## 3. The shared auxiliary divisor

In the CRT model, the second moment of $F$ after averaging colors is the average of $2^{\omega_T(g)+\omega_T(h)}gh$ on compatible good pairs with $(bb',qq')=1$, zero otherwise, for $g=(b,b')$, $h=(q,q')$. Necessary conditions are
$$
 qD\equiv q'D'\pmod g,\qquad bE\equiv b'E'\pmod h. \tag{6}
$$
With $h=1$, drop the restrictions after replacing $gh$ by $g$ and keeping the factor $2^{\omega_T(g)}$. Use (4)–(5), allowing polynomial factors in $t$ by increasing $M$. This gives at most
$\mathcal M+O_M(t^{-M})$, where $\mathcal M=\mathbb E_{i,i'}2^{\omega_T(g)}g/\varphi(g)$, using $\sqrt{u/W}/Z\le y^{-\epsilon}$.

For $h>1$ bound the color factor outside the whole sum by $t^{O(1)}$. Group $h$ in dyadic ranges $J<h\le2J$, starting at $J=T$ up to $2Z$. Put $B_0=Z/J$ and write $q=hr,q'=hs$ so $B_0/2<r,s\le2B_0$. For retained pairs $(h,g)=1$, so the first condition in (6) reduces to $rD\equiv sD'\pmod g$. Also $(rs,g)=1$. Enlarge the sum over $g$ to all common divisors with this last property. For each $g,r,s$ the second condition in (6) has the form $b'\equiv a_h b\pmod h$ with $a_h$ a unit. We can take the worst multiplier separately for each $h,g,r,s$, **after** fixing the auxiliary offsets and before summing over the original records. This is legitimate because the auxiliary sets are independent of $i,i'$.

Fix $g$ and a unit class $v\bmod g$. Let $m_v(b)$ be the mass of records of count $b$ with $g\mid b$ and $D\equiv v\pmod g$, and $m_v=\sum_b m_v(b)$. Then $m_v(b)\le1/(gW)$ by distinctness. Define
$$
 C_h(v)=\sum_{b\equiv b'\bmod h}m_v(b)m_v(b').
$$
For all $n\le y$, $\tau(n)\le U=\exp(4t/\log t)$ eventually. Indeed primes at most $\sqrt t$ cost at most $(1+t/\log2)^{\sqrt t}$, and larger prime factors have total multiplicity at most $2t/\log t$. Counting equal $b$ directly and different $b$ by divisors of the difference gives
$$
 \sum_{J<h\le2J}C_h(v)\le U m_v^2+2Jm_v/(gW).
$$
For fixed $r,s$, put $v'=rs^{-1}v\bmod g$. Cauchy–Schwarz on the classes modulo $h$ bounds the mass satisfying $b'\equiv a_h b$ for this pair of classes by $\sqrt{C_h(v)C_h(v')}$. Apply Cauchy again in $h$, and expand the resulting product of square roots using $\sqrt{x+y}\le\sqrt x+\sqrt y$. Define
$$
 A_g(r,s)=\sum_v m_v m_{v'},\qquad M_g=\sum_v m_v.
$$
The sum of compatible masses over $h$ and $v$, divided by $J$, is at most
$$
 \left(\sqrt{UA_g(r,s)/J}+\sqrt{2M_g/(gW)}\right)^2
 \le 2UA_g(r,s)/J+4M_g/(gW).
 \tag{7}
$$
Indeed $v\mapsto v'$ is a permutation, and $\sum_v m_v\sqrt{m_{v'}}\le\sqrt{M_g A_g(r,s)}$. This avoids needing a bound on the number of occupied classes.

For fixed $h,r,s$ the two auxiliary sampling weights cost at most $1/(ZV)^2$ after averaging over offsets. Multiplication by $gh\le2gJ$ and summation in (7) therefore bound this dyadic contribution by
$$
 \ll V^{-2}\left(
 \frac UJ\frac1{B_0^2}\sum_{r,s}\sum_{g:(rs,g)=1}g A_g(r,s)
 +\frac1W\sum_g M_g\right). \tag{8}
$$
The number of $r,s$ pairs is $O(B_0^2)$ even at $B_0\ge1/2$. Here $\sum_g M_g\le U$. For the first term, expand $A_g$, then count $r,s$ by (4) in the enlarged box $(B_0/2,2B_0]^2$, dropping their coprimality once the congruence is written. The same box estimate applies by the parallel-section proof, or by using the four rectangles with dyadic sides and that proof. This gives
$$
 \frac1{B_0^2}\sum_{r,s}\sum_{g:(rs,g)=1}g A_g(r,s)
 \ll U+ y^{o(1)}\sqrt{u/W}/B_0.
$$
In (8) the first cost $U^2/J\le U^2/T$ beats every power of $t$, and the discrepancy costs $y^{o(1)}\sqrt{u/W}/Z$ since $JB_0=Z$. The remaining $U/W$ also saves a power of $y$. Summation over $O(t)$ ranges proves the required negligible bound. In particular this argument includes $q=q'$ and $b=b'$.

## 4. Centering and lifting on rough integers

For $G^2$ the exact CRT mean after averaging colors is $\mathcal M$ as the shared unit tests are imposed just once and $\mathbb E C_b C_{b'}=2^{\omega_T(g)}$. For $FG$ restrict to good $q$ with $(q,bb')=1$. On this restriction the extra color weight $U_q$ is independent and has mean one. The congruence already enforces the unit tests at shared primes, while the other primes of $b'$ are independent of it. This gives a lower bound $\mathcal M-O_M(t^{-M})$ for the CRT mean, since $2^{\omega_T(g)}g/\varphi(g)\le t^{O(1)}$, the bad auxiliary mass is negligible to every power by $P(d)$, and a prime above $T$ divides $q$ with probability $O(1/(TV))$. At most $O(t)$ primes divide $bb'$. Every joint period is $O((yZ)^2)$, saving a power against $z$. Counting each nonnegative periodic event on the interval therefore incurs a relative power-saving error, as in [the original centering argument](../round17/exceptions.md#3-the-second-moment-to-subtract). Section 3 proves (3).

The total $C=\sum_i w_i C_b$ has mean one and is bounded by a fixed power of $t$. Thus $\Pr(C\ge1/2)\ge t^{-O(1)}$. Choose a coloring with $C\ge1/2$ and mean square over the integers bounded by (3) times this reciprocal probability. The coloring can minimize this mean square on the indicated event independently of $M$.

For $m$ with least prime factor above $L(z)$ the lower bound $G(m)\ge1/4$ holds outside $O_M(zt^{-M})$ exceptions. Indeed $G$ is at least $C$ minus the colored mass of records failing the unit test. On these rough integers only primes above $L(z)$ can cause failure. Counting multiples over the whole interval costs $O(Ct/L(z))$ in mean lost mass. Thus (3) gives $F(m)\ge1/8$ on the same set up to another such error. There are at least $WH t^{-O(1)}$ distinct product records hitting each surviving integer by the polynomial bound on the color weights and $V\gg1/t$.

Apply the [ordinary lift](../round17/prime-transfer.md#1-a-finite-scale-statement) to each hit. It is legal since the parent has length $O(y+Z)$, binary ratio $O(y+Z)$ and $z\gg (yZ)^2 y^\epsilon$. For each product record take one representative in advance. Its determinant $N$ is coprime to its count $B$ and nonzero, of size $y^{O(1)}$. Two distinct hitting records can coincide after lifting only when $m$ divides their nonzero cross determinant, giving $y^{o(1)}$ possible $m$ per pair by the divisor bound. The number of product records is $O(yWZH)$, so the number of integers losing half the stated supply to mergers is at most
$$
 y^{o(1)}(yWZH)^2/(WH)\ll z y^{-2\epsilon+o(1)}.
$$

For composite outputs one must also check nonunits. A failed unit condition implies a prime $p>L(z)$ dividing both $m$ and $N$ by the lift identity $2BD_m=m^2+3Bm+N$. For a given parent and such a prime there are $O(z/(Bp)+1)$ hits by CRT since $(B,N)=1$. There are $O(t)$ prime divisors to consider per parent and $\sum 1/B\le W V H$ over parents. Hence the number of lost hits is
$$
 \ll t(zWVH/L(z)+yWZH).
$$
Since the supply is at least $WH t^{-O(1)}$, again only $O_M(zt^{-M})$ integers can lose even a quarter of this lower bound. The output has the required prefix and length, and preserves common series when present. Taking $\epsilon$ sufficiently small proves (2) since $z$ ranges continuously over all large scales.

## 5. Iteration and audit of the row step

For fixed $\alpha$ the right side of (2), as a function of $d$, is increasing and has unique positive fixed point $s(\alpha)$ in (1). Starting at zero and taking the midpoint between each iterate and the right side converges increasingly to this point. Only finitely many applications are needed for any strict target below it. Let $\alpha$ approach $\beta$ and use continuity. A prime in the interval is rough, so using $P(d)$ with $d>\delta$ to absorb the floor proves the prime assertion. The difference from $\beta/3$ follows by evaluating the fixed-point map there. For a single-scale hypothesis on $W$ one cannot iterate (2) without input at the smaller scales. The original [limsup transfer](../round17/prime-colors.md) remains applicable there.

For clarity, the following details are important in invoking the [row argument](../round17/exceptions.md).

* Choose $4c<\theta<\delta<s(\beta)$ before setting $y=(\log X)^{1/\theta}$. The prime number theorem and the prime assertion with $A=2$ give the full required pool. The theorem on rows constructs a separate auxiliary integer with **one standard offset**. Its shared-divisor condition is valid unchanged. The proof of (7) above is needed only inside the new offset supply.
* In the row variables $t=\log X$, $D=\sqrt{t\log t}$, the large shared-product tail starts at $j_0=\lceil\epsilon t/(2\log(2y))\rceil$. This is a fixed positive fraction of $r\sim\lambda t/\log y$, so $\binom ri\le (er/i)^i$ contributes just a constant to the base for each $i\ge j_0$. The remaining base is $t^{1-\delta'/\theta+o(1)}$ for any retained offset exponent $\theta<\delta'<\delta$. Thus the tail beats $e^{-bD}$ even after the polynomial gcd loss. The small shared-product estimate drops the condition $h=1$ only after replacing the factor $gh$ by $g$. Equal small products cannot occur there since $\epsilon<\lambda$.
* The weighted sampling rule on $r$-sets has weights proportional to the reciprocal product. After removing any previously forbidden primes it is still the same rule on the reduced pool. Replacing a prescribed prime by an unused one changes weight by at most a factor two, giving conditional inclusion probability at most $2r/(N-l-r)$ after at most $l=\lceil D\rceil$ forbidden primes. Here $l+r=o(N)$, so the lower bound $\exp(-o(D))$ on the centering function suffices even without a constant lower bound. The tail of rows divisible by $l$ pool primes follows by direct counting of multiples.
* The final wrapping uses the eligible positive **prefix** on each prime word. The remaining auxiliary word stays fixed, and its tortoise count can be divided out before recovering the assigned multiset of large primes. The estimates $2(\lambda+\epsilon)<1$ and $\lambda+2\epsilon<1$ give respectively the CRT period margin and enough room for padding. Taking $\lambda$ just below $1/2$ and $\epsilon$ small gives $\theta\lambda(1-\lambda-\epsilon)>c$. A slightly larger fixed coefficient and dyadic summation as in the cited theorem give the claim through $X$ with $R(X)$.

I found no failing step in the two original implications under their stated hypotheses. Two direct extensions would fail. In the original argument $h\mid b-b'$ uses the specific standard residue, and a bound for the number of prime divisors of a determinant alone does not control nonunits on composite output counts. Sections 3 and 4 address these separately.

## 6. A stronger coefficient by splitting on a common divisor

One can replace $s(\beta)$ throughout the prime and row conclusions by the nonnegative root $s_*(\beta)$ of
$$
 (4-\beta)s_*^2+(10+\beta)s_*=4\beta. \tag{9}
$$
The improvement is strict for $0<\beta<1$. The two formulas have the same first-order term at zero. This refinement uses the freedom to take more auxiliaries than necessary when many input counts have a common divisor.

Use the bin of mass $W$ in Section 1, with $0<\alpha<\beta$. Assume $P(d)$ with $0\le d\le\alpha$, and put
$$
 k=\frac{1-\alpha}{2+d/2},\qquad
 \omega=2+\alpha+(2+d)k=3+dk/2,\qquad
 z=y^{\omega+4\epsilon}.
$$
We claim $P(d')$ for every
$$
 0<d'<\frac{\alpha+dk}{3+dk/2}. \tag{10}
$$
The output scale $z$ is fixed **before** the following case split. For $g\ge1$ write $\mu_g=\Pr_i(g\mid b)$ in the original bin.

**No heavy divisor.** Suppose $\mu_g\le y^{-dk/2}$ for every $g\ge y^k$. Use $Z=y^{k+\epsilon}$, $H=\lfloor Z^d\rfloor$. In (4), for fixed $i$ the contribution per $g\mid b$ with $g<y^k$ is trivially at most $y^k$. For larger $g$ integrate the same tail using the bound
$$
 \min\big(\mu_g,\ O(u\tau(g)/(Wv^2))\big)
$$
for $v>1$. Including $0<v\le1$ this costs
$$
 O\big(\sqrt{\mu_g u\tau(g)/W}\big)
 \le y^{(1-\alpha)/2-dk/4+o(1)}=y^{k+o(1)}.
$$
Thus (4) holds with $\sqrt{u/W}$ replaced by $y^k$, which is sufficient for (5) through (8). The period and shift requirements of Section 4 hold since $\omega\ge 2+2k$. The collision deletion bound there has exponent $2+\alpha+(2+d)(k+\epsilon)<\omega+4\epsilon$. The supply exponent is at least $\alpha+dk-o(1)$.

**A heavy divisor.** Otherwise choose $a\ge y^k$ with $\mu_a>y^{-dk/2}$. Restrict to counts divisible by $a$, thinning to mass $W_1$ between $y^{\alpha-dk/2}$ and $2y^{\alpha-dk/2}$. This is a positive power since $d\le\alpha$ and $k\le1/2$. Replace $W$ throughout the sampling and moment argument by $W_1$. Now use
$$
 Z=y^{3k/2+\epsilon},\qquad H=\lfloor Z^d\rfloor.
$$
The original (4) suffices since
$$
 \sqrt{u/W_1}\le y^{(1-\alpha)/2+dk/4}=y^{(1+d/2)k}\le y^{3k/2}.
$$
Every joint period in the centering argument is at most $(2yZ)^2/a$ because both parent counts are multiples of $a$. Its exponent is at most $2+2k+2\epsilon<\omega+4\epsilon$. This proves (3). The legal shift itself only requires $z/(yZ)\gg y$ with a power margin, since the parent binary ratio is $O(y+Z)=O(y)$. This holds because $\omega>2+3k/2$.

For collisions count only pairs of parents whose congruences can hold simultaneously. For the selected color the parents are distinct. If two are compatible, their gcd is at least $a$. In the exact CRT mean of $F^2$ for this color, each such ordered pair contributes at least
$$
 \frac{a}{(2yZ)^2(W_1 V H)^2},
$$
using the intersection density and that each positive color weight is at least one. The exact mean is $t^{O(1)}$ because its average over the interval has this bound by (3) for the selected color and the pointwise bound $G\le t^{O(1)}$, and each nonnegative term differs by relative $o(1)$ from its CRT value. Thus the compatible pair count saves a factor $a$ up to powers of $t$. As in Section 4, each distinct pair collides at only $y^{o(1)}$ integers. After division by the guaranteed supply $W_1H t^{-O(1)}$ the exceptional count is at most
$$
 y^{o(1)}(yZ)^2 W_1 H/a
 \le y^{2+\alpha-dk/2+(2+d)(3k/2+\epsilon)-k+o(1)}
 =y^{\omega+(2+d)\epsilon+o(1)}.
$$
The nonunit deletion estimate is unchanged with $W_1$ in place of $W$. The supply has exponent at least $\alpha-dk/2+3dk/2-o(1)=\alpha+dk-o(1)$ again.

Taking $\epsilon$ sufficiently small proves (10). Its right side is increasing in $d$ because $dk$ is increasing. Its unique positive fixed point is (9) with $\alpha$ in place of $\beta$, lying below $\alpha$. It strictly exceeds the fixed point from (2) for $\alpha<1$ because, at $0<d<\alpha$, the function
$$
 x\longmapsto\frac{\alpha+dx}{2+\alpha+(2+d)x}
$$
is decreasing and $k<(1-\alpha)/2$. Iterate as in Section 5 to conclude.

## 7. Checks

Run [transfer.py](transfer.py) with Python 3.9 or later to reproduce [transfer.txt](transfer.txt). These finite arithmetic tests include the worst unit multiplier separately at each shared divisor in (7), CRT intersections with several offsets and the exponent identities of Section 6. There are examples where omitting the colors would produce a false compatibility test, and examples where retaining the colors but reusing $h\mid b-b'$ with arbitrary offsets would miss genuine hits. The residues here are arithmetic examples with no assumption of word realizability. The tests do not verify the asymptotic estimates.
