# A planar congruence gives the prime-pool exponent β/3

**Rudik Rompich · Round seventeen · proof draft for review**

Use [the unit inventory and prime offsets](prime-transfer.md). Write $W(y)$ for the sum of $1/b$ over distinct eligible unit records $(b,D\bmod b)$ through $y$, and $S_p$ for the eligible unit offsets at a prime $p$ with a fresh maximum above a nonempty positive prefix for both rules. Write
$$
 \beta_- = \liminf_{y\to\infty}\frac{\log(1+W(y))}{\log y},\qquad
 \beta = \limsup_{y\to\infty}\frac{\log(1+W(y))}{\log y}.
$$

**Theorem.** For every $0<\delta<\beta_-/3$, all but
$$
 O\!\left(z\exp(-c\sqrt{\log z\log\log z})\right) \tag{1}
$$
primes in $(z,2z]$ have $|S_p|\ge z^\delta$, for every sufficiently large $z$ and some $c>0$. For $0<\delta<\beta/3$ this holds along an unbounded sequence of $z$. Both statements apply also to common-series inputs and outputs. In particular the [prime-pool exponent](../round14/quarter.md) satisfies $\gamma\ge\beta/3$. The [typical-row argument](exceptions.md) then allows any fixed positive coefficient below $\beta_-/12$ with its stated exceptional set, using $\beta_->0$ from [the power theorem](power.md).

The [two-lift transfer](prime-transfer.md) gives power-saving exceptional sets at a smaller exponent. Here we first take a separated product with an auxiliary integer, then use just one lift. Randomly assigning primes to the two roles removes crossed common divisors. Measuring both auxiliary integers together saves a square root in their required size.

## 1. Parameters and events

Fix $0<\alpha<\beta_-$, or $0<\alpha<\beta$ along good scales. For all sufficiently large such $y$ a dyadic bin $u/2<b\le u\le y$ has mass $W\ge y^\alpha$, by the strict gap and the $O(\log y)$ bins. Use exactly the records in this bin. Retain one realizing word per record, and use its actual binary sum $D$. We have $W\le u$. Take a small fixed $0<\epsilon<1/10$ and put
$$
 t=\log y,\quad L_0=\sqrt{t\log t},\quad T=e^{L_0},
 \quad Z=y^\epsilon\sqrt{u/W},\qquad z=y^{3+4\epsilon}.
$$
Let $q$ range over integers in $(Z,2Z]$ having no prime factor at most $T$. They are odd. For the [standard word](../round8/construction.md) with common count $q$ write $d_q=(q^2+6q+1)/4$. The separated product with the record has count $bq$ and binary sum $qD+b d_q$. If $\gcd(b,q)=1$ this sum is a unit modulo $bq$.

Color the primes above $T$ independently blue or red with equal probabilities. Only finitely many primes up to $2y$ are needed. Write $\omega_T(a)$ for the number of distinct prime divisors of $a$ above $T$ and set
$$
 C_b=2^{\omega_T(b)}\mathbf1_{\text{all these primes of }b\text{ blue}},\qquad
 U_q=2^{\omega_T(q)}\mathbf1_{\text{all primes of }q\text{ red}} .
$$
Each has expectation one and is at most $\exp(O(t/L_0))=\exp(o(L_0))$. A positive product $C_b U_q$ forces $\gcd(b,q)=1$. For a fixed coloring the count $bq$ recovers $q$ as its whole red part. The residue modulo $b$ then recovers $D\bmod b$. Thus **all selected product records are distinct**.

Independently sample a record $i=(b,D)$ with probability $1/(bW)$ and an auxiliary $q$ with probability $1/(qV)$, $V=\sum_q 1/q$. Use independent copies $i'=(b',D')$ and $q'$. For a uniform integer $m\in(z,2z]$ set
$$
 F(m)=\frac1{WV}\sum_{i,q} C_b U_q\,\mathbf1_{m\equiv qD+b d_q\bmod bq},
 \quad
 G(m)=\sum_i \frac{C_b}{bW}\frac{b}{\varphi(b)}
                     \mathbf1_{\gcd(m,b)=1}. \tag{2}
$$
We will show, averaging over colors and integers,
$$
 \mathbb E(F-G)^2\ll e^{-c_1 L_0}. \tag{3}
$$
All constants $c_j$ below are positive and may depend on $\alpha,\epsilon$.

## 2. The congruence lattice

For fixed $i,i'$ put $g=\gcd(b,b')$. Let $L$ be the Euclidean length of the shortest nonzero vector of
$$
 \Lambda=\{(r,s)\in\mathbb Z^2:rD\equiv sD'\pmod g\}.
$$
Both residues are units modulo $g$, so the determinant (covolume) is $g$.

**Mean discrepancy bound.** Uniformly for fixed $i$,
$$
 \mathbb E_{i'}(g/L)\le y^{o(1)}\sqrt{u/W}. \tag{4}
$$
Indeed fix $g\mid b$ and $1\le A<g$. A nonzero vector of length at most $A$ has $s\ne0$. For each $r,s$ it gives at most $\gcd(s,g)$ classes for $D'$ modulo $g$. Summing over $|r|,|s|\le A$ costs $O(A^2\tau(g))$ classes, since $\sum_{1\le s\le A}\gcd(s,g)\le A\tau(g)$ by summing over divisors. Each $b'$ divisible by $g$ has at most $b'/g$ records per class. Thus
$$
 \Pr_{i'}(\gcd(b,b')=g,\ L\le A)
 \ll \min\left(1,\frac{u\tau(g) A^2}{Wg^2}\right).
$$
The trivial bound suffices for $A\ge g$. Integrating this tail at $A=g/v$ over $v>0$ gives $O(\sqrt{u\tau(g)/W})$ for this divisor's contribution to (4). Sum over divisors of $b$, using the [elementary divisor bound](exceptions.md#small-shared-product).

**Box count.** For any sublattice of $\Lambda$ of finite index and determinant $\Delta$, the number of its points in any axis-parallel subrectangle of $(B,2B]^2$ is
$$
 \frac{\operatorname{area}}{\Delta}+O(B/L). \tag{5}
$$
Let $l\ge L$ be the shortest length in the sublattice. A shortest vector is primitive there and extends to a basis. Subtracting a suitable multiple of it from the other basis vector shows $\Delta\gg l^2$, since the other vector still has length at least $l$ and its parallel component can be reduced to at most $l/2$. If $l>3B$ there are no points and the main term is $O(B/l)$. Otherwise count on parallel lines at spacing $\Delta/l$, with point spacing $l$ on each. The rounding error is $O(1+Bl/\Delta)=O(B/l)$. The lengths of the parallel sections have total variation $O(B)$ by convexity, so the Riemann sum for the area divided by $\Delta$ has error $O(B/l)$ as well.

## 3. Rough auxiliaries in the plane

Write $P_T=\prod_{p\le T}(1-1/p)\gg 1/L_0$, by [the elementary product estimate](rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff). Then
$$
 V=(\log 2)P_T+O(e^{-c_2L_0}),\qquad
 g\Pr_{q,q'}((q,q')\in\Lambda)
 \le (1+O(e^{-c_2 L_0}))\frac{g}{\varphi(g)}
       +O\!\left(y^{\epsilon/3}\frac g{ZL}\right). \tag{6}
$$
Here $(q,q')\in\Lambda$ refers to the ordered vector.

To see this, sieve lattice points in $(Z,2Z]^2$ by the two forbidden conditions $p\mid r$, $p\mid s$ for $p\le T$. For $p\mid g$ the two conditions coincide, so impose just one. Each joint divisibility condition defines a sublattice. Its relative density in $\Lambda$ is the product of the individual $1/p$ factors, once at a shared prime. Indeed write $s=ar+gj$ with $a$ a unit modulo $g$. The parameters $r,j$ run freely, giving independent coordinates modulo primes outside $g$ and a single uniform coordinate at primes of $g$. Distinct primes are independent by CRT. The full survival product is therefore
$$
 P_T^2\prod_{p\mid g,\ p\le T}(1-1/p)^{-1}\le P_T^2 g/\varphi(g).
$$
Use adjacent Bonferroni truncations near $l=\epsilon t/(10L_0)$. The sum of the local probabilities is $O(\log t)$ by the product bound, hence the independent-model tail is at most $(O(\log t)/l)^l\le e^{-c_3 L_0}$. At most $(2T)^{l+3}\le y^{\epsilon/4}$ sublattices occur. Applying (5) on every subrectangle costs $O(y^{\epsilon/4} Z/L)$ in total rounding errors. Two partial summations for weights $1/(rs)$ divide this error by $Z^2$ up to an absolute factor and change the full area term to $(\log 2)^2/g$ times the survival product. The same one-dimensional argument with error $O(1)$ per progression gives the formula for $V$. Normalization proves (6).

## 4. The centered second moment

As in [the local centering argument](exceptions.md#3-the-second-moment-to-subtract), compute the main terms by exact CRT densities. All joint periods are at most $(2uZ)^2\le4 y^{3+2\epsilon}/W$. The relative interval error in each nonnegative term of each moment is thus $O(y^{-2\epsilon})$, since a period contributes its number of favorable classes as a bound on the absolute counting error.

Write $h=\gcd(q,q')$. Averaging over colors gives
$$
 \mathbb E C_b C_{b'}=2^{\omega_T(g)},\quad
 \mathbb E C_b C_{b'} U_q U_{q'}=
 2^{\omega_T(g)+\omega_T(h)}\mathbf1_{\gcd(bb',qq')=1}.
$$
For $G^2$ the CRT density of simultaneous unit tests, after the normalization by totients, contributes $g/\varphi(g)$. Thus the main term is
$$
 \mathcal M=\mathbb E_{i,i'}\left[2^{\omega_T(g)}g/\varphi(g)\right]
 \le e^{o(L_0)}.
$$
Here $g/\varphi(g)\ll\log(2y)$ by the product estimate. For $FG$ there is the same contribution except that $q$ must be coprime to $bb'$. Indeed the first congruence already imposes the unit test at every prime of $g$, while the other primes of $b'$ are disjoint from $bq$. A prime $p>T$ divides $q$ with probability $O(1/(pV))$ by counting multiples, and small primes never divide $q$. Therefore the loss is $O(e^{-c_4 L_0})$.

For $F^2$ only $\gcd(bb',qq')=1$ contributes. The ratio of the joint CRT density to the product of the individual densities is $gh$ on compatible pairs and zero otherwise. Compatibility requires $(q,q')\in\Lambda$ and $h\mid b-b'$ since $4d_q\equiv1\bmod q$.

* For $h=1$ drop the coprimality restrictions after setting $h=1$ in the density and color factors. Apply (6) and then (4). The main term is at most $\mathcal M+O(e^{-c_5 L_0})$, since $y^{\epsilon/3+o(1)}\sqrt{u/W}/Z=y^{-2\epsilon/3+o(1)}$.
* For $h>1$ and $b=b'$, fix $i,q,q'$. Compatibility modulo $b$ fixes $D'\bmod b$ uniquely whenever both auxiliaries are coprime to $b$. There is at most one such $i'$, of weight $1/(bW)$. The factor $g=b$ cancels. Since $\mathbb E h\ll V^{-2}\sum_{a\le2Z}1/a$ by counting common multiples, the contribution is at most $y^{o(1)}/W$ including the color weights.
* For $h>1$ and $b\ne b'$, sum over divisors $h>1$ of $|b-b'|$ with all prime factors above $T$, $h\le2Z$ and $\gcd(g,h)=1$. Dropping exactness of the gcd, write $q=hr,q'=hs$. The pair $(r,s)$ lies in $\Lambda$. By (5) with $B=Z/h$, the weighted probability of these pairs multiplied by $gh$ is at most
$$
 O\left(V^{-2}\left(\frac1h+\frac g{ZL}\right)\right).
$$
The sum of $1/h$ over the indicated divisors is $O(t/T)$ by bounding the Euler product over primes above $T$ dividing the difference. The other term occurs at most $y^{o(1)}$ times and is averaged by (4). Both errors remain $O(e^{-c_6 L_0})$ after including the color weights.

Thus $\mathbb E F^2\le\mathcal M+O(e^{-c_7L_0})$, proving (3).

## 5. Selecting the colors and lifting

The random total $B=\sum_i C_b/(bW)$ has expectation one and is bounded above by $e^{o(L_0)}$. Hence $B\ge1/2$ with probability at least $e^{-o(L_0)}$. Fix such a coloring for which the mean in (3) over the integers is still $O(e^{-c_8 L_0})$. On every prime $m$ of the interval, $G(m)\ge B$. Thus $F(m)\ge1/4$ except on $O(ze^{-c_9 L_0})$ primes. As the color weights are bounded by $e^{o(L_0)}$, this gives at least $W e^{-o(L_0)}$ distinct product records meeting the congruence at each of the other primes.

Apply [the ordinary lift and determinant argument](prime-transfer.md#4-the-second-lift) to each hit, with parent count $bq\le2uZ$. The binary ratio before lifting is $O(u+Z)$ by the original length and coefficient bounds and the standard formula for $d_q$. The shift is legal since $z/(uZ)^2\to\infty$. The determinant of a product record is nonzero by its unit residue and is polynomially bounded in $y$ by the product length $O(u+Z)$ and the coefficient bounds. Each parent can lose the unit condition at only $O(1)$ primes, and each pair of distinct records can collide at only $O(1)$ primes, by the same reduced-fraction argument. There are $O(uW Z)$ product records. Thus the primes losing half the stated supply number at most
$$
 O\!\left((uWZ)^2 W^{-1}e^{o(L_0)}\right)
 \le y^{3+2\epsilon+o(1)}.
$$
This fits (1). A separated product and the final ordinary lift preserve common series if present, and give a fresh maximum above a nonempty positive prefix for both rules.

Finally the number retained is at least $y^{\alpha-o(1)}$. Take $\alpha$ sufficiently close to the relevant inventory exponent and $\epsilon$ small enough that $\alpha/(3+4\epsilon)>\delta$. In the liminf case $z=y^{3+4\epsilon}$ runs over every sufficiently large cutoff. This proves the theorem.

## 6. Exact arithmetic checks

Run [prime-colors.py](prime-colors.py) to reproduce [the output](prime-colors.txt). The script compares the planar index and discrepancy formulas on 7,840 finite boxes. It enumerates all 128 colorings of a small instance with prime powers and composite auxiliaries, checking product-record uniqueness and all three CRT moment identities by direct period counts. Its unit residues are arithmetic controls, with no claim of word realizability. The checks do not establish asymptotic concentration.
