# Exact five-coefficient thresholds in the standard branch family

Research draft for Rudik Rompich. OpenAI Codex developed this proof and the checks. Pending independent review. This note assembles the [five-adic](branch-five-local.md) and [seven-adic](branch-seven.md) arguments, supplies the other primes, and gives two explicit sharpness witnesses.

## 1. The threshold

In the [standard family](branch-higher.md#1-a-boundary-for-the-standard-family), put $X=u/(1-u)$, $z=1+X$, and
$$
 P_q=z^2\frac{z^{(q-1)/2}+z^{(q+1)/2}-2}{X},\qquad K=1+X^2/z,\qquad
 F=z^{3r+s}K^j\prod_{i=1}^r P_{q_i}.
$$
The parameters satisfy $q_i\ge9$ odd, $s\ge2$, $0\le j\le\min(c,r)$. The budget $c$ is a nonnegative integer. Define $R_4(c)$ as the least $r$ for which every jet through degree four with unit constant can be realized for every modulus $m>1$ coprime to six. The changes between $u$ and $X$ are triangular with unit diagonal.

**Theorem.** The sharp thresholds are
$$
 R_4(c)=
 \begin{cases}
 \infty&0\le c\le3,\\
 84&4\le c\le8,\\
 83-3\lfloor(c-4)/5\rfloor&9\le c\le53,\\
 54&c\ge54 .
 \end{cases}
$$

The same thresholds hold if the only modulus tested is $1225=25\cdot49$. The [length sixteen result modulo 25](branch-image.md) remains sharp at that modulus. The obstruction at 1225 comes from sharing a single correction count across the primes. This family restriction is essential. See [simultaneous prescription on general double-occurrence words](universal.md).

## 2. Reduction and lower bounds

Write $H=F(0)$, $w_i=[X^i]XF'/F$ and $L_i=w_i-(-1)^{i-1}w_1$. The coordinates $(H,L_2,L_3,L_4)$ multiply in $H$ and add in the other slots. They determine the jet up to a power of $z$. Indeed the missing $w_1$ increases by one under multiplication by $z$, and $w_i$ successively determines the coefficient of $X^i$ by division by $i$ for $1\le i\le4$. Each $P_1=z^2$ is neutral in these coordinates. Its role can be taken by a sufficiently congruent odd integer $q\ge9$, as explained below.

By the [five-adic criterion](branch-five-local.md), at modulus 25 we must have
$$
 U=L_4-(H^4-1)/5-4L_2-3L_3\equiv3j\pmod5.
$$
At seven use $Y=(H,L_2,L_3,J)$ with $J=L_2+4L_3+2L_4$. The correction has $Y(K)=(1,2,-3,-6)$. Consider these two targets in the $X$ variable modulo 1225.

| Budget | Target | $Y(F/K^4)$ modulo 49 |
|---|---|---|
| $0\le c\le8$ | $101+600X^2+100X^3+828X^4$ | $(3,0,14,28)$ |
| $c\ge9$ | $1+200X^2+325X^3+953X^4$ | $(1,0,7,26)$ |

Both reduce to $1+3X^4$ modulo 25, giving $U\equiv2$ and forcing $j=4+5\ell$, $\ell\ge0$. This excludes $c<4$. For the last column one can compute $w_i$ from the recurrence in Section 3 and subtract four corrections. By the [seven-adic exclusions](branch-seven.md), the first residual target fails at length 83 when $\ell=0$. For $M=\lfloor(c-4)/5\rfloor$ from 1 to 9 the second fails at length $82-3M$ with $\ell\le M$. It fails at length 53 for **all** budgets because $4+5\ell\le53$ forces $\ell\le9$. Smaller lengths are excluded by adding neutral factors and adjusting padding.

## 3. A uniform 53-factor lemma above seven

**Lemma.** For each prime $p\ge11$, every $(H,L_2,L_3,L_4)$ with $H$ a unit at every power of $p$ occurs with 53 ordinary donors, with no corrections. Extra donors are allowed.

Write $f_i(q)=L_i(P_q)$ and $f=(f_2,f_3,f_4)$. Discard $z^2$ and let
$$
 a_i=\binom{(q-1)/2}{i+1}+\binom{(q+1)/2}{i+1},\quad
 a_0=q,\quad
 w_i=\frac{i a_i-\sum_{d=1}^{i-1}a_{i-d}w_d}{q}.
$$
All denominators apart from $q$ involve primes at most five. The Laurent polynomials $f_i$ have degree at most $i$ at infinity and exact pole order $i$ at zero. Indeed $a_1=(q-1)^2/4$ and only the $i$-fold linear term in $i[X^i]\log(1+\sum_{d=1}^4 (a_d/q)X^d)$ can contribute the pole of order $i$. Its coefficient is $(-1)^{i-1}/4^i$.

Reserve four donor residues so the columns
$$
 (1,qf'_2(q),qf'_3(q),qf'_4(q))^\mathsf{T}
$$
are independent over $\mathbb F_p$. They span, since a linear dependence among the row functions, multiplied by $q^4$, would be a polynomial of degree at most eight vanishing at $p-1>8$ points. Distinct pole orders then give a contradiction. Remove the four donors' contributions from the target.

**Primes from 11 to 113.** Put $h=1$ except at $p=23$, where $h=2$. Form the set
$$
 B=\{ f(x)+f(h/x):x\in\mathbb F_p^\times\}.
$$
The [finite check](branch_tail.py) with [output](branch_tail.txt) verifies for every one of these 26 primes that for some $t\le12$ the $t$-fold sumset $tB$ has more than $p^3/2$ elements. The implementation starts with the origin and repeatedly takes the union of translates by $B$. It stores $(a,b,c)$ at bit $a+pb+p^2c$ and rotates each digit separately, splitting at the wraparound. For primes through 23 it also checks equality with ordinary sets.

Consequently $tB+tB$ covers the whole group by intersection with every reflected translate. These $4t$ factors have fixed product $h^{2t}$. First select one further donor to set the target product, then subtract its additive coordinates before using the covering. Fill any of the 49 unused slots with local identities.

**Primes at least 127.** Put $n=p-1$ and sum over characters of $\mathbb F_p^\times\times\mathbb F_p^3$. The Fourier coefficients of the graph are
$$
 S(\chi,b)=\sum_{x\ne0}\chi(x)e_p(b\cdot f(x)).
$$
For $b\ne0$, the largest active index gives a pole of order between two and four at zero and the degree at infinity is at most four. Thus $|S|\le8\sqrt p$ by [Cochrane and Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3) applied to the rational phase and multiplicative argument $x$. The pole order is prime to $p$, excluding the additive degeneracy. The multiplicative zero at zero is already excluded by the pole. For $b=0$ only the principal character contributes.

Fourier inversion for 49 factors gives main term $n^{48}/p^3$. The absolute error is at most $n(8\sqrt p)^{47}$, by bounding 47 powers and using Parseval for the remaining two (the graph has $n$ distinct points). The error divided by the main term is at most
$$
 p^3\left(\frac{8\sqrt p}{p-1}\right)^{47}<1.
$$
The bound decreases for $p\ge127$ by logarithmic differentiation. At 127 its square is less than one by $127^6(64\cdot127)^{47}<126^{94}$. Hence every target occurs.

**Lifting.** Keeping all other donors fixed, replace each reserved $q$ by $q(1+p^a t)$ at step $a\ge1$. After dividing changes by $p^a$ and the first row also by the current product, the linearized matrix modulo $p$ is precisely the invertible one above. Solve for the next digits and iterate. This proves the lemma.

## 4. A single correction count works everywhere

Assume $c\ge4$ and take $r$ from the theorem. If $25\mid m$, choose $0\le j_0\le4$ from $3j_0\equiv U\pmod5$. Otherwise take $j_0=0$. Put $M=\min(10,\lfloor(c-4)/5\rfloor)$. Subtract the $j_0$ corrections at seven, lifting the target arbitrarily to modulus 49 if necessary. The [seven-adic construction](branch-seven.md) supplies $\ell\in[0,M]$ with $r$ ordinary donors, plus $5\ell$ additional corrections. If seven is absent take $\ell=0$. Indeed the available lengths in order of increasing $M$ are
$$
 (84,80,77,74,71,68,65,62,59,56,54).
$$
Now $j=j_0+5\ell\le\min(c,r)$ and the five-adic criterion is unchanged. At five, **sixteen** ordinary donors suffice after removing these same $j$ corrections, including the case $5\parallel m$ in which there is no constraint. At all primes above seven, Section 3 handles the residual target. Extend to length $r$ locally by identities.

Combine the $r$ lists coordinate by coordinate using the Chinese remainder theorem. For $p^e\parallel m$ prescribe each donor modulo $p^e$ when $p\ge7$ and modulo $5^{e+1}$ at five to absorb the possible factor of five in $5!$. Take odd representatives at least nine. Finally choose $s\ge2$ to set $w_1$ modulo $m$, accounting for the $3r$ term. This proves the matching upper bound. $\square$

The proof includes a finite computation for the primes below 127. The [Lean checks](../formalizations/modular-cuts/README.md) cover the lower-bound arithmetic, signed count selection and finite lifting calculations at seven. The full theorem, including the local lifting arguments, remains a written proof.
