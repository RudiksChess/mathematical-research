# Primes in the original class and the sharp quarter

**Rudik Rompich · December 2026 · proof draft for review**

For a prime $P$, write $\mathcal J_P$ for the set of tortoise counts on double-occurrence words of hare count $P$, and $M(P)=\max\mathcal J_P$. Write $\mathcal B_P$ for the subset obtained by [binary completion](../round8/construction.md), and put $R(P)=\log^2 P/\log\log P$. All logarithms are natural.

**Theorem.** There is an absolute $C>0$ such that for every sufficiently large $X$ at least $\tfrac12\sqrt X\log^3 X$ primes $P\in(X,2X]$ have at least $\exp(B(P))$ distinct elements of $\mathcal B_P$, each at least $\exp(B(P))$, where
$$
 B(P)=R(P)\left(\frac14+\frac{1+\log 2}{4\log\log P}
                       -\frac{C}{(\log\log P)^2}\right).
$$
In particular both bounds exceed $\exp(R(P)/4)$ eventually. With the [prime-row upper bound](../round8/upper.md) this gives
$$
 \limsup_{P\to\infty,\ P\ {\rm prime}}\frac{\log|\mathcal J_P|}{R(P)}
 =\limsup_{P\to\infty,\ P\ {\rm prime}}\frac{\log M(P)}{R(P)}
 =\frac14.
$$
Along the same prime sequence, [the primorial upper estimate, equations (1)–(2) with cap one](../round9/inverse.md) also matches the coefficient $(1+\log 2)/4$ of $R(P)/\log\log P$ for both statistics.

## 1. The analytic input

We invoke the November 2026 machine-checked proof of the generalized Riemann hypothesis for Dirichlet $L$-functions as an external theorem. The precise statement used is
$$
 N\ge1,\quad \chi\bmod N,\quad 0<\Re s<1,\quad L(s,\chi)=0
 \quad\Longrightarrow\quad \Re s=1/2.
$$
It includes all characters at all positive moduli, including modulus one. Here are the sources and the scope of this reliance.

* [Levent Alpöge's announcement](https://alpo.ge/remark.pdf) describes the original proof with Claude. [Michael Rubinstein's verification](https://mrubinst.github.io/grh-lean-verification/) records the exact theorem statements and reports a Lean kernel replay and an independent check with nanoda.
* In [Luke Sernau's shorter version with colleagues and Claude](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207), see the [definition of DirichletLZerosOnLine](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean#L10-L12) and the [closed theorem LFunction_eq_zero_re](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L8-L10). The [underlying Mathlib definitions and lemmas](https://github.com/leanprover-community/mathlib4/blob/56a00585/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L60-L98) identify this function with the usual Dirichlet series for $\Re s>1$ and give holomorphy away from the possible principal pole. Uniqueness of continuation identifies the function throughout the open strip.
* [Andrew Sutherland's verification at MIT](https://math.mit.edu/~drew/shortgrh/) includes the compact edition's [axiom audit](https://math.mit.edu/~drew/shortgrh/compact-axioms.log), [comparison against the challenge statements](https://math.mit.edu/~drew/shortgrh/compact-standalone-con-ron-compare.log) and [full paranoid comparator log](https://math.mit.edu/~drew/shortgrh/compact-lake-comparator-paranoid-remote.log). The reported axioms are Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The proof is recent and the repository reports machine checks only. We rely on the external checks. We have not replayed the Lean build or formalized the deduction in this note.

Use [Ernvall-Hytönen and Palojärvi, *Math. Comp.* 91 (2022)](https://doi.org/10.1090/mcom/3691), [Theorem 3 and Corollary 2, pp. 2–3 of the manuscript](https://arxiv.org/pdf/2003.01925v4#page=2). The Dirichlet theorem above supplies the zero condition for every divisor of $q$. Uniformly for $(a,q)=1$ and $t\ge q\ge3$, their estimates give
$$
 \psi(t;q,a)=\frac t{\varphi(q)}+O(\sqrt t\log^2 t),\qquad
 \pi(t;q,a)=\frac{\operatorname{li}(t)}{\varphi(q)}+O(\sqrt t\log t).
$$
Indeed $\log q\le\log t$ absorbs the modulus dependence, including $R_1(q)$ in their Theorem 3, which is $O(1+\log^2 q\log\log(3q))$. The term $R_1(q)$ is therefore $O(\sqrt t\log^2 t)$. The first sum weights prime powers by the logarithm of the underlying prime. Removing powers of exponent at least two costs $O(\sqrt t\log t)$ even over all classes, since each base prime up to $\sqrt t$ contributes at most $\log t$. Thus the same first estimate holds for $\theta(t;q,a)$, the sum of logarithms of primes alone.

## 2. A modulus just below the square root

Put $L=\log X$, $\ell=\log L$, $Z=\sqrt X/L^4$. List the primes $a_1=11,a_2=13,\ldots$ in order and take the largest $r$ such that
$$
 A=\prod_{i=1}^r a_i\le Z.
$$
Write $y=a_r$. By the ordinary prime number theorem $a_{r+1}\sim y$ and $\theta(y)\sim y$, hence $\log A=\theta(y)-\theta(7)$ and $0\le\log Z-\log A<\log a_{r+1}$ imply $y\sim L/2$ and
$$
 \log A=L/2+O(\ell).
$$
To obtain the second term in the theorem, sum the estimates of Section 1 over the two reduced classes modulo three, restoring the prime three. Then
$$
 y=L/2+O(\sqrt L\,\ell^2),\qquad
 r=\pi(y)-4=\operatorname{li}(y)+O(\sqrt y\log y)
 =\frac{L}{2\ell}\left(1+\frac{1+\log 2}{\ell}+O(\ell^{-2})\right).
$$
The final equality uses $\operatorname{li}(y)=y/\log y+y/\log^2 y+O(y/\log^3 y)$ by two integrations by parts and $\log y=\ell-\log 2+O(\ell^2/\sqrt L)$.

Define
$$
 d(a)=\frac{a^2+6a+1}{4},\qquad D=\sum_i (A/a_i)d(a_i).
$$
These numbers are integral. Since $4D\equiv A/a_i\pmod{a_i}$ for every $i$, the class $D\bmod A$ is reduced. Section 1 gives
$$
 \theta(2X;A,D)-\theta(X;A,D)=\frac{X}{\varphi(A)}+O(\sqrt X L^2)
   =\frac{X}{\varphi(A)}(1+O(L^{-2})).
$$
Here $X/\varphi(A)\ge X/A\ge \sqrt X L^4$. Dividing by $\log(2X)$ proves the stated lower count of primes. The estimate is for this individual varying residue, so no averaging over classes or moduli is needed.

## 3. Simultaneously many distinct large values

Fix any of these primes $P$. Put $Y=P/(8Ar)$. Uniformly $\log Y=L/2+O(\ell)$, while $D/A=O(ry)$ and $\max_i a_i=y=O(L)$. Thus $P\ge2D+4A$ and $Y>\max_i a_i$ eventually.

Use the [word identities and completion proved here](offsets.md) for the [construction of Round 8](../round8/construction.md). For each $i$ choose a prime $q_i\in[Y,2Y]$ congruent to $a_i$ modulo four, and put
$$
 k_i=(q_i-a_i)/4,\qquad c=(P-D)/A-2\sum_i k_i.
$$
The $k_i$ are nonnegative integers and $2\sum_i k_i\le rY=P/(8A)$, so $c$ is integral and at least two. The construction gives $T=\prod_i q_i\in\mathcal B_P$. Each coordinate admits at least $c_0Y/\log Y$ choices for an absolute $c_0>0$ by Section 1 at modulus four. Unique factorization bounds the number of ordered tuples for a fixed product by $r!$, including when primes repeat.

If $\mathcal T_P$ denotes these products, then $T\ge Y^r$ for every member and
$$
 \begin{aligned}
 \min\{\log|\mathcal T_P|,\min_{T\in\mathcal T_P}\log T\}
 &\ge r\log Y-O(r\log\log Y+r\log(2r))\\
 &\ge rL/2-O(r\ell)\\
 &=\frac{L^2}{4\ell}\left(1+\frac{1+\log 2}{\ell}+O(\ell^{-2})\right).
 \end{aligned}
$$
As $\log P=L+O(1)$, replacing $L$ by $\log P$ and $\ell$ by $\log\log P$ leaves the expansion valid. Enlarging $C$ gives the asserted simultaneous lower bound.

The proof uses precisely the original single-level classes. The [sparsity bound](../round9/analytic.md#the-sparsity-obstruction-at-a-quarter) explains why an error estimate summed over all smooth moduli would require extra work. The individual-class estimate here removes that issue. It also avoids both the product-collision and parity tests.

## 4. Frequency at the literal quarter for the original formula

The positive correction permits a smaller modulus when the threshold is exactly $\exp(R(P)/4)$. Let $E_P$ be the set of products from the [original formula](../round9/analytic.md#a-frequency-theorem), using odd labels equal to 5 or at least 9. Put $b=\sqrt{1+\log 2}$. For primes $P\in(X,2X]$ let $N(X)$ count those with at least $\exp(R(P)/4)$ distinct members of $E_P$ each at least that large. Then
$$
 \log N(X)=\frac L2+\left(\frac b2+o(1)\right)\frac{L}{\sqrt\ell}. \tag{1}
$$
The same holds if only the maximum or only the cardinality is tested. The lower estimate also holds for $\mathcal J_P$. The upper estimate in (1) concerns $E_P$ only.

For the lower bound fix $0<d<b$ and use
$$
 r=\left\lfloor\frac{L}{2\ell}\left(1-\frac d{\sqrt\ell}\right)\right\rfloor
$$
primes starting at 11 in Section 2. Let $S_1(r)$ be the logarithm of the product of the first $r$ primes starting at two. The [prime number theorem and partial summation](../round9/inverse.md#3-the-secondary-term) give
$$
 S_1(r)=r(\log r+\log\log r-1+o(1))
       =r(\ell-b^2+o(1)).
$$
This second expression holds whenever $r\sim L/(2\ell)$. Skipping four primes changes the sum by $O(\ell)$. Consequently
$$
 \log A=L/2-(d/2+o(1))L/\sqrt\ell.
$$
In particular $A\le Z$ eventually, so the same progression estimate supplies at least $X/(2AL)$ primes. For each, Section 3 with $\log Y=L-\log A+O(\ell)$ gives the simultaneous lower bound on the two logarithms
$$
 r(L-\log A)-O(r\ell)
 =\frac{L^2}{4\ell}\left(1+\frac{b^2-d^2+o(1)}{\ell}\right).
$$
This exceeds $R(P)/4$ uniformly. Let $d$ increase to $b$.

For the upper bound on either statistic, the largest product must be at least $\exp(R(P)/4)$, since all products are distinct positive integers when viewed as a set. Take a tuple realizing such a product. As in the [original upper bound](../round9/analytic.md#upper-bound-independent-of-any-prime-distribution-theorem), the labels are pairwise coprime because a common prime would divide $P$ and be smaller than $P$. Thus $\log A\ge S_1(r)$ by choosing one prime divisor per label. Also $A<P$ and $a_i+4k_i\le6P/A$. Hence
$$
 R(P)/4\le r(L+O(1)-S_1(r)).
$$
First $S_1(r)\le L+O(1)$ and $S_1(r)\sim r\log r$ imply $r=O(L/\ell)$, while the threshold gives $r\gg L/\ell$. With $u=r\ell/L$ we get $1/4\le u(1-u)+o(1)$, so $u\to1/2$. Using the second expression for $S_1(r)$ now gives
$$
 (u-1/2)^2\le\frac{b^2u^2+o(1)}{\ell}.
$$
In particular $r\ge (1-(b+o(1))/\sqrt\ell)L/(2\ell)$.

Each unordered label set contributes only one residue class modulo $A$, containing at most $3X/A$ integers in $(X,2X]$ because $A\le2X$. For fixed $r$ the reciprocal sum over such sets is bounded by
$$
 \frac{(2X)^{1/\ell}}{r!}\left(\sum_{m\ge1}m^{-1-1/\ell}\right)^r
 \le \frac{(2X)^{1/\ell}}{r!}(1+\ell)^r
 =\exp\left(-r\ell+O\left(\frac{L\log\ell}{\ell}\right)\right).
$$
The first inequality counts all ordered tuples after extracting the factor $(2X)^{1/\ell}$, and the last estimate uses Stirling's formula. The error is $o(L/\sqrt\ell)$. Multiplying by $3X$ and summing over $O(L/\ell)$ possible $r$ proves the upper bound in (1).
