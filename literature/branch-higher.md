# Four coefficients, a fifth with corrections, and a sixth that cannot be prescribed

**Research draft for Rudik Rompich, developed with OpenAI Codex.** These are computer-assisted proof candidates. The derivation, search for obstructions and verification code are AI contributions. The algebraic obstruction through order five is verified in Lean. The other conclusions remain written arguments and finite checks, pending independent review.

The [exact image modulo 25](branch-image.md) strengthens the obstruction to a sharp counting result and gives the optimal length at that modulus.

## 1. A boundary for the standard family

Use exactly the [branch operations of the threshold note](branch-threshold.md#6-interpretation-for-the-hare-and-tortoise-maps). For $z=(1-u)^{-1}$ take
$$
 G=z^{3r+s} K^j \prod_{i=1}^r P_{q_i},\qquad
 K=z-1+z^{-1},\qquad
 P_q=\frac{z^2}{z-1}\left(z^{(q-1)/2}+z^{(q+1)/2}-2\right).
$$
Each $q_i$ is odd and at least nine, repetitions allowed, $s\ge2$ and $0\le j\le\min(c,r)$. A single integer $j$ is shared by the prime powers of the modulus. Each word has multiplicities at most two and positive counts under both maps, by the cited construction.

For $k\ge2$ let $R_k(c)$ be the minimum $r$ that realizes *every* tuple of weak cut coefficients $[u^i]G$ through $i=k$ modulo *every* $m>1$ coprime to six, with the constant coefficient a unit. Use $\infty$ if there is no uniform bound. The count of prescribed coefficients is **$k+1$**.

| Order | Proposed result |
|---|---|
| 2 | [Earlier classification](branch-threshold.md), with thresholds 11, 8 and 7 |
| 3 | $R_3(0)=16$, $R_3(1)=12$, $R_3(c)=10$ for $2\le c\le8$, and $R_3(c)=9$ for $c\ge9$ |
| 4 | $R_4(c)$ is finite exactly when $c\ge4$. The [global threshold draft](branch-global.md) gives the proposed exact values, ranging from 84 down to 54. |
| 5 and higher | $R_k(c)=\infty$ for every budget. Even allowing arbitrarily many corrections, the tuple $1+u^5\bmod (25,u^6)$ is missing. |

Thus the [large-prime result at fixed order](local-branching.md#3-arbitrary-fixed-order-via-mixed-character-sums) genuinely needs a restriction on the modulus. The negative results concern this family only. They place no restriction on all positive words or on the validity of the typical quarter.

Throughout, a factor with parameter $q=1$ represents a neutral choice up to padding because $P_1=z^2$. For actual words use an odd positive $q\ge9$ sufficiently close to $1$ at the relevant prime powers. This is possible since every fixed coefficient is a rational polynomial in $q$ with bounded denominator, and one can impose extra digits before CRT. Accordingly, upper bounds persist at larger $r$, and failures exclude smaller $r$.

## 2. Third-order arithmetic

Set $t=\log z$ and $\lambda_i=[t^i]\log(G(1-e^{-t})/G(0))$, with $G$ here viewed in the variable $u$. Through order three all required denominators are units for $(m,6)=1$. Each $\lambda_i$ has leading term $[u^i]G/G(0)$ plus a function of previous normalized coefficients. Padding adjusts $\lambda_1$ arbitrarily and leaves the higher coordinates unchanged. Thus the target is a product and two sums
$$
 \prod q_i=H,\qquad \sum V(q_i)+2j=v,\qquad \sum T(q_i)=t_3,\qquad
 V(x)=\frac{x^2+2-3x^{-2}}{48},\quad T(x)=x-2x^{-1}+x^{-3}.
$$
Here $v=2\lambda_2$ and $t_3=192\lambda_3$. For the formula, the expansion of $(2e^{qt/2}\cosh(t/2)-2)/(qt)$ begins with
$$
 1+\frac{q^2+1}{4q}t+\frac{q^2+3}{24}t^2+
 \frac{q^4+6q^2+1}{192q}t^3.
$$
For coefficients $a,b,d$ the logarithm has cubic term $d-ab+a^3/3$. The remaining factor $e^{2t}t/(e^t-1)$ has no cubic term in its logarithm since its logarithm minus $3t/2$ is even. This gives $T(q)=(q^2-1)^2/q^3$. The logarithm of $K=2\cosh(t)-1$ is even, so a correction changes only $v$ at these orders.

### Lower bounds with all corrections retained

Start at $(1,0,0)$ and repeatedly multiply the first component by each unit $x$, adding $V(x)$ and $T(x)$ in the other two components. Keep the union at each step. At the last step test $(H,v-2j,t_3)$ for every $j=0,\ldots,r$. The [exact recurrence](branch_higher.py) gives the following table, cross-checked by a second recurrence using the original polynomial coefficients.

| $r$ | modulus | $(H,v,t_3)$ | possible $j$ before the budget cap |
|---:|---:|---:|---|
| 15 | 25 | (3,20,10) | 1 through 15 |
| 11 | 25 | (12,10,5) | 2, 4, 5, 7, 9, 10, 11 |
| 9 | 25 | (2,4,5) | 4, 9 |
| 9 | 49 | (3,1,7) | 0, 1, 2, 3, 5, 6, 7, 8, 9 |
| 8 | 25 | (1,1,2) | 4 |
| 8 | 49 | (5,6,7) | 0, 1, 2, 5, 6, 7, 8 |

The first two rows rule out 15 at budget zero and 11 at budget one. At nine factors the two targets combine modulo $1225$ and force all nine corrections. At eight factors the intersection is empty.

### Regular solutions at small and intermediate primes

Scale each Jacobian column by its parameter, the product row by $1/H$ and the variance row by 24. The columns become
$$
 (1,\ x^2+3x^{-2},\ x+2x^{-1}-3x^{-3}).
$$
Regularity means that some three columns are linearly independent modulo $p$. As in the [two-row argument](branch-threshold.md#3-regular-points-and-the-finite-prime-checks), a regular representation lifts to every target with the same reduction at $p$, by solving for the next three digits at each step. The correction count stays fixed.

For $p=5,7,11,13,17,19,23$, initialize the attainable set at length three by all triples of units with independent columns. Extend by the previous recurrence with unrestricted further factors. This finds exactly the regular targets because one can permute independent columns to the front. For each $p\in\{5,7\}$ and target form the set of $j\in[0,r]$ that leave a regular target after subtracting $2j$. Check all pairs of these sets across the two primes. The table gives missing *uncorrected* regular targets and the worst first common correction.

| $r$ | missing at 5 | missing at 7 | maximum of the smallest shared $j$ |
|---:|---:|---:|---:|
| 9 | 50 | 2 | 9 |
| 10 | 40 | 0 | 2 |
| 12 | 20 | 0 | 1 |
| 16 | 0 | 0 | 0 |

At 11 through 23 there are no missing regular targets at length nine. For the 69 primes $29\le p<400$, fix product one and consider quadruples
$$
 (x,y,z,(xyz)^{-1}),\qquad 1\le x\le6,\quad y,z\ne0,
$$
requiring that the first three columns be independent. The [finite check](branch_higher.txt) finds that the fraction of $\mathbb F_p^2$ hit by the two sums is at least $730/1369>1/2$, with the minimum at 37. Hence every sum pair belongs to the sum of two such sets by intersection with a reflected translate. Eight factors now realize every sum pair at product one, and one more factor $H$ realizes every product after subtracting its two contributions. Regularity is preserved.

### Large primes by a fourth-moment estimate

For $p\ge400$ put $D=\mathbb F_p^\times\times\mathbb F_p^2$ and $F(x)=(x,V(x),T(x))$. For a character of $D$ take the sum
$$
 S=\sum_{x\ne0}\chi(x)\exp(2\pi i(aV(x)+bT(x))/p).
$$
The nonprincipal sums are bounded by $5\sqrt p$. With $(a,b)=(0,0)$ this is multiplicative orthogonality. Otherwise the pole at zero has order three if $b\ne0$ and two otherwise. The polynomial part has degree at most two, the multiplicative argument adds no other finite zero or pole, and no pole order is divisible by $p$. Use [Cochrane and Pinner, equations (1.5)–(1.9)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2), with $M\le2,L\le4$.

Let $E$ count ordered quadruples with $F(x)F(y)=F(x')F(y')$ in $D$. Fix $h=xy$ and write $s=x+y$. Directly
$$
 48(V(x)+V(y))=(1-3/h^2)(s^2-2h)+4,\quad
 T(x)+T(y)=s(1-2/h-3/h^2)+s^3/h^3.
$$
For $h^2\ne3$ the first sum fixes $s$ up to sign. The second, an odd cubic, fixes the sign unless it vanishes. Each sum $s$ permits at most two ordered pairs by the quadratic equation. At most six ordered pairs per product give vanishing cubic, and for each the second pair has at most four possibilities. Thus this product contributes at most $2(p-1)+12$. At the at most two exceptional products the cubic still allows at most six choices for the second pair. Consequently
$$
 E\le 2(p-1)^2+20(p-1)\le2.05p^2.
$$
By character orthogonality $\sum |S|^4=|D|E$. For each target, Fourier inversion gives main term $(p-1)^8/p^2$ for nine factors and absolute error at most $(5\sqrt p)^5 E$. Any singular tuple has every column in one plane through zero. Each such plane admits at most five parameters by multiplying the linear relation by $x^3$, which gives a nonzero polynomial by the distinct pole orders. Thus at most $(p^2+p+1)5^9$ singular tuples occur across all targets. After division by $p^6$, the main term exceeds $0.98$, the error is below $0.81$, and the singular cost is below $0.001$. Every target has a regular tuple.

For all primes above seven every correction is therefore admissible at length nine and above. Use the common choice from the two small primes, lift at each prime power and combine each coordinate by CRT. The lower table proves optimality.

## 3. Obstructions at the next two orders

Set $X=z-1=u/(1-u)$, so $u=X/(1+X)$. This invertible triangular substitution preserves realizability through each order over every residue ring. For $F(X)=G(X/(1+X))$ define the logarithmic derivative coordinates
$$
 w_i=[X^i]\frac{XF'(X)}{F(X)},\quad H=F(0).
$$
These are additive under multiplication without dividing by $i$. For coefficients $a_i=[X^i]F$, use
$$
 w_i=H^{-1}\left(i a_i-\sum_{t=1}^{i-1}a_{i-t}w_t\right).
$$
Work modulo 25 with $5\nmid H$ and let $\phi(H)=(H^4-1)/5\bmod 5$. This is a homomorphism from multiplication to addition. Also $w_5\equiv w_1\bmod5$. One way to see this last fact is to factor $F/H$ over $\mathbb F_5$ modulo $X^6$ as $\prod_{i=1}^5(1-b_i X^i)$ by matching coefficients successively. In the fifth coordinate only the factor with $i=1$ contributes, giving $-b_1^5=-b_1$.

Define two additive functionals modulo five
$$
 \begin{aligned}
 A(F)&= w_4-\phi(H)-4w_2-3w_3,\\
 B(F)&= (w_5-w_1)/5-2w_1-4w_2-4w_3-2w_4 .
 \end{aligned}
$$
The quotient in $B$ uses coordinates modulo 25. The following checks on the generators are exhaustive.

| generator | $A$ | $B$ |
|---|---:|---:|
| $z=1+X$ | 0 | 0 |
| $K=1+X^2/(1+X)$ | 3 | 0 |
| $P_q,\ 5\nmid q$ | 0 | 0 |

For the last row remove $z^2$ and compute the coefficients
$$
 a_i=\binom{(q-1)/2}{i+1}+\binom{(q+1)/2}{i+1},\quad 0\le i\le5.
$$
They depend modulo 25 only on $q\bmod125$, since $(i+1)!$ contains at most one factor of five. The [checker](branch_higher.py) applies the recurrence for $w_i$ to one odd representative from each of the 100 unit classes. Only these classes matter since the product count is a unit. It separately tests actual words and matched operations against the inverse recurrence.

Every allowed product therefore satisfies $A=3j\bmod5$ and $B=0$. At order four the target $1+X^4$ has $A=4$, forcing $j\equiv3\bmod5$. To force **four** corrections use $1+3X^4$, with $A=12\equiv2\bmod5$, whence $j\equiv4\bmod5$. At order five the target $1+X^5$ has $w_5=5$ and earlier coordinates zero, so $B=1$. This target equals $1+u^5$ to order five. Truncation shows the obstruction persists at every higher order.

### Scope of the Lean theorem

[Higher.lean](../formalizations/branch/Higher.lean) proves `Branch.Higher.no_order_five` over the six coefficients in $X$ modulo 25. Its inductive family contains arbitrary products of $1,z,K$ and the binomial cores for $q=2n+1$ with $n$ any natural number. This enlarges the family by omitting any coupling between the number of corrections and donors. The theorem excludes the coefficient tuple $(1,0,0,0,0,1)$. The Euler derivative of a product obeys the product rule by explicit ring identities. Each generator satisfies either $5H=0$ or $F W=XF'$ with $5 B(F)=0$ in the sense of the undivided linear expression in the coordinates of $W$. The second alternative is checked by explicit witnesses. The first is absorbing under multiplication and excludes the target automatically. A kernel reduction verifies a block of 125 steps with exact return to the starting core, and induction handles arbitrary parameters.

Lean 4.29 reports only `propext` and `Quot.sound` for this theorem. The word interpretation, the change $u=X/(1+X)$ and the positive universality assertions remain external to this particular theorem.

## 4. Why four corrections suffice at order four for some bounded length

This section establishes finiteness, without claiming an optimal number of branches. Write
$$
 L_i=w_i-(-1)^{i-1}w_1,\quad i=2,3,4 .
$$
These coordinates ignore padding. They and $H$ determine the required order-four record up to the adjustment of $w_1$ by padding, since $2,3,4$ are units. The invariant $A$ becomes $L_4-\phi(H)-4L_2-3L_3$ modulo five.

At a prime $p\ge5$ treat the data as points of
$$
 D_p=\mathbb Z_p^\times\times\mathbb Z_p^3
$$
with multiplication in $H$ and addition in the $L_i$. Use $P_q$ for $q\in\mathbb Z_p^\times$ by the rational binomial formulas. The coefficients are integral by continuity from positive odd integers. Each local value can be approximated to the needed precision by an odd integer $q\ge9$. At five this may require an extra digit of $q$.

### The primes five and seven

The following argument identifies which subgroup is generated, then checks that products of *bounded* length suffice there. We spell out the distinction because density alone would not give a uniform bound.

For $p=5,7$ put $\Phi_p(H)=\log(H^{p-1})/p$ using the convergent $p$-adic log. The pair $(H\bmod p,\Phi_p(H))$ identifies the group of units with $\mathbb F_p^\times\times\mathbb Z_p$. Indeed on $1+p\mathbb Z_p$ the logarithm and exponential converge as inverse series, and multiplication by $p-1$ is invertible on $\mathbb Z_p$. Thus in any fixed nonzero class the second coordinate ranges bijectively over $\mathbb Z_p$.

At seven work in all of $D_7$ with additive coordinates $(\Phi_7,L_2,L_3,L_4)$. At five work in $\ker A$ with additive coordinates
$$
 \left(\Phi_5,L_2,L_3,\frac{L_4-\Phi_5-4L_2-3L_3}{5}\right).
$$
These identify the subgroup with $\mathbb F_5^\times\times\mathbb Z_5^4$ since $\Phi_5\bmod5=\phi$. The generator rows in these respective coordinates modulo $p$ are
$$
 p=5,\quad q=3,7,9,11:\quad
 \begin{pmatrix}1&3&1&4\\0&3&0&3\\2&0&0&2\\3&0&0&2\end{pmatrix},
 \qquad
 p=7,\quad q=3,5,9,13:\quad
 \begin{pmatrix}6&1&1&3\\6&0&5&5\\5&0&2&4\\2&0&0&0\end{pmatrix}.
$$
The determinants are 1 and 1 modulo their primes. At five use $\Phi_5=t-5t^2/2\bmod25$ where $t=(q^4-1)/5$ is computed as an exact integer (one needs $q^4$ modulo 125). In computing $L_i$ one can discard $z^2$ as before. Residues $q$ below nine stand for local parameters approximable by actual donors.

The four rows span $\mathbb Z_p^4$ since the determinants are units. Multiplication of the rows by $p-1$ kills their finite component without changing spanning. Nonnegative integer multiples are dense in the resulting additive factors. The finite component is covered by the available residues of $q$. This shows density of finite products in $D_7$ and in $\ker A$ at five.

To bound the length, take four independent variables and the map to their product and three sums of $L_i$. This rational map has full Jacobian rank at some tuple in $(\mathbb Z_p^\times)^4$. Indeed after column scaling and normalizing the product row its column functions are $1,qL'_2,qL'_3,qL'_4$. The binomial core has constant coefficient $q$ and first coefficient $(q-1)^2/4$. The logarithm argument in [the pole calculation](local-branching.md#2-a-curve-obtained-from-one-family-of-words) gives a pole of order $i$ in $w_i$ at zero over characteristic zero, with leading coefficient $(-1)^{i-1}/4^i$. Subtracting multiples of $w_1$ preserves the distinct pole orders for $i\ge2$, as does logarithmic differentiation. No nonzero linear combination vanishes on the infinitely many units. Thus four columns can be chosen independent.

The image of the four-variable map contains an open neighborhood of its value there. For an elementary verification, let $J$ be the invertible derivative over $\mathbb Q_p$ at the chosen tuple $a$ and write the map as $f$. For sufficiently large $n$,
$$
 p^{-n}J^{-1}\big(f(a+p^n t)-f(a)\big)=t+pR(t)
$$
where $R$ is a convergent power series on the unit ball with integral coefficients tending to zero. This follows by expanding the powers of unit denominators geometrically, so the finitely many fixed denominator losses are absorbed in terms of degree two and higher. To solve for any right side $b$ in the unit ball, iterate $t\mapsto b-pR(t)$, a strict contraction. This proves the neighborhood assertion without requiring the Jacobian to be a unit modulo $p$.

If $U$ is this open set of fourfold products, its translates by finite products cover the relevant compact group. For any target $d$ the open set $dU^{-1}$ meets the dense semigroup. A finite subcover now bounds the length uniformly. The local identity $q=1$ permits extension to any larger length.

### The remaining primes and CRT

For $p\ge11$ modulo $p$ the three functions $L_i$ and 1 are linearly independent by the same poles after clearing $q^4$. A polynomial of degree at most eight cannot vanish on the $p-1>8$ units unless identically zero. Likewise $1,qL'_2,qL'_3,qL'_4$ are independent, since $2,3,4$ stay nonzero. Thus a regular four-tuple exists. In the finite group $\mathbb F_p^\times\times\mathbb F_p^3$ the donor points generate everything. Their additive projections span by independence, and multiplying by $p-1$ isolates that additive part. Their first coordinates run over every unit. Finite products therefore cover the group, and one may reserve the regular tuple first and represent the remaining target afterwards. This gives a length depending on $p$, sufficient also for lifting to all powers by the rank argument.

For a bound uniform in $p$, the [large-prime argument](local-branching.md#3-arbitrary-fixed-order-via-mixed-character-sums) applies to $L_2,L_3,L_4$ at sufficiently large primes. Explicitly any nontrivial additive phase has pole order at most four at zero and polynomial part of degree at most four. The same mixed character estimate gives $8\sqrt p$. At length nine the principal count is $(p-1)^8/p^3$ with error at most $(8\sqrt p)^9$. A singular tuple lies in one of $O(p^3)$ hyperplanes of columns, each admitting at most eight parameters. Hence a regular representation exists for all sufficiently large $p$. The finitely many smaller primes have finite length bounds as proved above.

Take the maximum of these bounds and four. If five divides the modulus, choose the unique $j\in\{0,1,2,3,4\}$ making $A-3j=0$ at five. For a target specified only modulo five one may choose an arbitrary lift first. Otherwise take $j=0$. Remove $K^j$ from the target at every prime power. At five the remaining target belongs to $\ker A$, and elsewhere there is no restriction. Realize the ordinary factors at a common length and combine the parameters by CRT, retaining enough digits for the binomial denominators. Finally choose the padding $s\ge2$ to obtain $w_1$. The resulting family permits $j$ matched choices because its length is at least four. This proves finiteness for order four precisely at budgets at least four.

## Reproduction and scope

From the repo root run

    python3 -B literature/branch_higher.py --words | diff -u literature/branch_higher.txt -

Without the optional word audit, the arithmetic checks need only the Python standard library. The finite runs verify the tables, the modular identities and the numerical margins. The character sums, lifting and compactness arguments are written mathematics. The most important review questions are whether the two coordinates at five are treated at sufficient precision and whether the word operations are understood with exactly the stated restrictions.
