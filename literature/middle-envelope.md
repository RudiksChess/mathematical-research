# A sharp binomial envelope for the entire middle cut record

Research draft for Rudik Rompich, developed with OpenAI Codex. This note results from a falsification audit of the [fixed endpoint classification](middle-classification.md). It strengthens the growth estimates and shortens the finite gap search. The two-sided estimates below are written proof candidates pending independent review.

## Statement

Let $h>1$ be composite, $c=c(h)$ the list maximum of the classification, and let $V$ range over 3-uniform words on $N$ labels with $T(V)=1$ and $H(V)=h$. Put $L=3N$, $D=L-2+2c$, and write $C_2(V;z)$ for the middle nonempty cut polynomial. As usual a binomial coefficient is zero if the lower index is negative or exceeds the upper one.

**Theorem.** For every sufficiently large $N$, simultaneously for $0\le j<L$,
$$
 \max_V [z^j] C_2(V;z)\ \asymp_h\ \binom{D}{L-1-j}.                 \tag{1}
$$
Here $\asymp_h$ means two inequalities with positive constants depending only on $h$, including equality to zero if the right side vanishes. The upper bound holds as soon as $N>h/2$ for each eligible word. A **single family** attains all the lower bounds at once. All its members have common complete endpoint records and each member satisfies all the lower bounds. When $c>0$ the family still supplies $N^{2c-1-o(1)}$ distinct middle fertilities.

For weak cuts of order $j\ge0$ the corresponding envelope, with the same witnesses and constants, is
$$
 \binom{D+j+1}{L}-\binom{D}{L}.
$$
Indeed each nonempty cut into $i+1$ pieces can be inserted into $j+1$ slots in $\binom{j+1}{i+1}$ ways. Vandermonde convolution sums (1), excluding the term with no nonempty pieces.

In particular each fixed nonempty index $j$ has maximum of order $N^{2c-1+j}$ when $2c-1+j\ge0$. If $c=0$ every eligible word has $M=0$ once $N>h/2$. The estimate does not determine the constants or count distinct records at every degree.

## 1. A sharper short-gap estimate

Throughout, each letter occurs at most three times in every auxiliary word. Use the notation and recursions of [the endpoint notes](middle-small.md) with $v=v_H$, $\lambda=\lambda_H$, and $u=1+z$. If $H(A)>0$, then
$$
 [z]C_3(A)\ge \tfrac23(|A|-1).                              \tag{2}
$$
The factor is sharp, with equality at $4321555$.

Induct on length, with constant words immediate. Otherwise $A=Ux^a$ with $1\le a\le3$ and $U$ nonempty below $x$. Write $B_i=[z^{i-1}]C_3(U)$ and $q=v(U)+1\le a+1$. Refine one piece at a time in a fixed minimal positive split. By induction
$$
 B_{q+1}\ge\tfrac23(|U|-q).
$$
Cuts of $A$ at or before the end of $U$ contribute $\sum_i\binom{a+1}{i-1} B_i$. For $q\ge2$ the coefficient on $B_q$ is at least $2(a+q-1)/3$ by the six possibilities $2\le q\le a+1\le4$. For $q=1$ it is one and, if $a\ge2$, the additional cut $Ux|x^{a-1}$ contributes at least two. Combining with the refinement term proves (2).

For $q\le a$, the slot formula now yields
$$
 H(Ux^a)\ge \binom{a+1}{q}B_q+
        \tfrac23\binom{a+1}{q+1}(|U|-q).
$$
A retained gap of value $p=H(Bxx)$ therefore has $|B|\le\lfloor(3p-5)/2\rfloor$ by $a=2$ and $q=1,2$. In $V=Axxx$ with $N\ge2$, if $q=v(A)+1\le3$ we have $h\ge4+\tfrac23(|A|-3)=2N$. Thus $N>h/2$ forces $v(A)=3$, $\lambda(A)=h$. This sharpens both finite cutoffs in the classification, without changing the test.

## 2. A coefficientwise upper bound

Write $F\preceq G$ for coefficientwise inequalities of Laurent polynomials. Fix $h$, and let $X$ be a nonempty word with multiplicities at most three, $\lambda(X)\mid h$, $\lambda_T(X)=1$. Collect the retained list exactly as in [Section 1 of the classification](middle-classification.md#1-counting-the-relevant-separated-maxima). Denote its length by $d(X)$. Put
$$
 \mu(X)=v(X)-2d(X),\quad r(X)=|X|-1-\mu(X),\quad
 g(X)=2\Omega(\lambda(X))+v_T(X)-v(X).
$$
Both $r,g$ are nonnegative by the order and prime-factor bounds. Write $C=C_2$. Let $B_h=8^{2h+6}$ and $D_h=2B_h$. On words of length $m\le2h+6$ we have $C(X;1)\le B_h$. Indeed a push/pop pattern and the output determine the input by matching pushes with pops. There are at most $4^m$ patterns, and multiplying these bounds over the pieces of each of at most $2^{m-1}$ cuts gives the claim.

We prove by induction that
$$
 C(X)\preceq D_h^{g(X)}z^{\mu(X)}u^{r(X)}.                     \tag{3}
$$
Two facts will be used repeatedly. A polynomial with nonnegative coefficients summing to at most $B_h$ and degree at most $r$ is bounded by $B_h u^r$. For $U$ nonempty below $x$, a fresh run satisfies
$$
 C(Ux^a)\preceq z^{-b}u^{a+b} C(U),\qquad b=\min(a,2).          \tag{4}
$$
Indeed the slot expansion has terms $E_{a-i}[z^{-m_i}u^{1+m_i}C(U)]_{\ge0}$, $m_i=\min(i,2)$ and $1\le i\le a$, where $E_0=1$ and $E_j=zu^{j-1}$ for $j>0$. Keeping the negative degrees gives a coefficientwise upper bound. Use $z^{b-m_i}\preceq u^{b-m_i}$ and $\sum_{i=1}^a E_{a-i}=u^{a-1}$. One can also replace $b$ by $a$ in (4).

Constants satisfy (3). At a forced split after the last maximum, $\mu$ adds with an extra one and $r,g$ add, matching multiplication of the two polynomials with one extra $z$. At a fresh terminal run $Ux^a$ with $v(U)\ge a$ use (4) with $b$ replaced by $a$. Here $\mu$ drops by $a$, $r$ increases by $2a$, and $g$ cannot decrease. In the remaining fresh case $v(U)<a$, the word has bounded length by (2), $\mu=0$, $g\ge1$, so the finite bound suffices.

For separated maxima write $X=Y B x^a$, $Y$ ending at a maximum $x$, nonempty gap $B$ below $x$, and $a=1,2$. The terms separating $Y$ from the gap contribute $zC(Y)C(Bx^a)$.
* For $v(B)\ge a$, the identities are $\mu(X)=\mu(Y)+\mu(B)+1-a$, $r(X)=r(Y)+r(B)+2a$, $g(X)=g(Y)+g(B)+a-1$. Apply (4) and the two inductive bounds. This costs at most $D_h^{1-a}$ times the right side of (3).
* For $v(B)<a$ let $\delta$ be one if $a=2,M(B)>0$, zero otherwise. Here $\mu(X)=\mu(Y)+1-2\delta$, $r(X)=r(Y)+|B|+a-1+2\delta$ and $g(X)\ge g(Y)+1$. The polynomial $z^{2\delta}C(Bx^a)$ is bounded by $B_h u^{|B|+a-1+2\delta}$ since $H(Bx^a)\mid h$ and the short-gap estimate applies. Thus the cost is at most $B_h/D_h$.

This settles $a=1$. At $a=2$, $Y=Ux$, with $U$ empty or below $x$. The crossing terms are $M(B)Z(Y)$, where $Z(x)=1$ and $Z(Ux)=[z^{-2}u^3 C(U)]_{\ge0}$ for nonempty $U$, by the three-slot split. We have
$$
 Z(Y)\preceq D_h^{g(Y)} z^{\mu(Y)-1}u^{r(Y)+1}.
$$
For $v(U)\ge1$ this follows by induction on $U$ because $\mu(Y)=\mu(U)-1$, $r(Y)=r(U)+2$, and $\lambda_T(Y)=1$ forces $v_T(U)\ge1$, $\lambda_T(U)=1$. At $v(U)=0$ the polynomial $Z(Y)$ is a summand of $C(Uxx)$, of bounded length by applying (2) to $Y$ and adding one. Here $\mu(Y)=0$, $g(Y)\ge1$ and $\deg Z(Y)\le |Y|-1$, so bound $zZ(Y)$ by $B_hu^{r(Y)+1}$. The case $Y=x$ is immediate.

For $v(B)\ge2$ multiply by $M(B)\preceq C(B)$, apply induction and use $r(Y)+1+r(B)\le r(X)$ to spend at most $1/D_h$ of (3). Otherwise the crossing vanishes or $\delta=1$, so $\mu(X)=\mu(Y)-1$, $M(B)\le B_h$ and the cost is at most $B_h/D_h$. Adding the separating and crossing bounds proves (3).

Finally, at $N>h/2$ write $V=Axxx$. Then $v_T(A)=1$, $\lambda_T(A)=1$, $v(A)=3$, $\lambda(A)=h$. Thus $g(A)=2\Omega(h)-2$ and $d(A)\le c$ by the list budget. Apply (4) with $a=3,b=2$ and then (3) to obtain
$$
 C(V)\preceq D_h^{2\Omega(h)-2} z^{1-2d(A)} u^{L-2+2d(A)}
 \preceq D_h^{2\Omega(h)-2} z^{1-2c} u^D.
$$
The last inequality uses $z^i\preceq u^i$ for $i\ge0$. Extracting coefficients gives the upper bound in (1).

## 3. Matching lower bounds with the same witnesses

Use $F\succeq_h G$ to mean $F\succeq c_h G$ with a positive constant depending only on $h$. Write $T_r(m)=\sum_{j=r}^m\binom mj z^j$. We will use the following product observation. For finitely many factors of degrees $m_i$ totaling $m=O_h(N)$ and fixed nonnegative thresholds $r_i$, if $m_i\gg_h N$ whenever $r_i>0$ then
$$
 \prod_i T_{r_i}(m_i)\succeq_h T_{\sum_i r_i}(m).              \tag{5}
$$
For any $j\ge\sum_i r_i$, divide its coefficient on the left by $\binom mj$. The ratio is the probability that sampling $j$ distinct objects from disjoint boxes of sizes $m_i$ meets the thresholds. It suffices to prescribe the boxes of the first $\sum_i r_i$ draws in order. Each prescribed box occupies a uniformly positive fraction of the remaining population. With all thresholds zero this is equality.

Use the construction of [Sections 2–3 of the classification](middle-classification.md#2-realizing-the-list), keeping the same witnesses throughout. For $c>0$, choose every variable odd parameter in $[N/(16(c+1)),N/(8(c+1))]$. The proof there still gives a common pair of complete endpoint polynomials, and its divisor estimate still gives $N^{2c-1-o(1)}$ distinct middle counts. At $c=0$ use just the passive blocks.

Normalize the building blocks as follows.

* A passive block $Z_p$ has $z^{-1}C(Z_p)=(u^p-1)/z\succeq u^{p-1}$ by binomial comparison.
* An unmodified block $W_a(B)$ has
$$
 zC(W_a)=\beta(u^{a+2}-1)+z^2 u^{a+1}C(Bxx),\qquad \beta=M(B)>0 .
$$
Its degree on the left is $m=a+|B|+4$. Thus $zC(W_a)\succeq_h T_1(m)$. For $1\le j\le m/2$ the ratio $\binom{a+2}{j}/\binom mj$ is bounded below by a positive constant, by cancelling the fixed difference of the upper indices. For $m/2<j\le m$ use the highest monomial of $C(Bxx)$, which is monic of degree $|B|+1$. Its contribution is $\binom{a+1}{j-|B|-3}$, whose ratio to $\binom mj$ is again bounded below since $|B|+3$ is fixed.
* For a modified block $E_{a,b}(B)$, multiplying the preceding normalized polynomial by $u^{b+3}$ and then removing its coefficient of degree one gives exactly $zC(E_{a,b})$. By (5) and the preceding comparison this is $\succeq_h T_2(m+b+3)$.

Before combining, a total $c$ of the blocks have been multiplied by $z$, and a total $q$ of passive blocks by $z^{-1}$. The product of all normalized polynomials, including the single-join factors $u^2$, starts at degree $s=\max(0,2c-1)$ and, by (5), dominates $T_s$ of its own degree up to a fixed factor. This remains true after including all subsequent normalized factors. More explicitly, maintain a normalized polynomial $z^a C$ with initial exponent $a=c-q$. Each fresh lift or double join during order reduction increases $a$ by one, multiplying this normalized polynomial by $u^2$ or $u^2(1+z+z^2)$, respectively. No subtraction is needed because the input order is positive. Padding uses powers of $u$, as does $Q$ at positive order. The final join with the tight permutation product $R$ and triple of new maxima increases $a$ by one more and multiplies by $C(R)u^3(1+z+z^2)$, since the input product has positive order. Here $C(R)=u^{|R|-1}$. The factor $1+z+z^2\succeq \frac12 u^2$ occurs boundedly often for fixed $h$.

The final exponent is $c-q+(c+q-2)+1=2c-1$. All extra factors have threshold zero, and total degree is $L-1+(2c-1)=D$. Hence
$$
 z^{2c-1} C(V)\succeq_h T_{\max(0,2c-1)}(D).
$$
This gives the lower bound in (1), including $c=0$ when the left side is $C(V)/z$. The maximizing word need not be selected separately for each index. $\square$

## 4. Scope of the audit

The [forward-only tests](endpoint_attack.py) and [transcript](endpoint_attack.txt) compute preimage counts by the actual bounded run stack, then compute cut polynomials by splitting at the first cut. This is independent of the inverse recurrences used in the research code. The checks include all packed words with multiplicities at most three through length seven and, through length nine, those using at most four labels. They also enumerate all 369,600 inputs with four labels each occurring three times, independently at each capacity. These finite checks test the decomposition, exact crossing term, budget, sharper proper-cut estimate, and coefficientwise upper estimate. They cannot prove the asymptotic lower comparison.
