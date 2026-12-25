# Sharp polynomial exponents for the middle spectrum

Companion research draft for Rudik Rompich. OpenAI Codex developed the argument and checks. Independent review remains open. We use the notation, slot rule and completion of [the interval note](middle-power.md), and the elementary order identities in §2 of [the small endpoint note](middle-small.md). This proof does not use the finite-state calculation there.

The [general classification](middle-classification.md) refines the upper bound below and handles every fixed endpoint. Let $A_h(K)$ be the largest number of distinct middle counts $M$ in a family of 3-uniform words on $K$ letters with $T=1$, $H=h$, and identical complete cut polynomials at each endpoint. Take the maximum to be zero when no such family exists.

**Theorem.** For every fixed $r\ge2$, as $K$ tends to infinity through all integers,
$$
 A_6(K)=\Theta(K),\qquad A_{3^r}(K)=K^{2r-1+o(1)},\qquad A_{2\cdot3^r}(K)=K^{2r-1+o(1)}.
$$
In particular the sharp exponent at $h=9$ is **three**. The upper bounds hold even if the endpoint cut records are allowed to vary and $T$ is any positive integer.

More generally, fix $h>1$ and let $w$ be the additive function on products given by
$$
 w(p)=2\quad(p\text{ prime}),\qquad
 \text{except that } w(2)=0\text{ if }4\nmid h .
$$
Here $w(1)=0$ and $w(ab)=w(a)+w(b)$, so multiplicities count. For all sufficiently large $K$, every 3-uniform word with $T>0$ and $H=h$ satisfies
$$
 M\ll_h K^{w(h)-1}.                                             \tag{1}
$$

## 1. An upper estimate at a small positive argument

Use $v_F,\lambda_F$ for the order and leading coefficient of the nonempty cut polynomial in channel $F$. Write $v=v_H$, $\lambda=\lambda_H$ and
$$
 e(X)=\Omega(\lambda(X))+v_T(X)-v(X)\ge0,\qquad
 g(X)=\Omega(\lambda(X))+e(X).
$$
All words have multiplicities at most three.

**Bounded length at a short cut.** If $H(A)>0$, then $[z]C_3(A)\ge(|A|-1)/2$. To see this, induct on length, with constants immediate. Otherwise $A=U x^a$ for nonempty $U$ below $x$. Choose a minimum positive split of $U$ into $q\le a+1$ pieces. Let $N_i$ denote the weighted count of its splits into $i$ pieces, meaning all splits of $U$. Refining the chosen split at one part gives
$$
 N_{q+1}\ge(|U|-q)/2
$$
by induction. The proper cuts of $A$ at or before the end of $U$ contribute $\sum_{i\ge1}\binom{a+1}{i-1}N_i$ by using the first piece before the cut and the rest in the slots of $x^a$. If $q\ge2$, the coefficient of $N_q$ is at least $a+1\ge(a+q-1)/2$. For $q=1$ that coefficient is one, and if $a\ge2$ the additional cut $Ux|x^{a-1}$ contributes at least two. This suffices since $a\le3$, proving the estimate.

If $v(U)<a$ and $H(Ux^a)=p$, then a minimum split has $q\le a$, so the same refinement estimate gives $p\ge N_{q+1}\ge(|U|-q)/2$. Consequently
$$
 |U|\le 2p+3.                                                   \tag{2}
$$

Fix a positive integer $n$ and evaluate at $z=1/n$, writing $u=1+z$ and $C(X)=C_2(X;z)$. The fresh-run formula of the small endpoint note gives
$$
 C(Ux^a)\le u^{a+2}n^{\min(a,2)} C(U).                         \tag{3}
$$
Indeed discarding negative powers can only decrease a polynomial with nonnegative coefficients at positive $z$. The terms before the remaining-run factor have multiplier at most $u^3 n^{\min(a,2)}$, and those remaining factors sum to $u^{a-1}$.

We claim that for a constant $D_h$ depending only on $h$,
$$
 C(X)\le D_h^{g(X)}u^{3|X|}n^{w(\lambda(X))-v(X)}
 \quad\text{whenever }\lambda(X)\mid h.                       \tag{4}
$$
Take $L\ge1$ large enough to bound $C_2(W;1)$ for all lengths at most $2h+6$. This is finite by relabeling. Choose $D_h\ge 2L$. Induct on length.

* Constants satisfy (4). At a forced concatenation immediately after the last maximum, $C$ multiplies with an extra $z$, $v$ adds with an extra one, $\lambda$ multiplies and $g$ adds.
* For $X=U x^a$ with $U$ nonempty below $x$, if $v(U)\ge a$ then $\lambda$ persists, $v$ drops by $a$ and $g$ does not decrease. Apply (3), since $a+2\le3a$. Otherwise (2) bounds the length, $v(X)=0$ and $\lambda(X)\ge a+1$, so $g(X)\ge1$. The choice of $D_h$ suffices.
* It remains to consider $X=Y B x^b$ where $Y$ ends in a maximum $x$, the gap $B$ is nonempty below $x$, and $b=1$ or $2$. Write $p=\lambda(B x^b)$, so $\lambda(X)=\lambda(Y)p$ and
$$
 v(X)=v(Y)+1+\max(0,v(B)-b).
$$
If $v(B)\ge b$, then $p=\lambda(B)$ and $g(X)=g(Y)+g(B)+b-1$. Otherwise $p=H(Bx^b)\ge b+1$, $|B|\le 2p+3$ and $g(X)\ge g(Y)+1$, by the identity $e(X)=e(Y)+\Omega(p)+v_T(B)-1$.

The cuts separating $Y$ from $Bx^b$ contribute
$$
 z C(Y)C(Bx^b).
$$
When $v(B)\ge b$, apply (3) to $B$ and induction on $Y,B$. The result is at most the right side of (4) divided by $D_h^{b-1}$. Otherwise use $C(Bx^b)\le L$ and induction on $Y$. This costs at most $L/D_h$ times the right side of (4). For $b=1$ these are all cuts.

For $b=2$, write $Y=A x$ so $A$ is empty or below $x$. A crossing piece must contain all three maxima, with the gap $B$ as a separate output after the first emitted maximum. Hence the remaining contribution is
$$
 M(B)\,Z(Y),\qquad Z(Y)=
 \begin{cases}
  1&A=\varnothing,\\
  [u^3 C_2(A)/z^2]_{\ge0}\big|_{z=1/n}&A\ne\varnothing.
 \end{cases}
$$
The polynomial part is taken before evaluation. We have
$$
 Z(Y)\le D_h^{g(Y)}u^{3|Y|}n^{w(\lambda(Y))-v(Y)+1}.
$$
For nonempty $A$ with $v(A)\ge1$ this follows from $Z(Y)\le n^2u^3 C(A)$ and induction on $A$. For $v(A)=0$ use (2) on $Y$ and bound the polynomial part by $C_2(Axx;1)\le L$, since it is one summand of the double-run formula. The empty case is immediate.

If $v(B)\ge2$, use $M(B)\le C(B)$ and induction. The extra power $+1$ in the bound for $Z$ is exactly the gain from $v(X)=v(Y)+v(B)-1$, and $g(X)=g(Y)+g(B)+1$ leaves a factor $1/D_h$. Otherwise $M(B)\le L$ and $p\ge3$ divides $h$. Our choice of $w$ ensures $w(p)\ge2$, enough to cover both the extra power in $Z$ and the extra unit of $v(X)$. This costs at most $L/D_h$ times (4). The separated and crossing terms together satisfy (4), completing the induction.

Now let the final word be $V=Bxxx$ on $K$ letters, with $n=3K$. For large $K$, (2) forces $v(B)=3$ and $\lambda(B)=h$. Also $v_T(B)\le1$ since $T(V)>0$, so $g(B)$ is bounded in terms of $h$. The middle slot formula gives
$$
 M(V)\le 3n^2 C(B)\ll_h n^{w(h)-1}
$$
because $u^{3n}\le e^3$. This proves (1), giving the claimed upper bounds on the number of possible integer counts.

## 2. Two independent parameters from one factor of three

The linear lower bound at six follows from the small endpoint note. For $r\ge2$ we construct $2r-1$ independently varying parameters at $h=3^r$.

Use the words $U_a$ of §1 there, so $C_m(U_a)=u^{a-1}$ at every capacity. Here $z$ again denotes a formal variable. Take $W_a=U_a c x y x x$ as there, with fresh $c,y$ below $U_a$ and fresh largest $x$. Its middle polynomial starts
$$
 C_2(W_a)=(a+2)+\left(\binom{a+2}{2}+3\right)z+O(z^2).
$$
Indeed the crossing contribution is $(u^{a+2}-1)/z$ and the separated contribution is $z u^{a+1}G$, where $G=3+3z+z^2$. Also $C_3(W_a)=zG u^{a+1}$ and $C_1(W_a)=u^{|W_a|-1}$.

With $a,c$ now positive integer parameters set
$$
 E_{a,c}=Q(J_1(W_a,U_c)),\qquad
 P(a,c)=\frac{(a+2)(a+2c+7)}{2}+3.
$$
The middle polynomial of $E_{a,c}$ has order one and leading coefficient $P(a,c)$, since $Q$ removes the constant after multiplying by $u^2$. Its hare polynomial is $zG u^{a+c+4}$, of order one with leading coefficient three. Further put
$$
 F_{a,c}=J_2(E_{a,c},\text{singleton}).
$$
By the double-join formula its middle constant is $P(a,c)$ and its hare polynomial is $G(1+z+z^2)u^{a+c+6}$. All these blocks have tortoise polynomial $u^{\text{length}-1}$.

Start with $J_1(E_{a_1,c_1},W_b)$ and successively single-join with $F_{a_i,c_i}$ for $2\le i\le r-1$, always on descending disjoint alphabets. The resulting word has middle order one and hare order two, with respective leading coefficients
$$
 (b+2)\prod_{i=1}^{r-1}P(a_i,c_i),\qquad 3^r.
$$
It has $r$ private triples. Its hare polynomial is $z^2G^r(1+z+z^2)^{r-2}$ times a power of $u$, with exponent determined by length since the polynomial degree is length minus one.

Take all $2r-1$ parameters positive odd and at most $K/(8r)$. The $U$ words are then permutations. Each $E$ supplies one double and each $F$ two, so there are $2r-3$ doubles and at most $(2r-1)K/(8r)+O_r(1)$ singleton labels. Fix $d=2r+3$ and raise the singleton count to $L=K-r-d-1$ as in the small endpoint note, using a single join with an equal pair if the shortfall is odd, then single joins with singleton children. This adds at most one double. Repeatedly apply $Q$ to reach $d$ doubles. The two leading coefficients persist since both orders are positive. The resulting length $L+2d+3r$ is common, so the complete endpoint records agree. The completion in §3 of the interval note works for this odd $d\ge5$ with at least two outer applications of $Q$. It gives 3-uniform words on $K$ labels with the displayed counts and $T=1$.

Finally, every factor $P(a_i,c_i)$ and $b+2$ divides the resulting $M$, which is polynomially bounded in $K$ for fixed $r$. There are at most $K^{o(1)}$ choices for the list of these factors by the elementary divisor bound from the interval note. For each fixed $P$, the identity
$$
 2(P-3)=(a+2)(a+2c+7)
$$
leaves at most $K^{o(1)}$ choices of $a$, and determines $c$ once $a$ is known. Thus the $\gg_r K^{2r-1}$ parameter lists give at least $K^{2r-1-o(1)}$ distinct middle counts.

For $h=2\cdot3^r$ start instead with $J_1(212,W_b)$ and attach $F_{a_i,c_i}$ for **every** $1\le i\le r-1$. The seed $212$ supplies one double, no triple and $C_2=C_3=z(2+z)$. Thus the number of doubles before padding is $2r-1$, the number of triples is $r$, and the hare polynomial is $z^2(2+z)G^r(1+z+z^2)^{r-1}$ times a power of $u$. The same $d=2r+3$ leaves at least two outer applications of $Q$ after padding. The middle count is twice the preceding product, with the same number of independent choices and the same divisor estimate. Since $w(2\cdot3^r)=2r$, this matches (1) as well. $\square$

Run **python3 -B growth.py | diff -u growth.txt -** beside the other scripts. The checks evaluate finite witnesses and cut identities. They do not replace the asymptotic estimates.
