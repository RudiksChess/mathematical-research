# Two invariants distinguish all histories of depth at most two

For [restricted histories](../round10/testable.md), count the initial operation in the depth. Write the cut series as $G=H+Du+Eu^2+\cdots$ and put $N=2HE-D(D+H)$.

**Theorem.** The pair $(H,N)$ determines the entire history among all histories of one or two operations. Neither coprimality nor the additional residue $D\bmod H$ is necessary. In particular, all the linear-order collisions in [the depth-two count](../round11/collisions.md) are separated by $N$.

The proof uses the [third-moment formula](../round11/projection.md#4-a-quartic-test-at-arbitrary-depth). At a fixed output count, its leading part decreases as the initial exponent increases. It becomes nearly flat near the largest possible initial exponent. Integrality of the two final shifts supplies the necessary separation there.

## 1. A common parametrization

Write $z=(1-u)^{-1}$, $K=z-1+z^{-1}$ and $L(f)=z^2(f(z)-f(1))/(z-1)$. The parent is
$$
 P=L(K^\epsilon z^k),\qquad k\ge 2+\epsilon,\quad \epsilon\in\{0,1\}.
$$
Its exponents are $2,3,\ldots,k+1$ with the largest increased by $\epsilon$. The last operation gives $L(K^d z^sP)$ with $d\in\{0,1\}$ and $s\ge0$, excluding $s=1$ for $d=0$ and $s=0$ for $d=1$. To include a single operation $L(K^d z^a)$ use a virtual parent $k=1$, $\epsilon=0$, $P=z^2$ and $s=a-2$. In this case include every $a\ge2+d$, independently of the usual shift restriction.

With $a=H$ the output count, all these parameters satisfy
$$
 2a=k(k+3+2s)+2\epsilon. \tag{1}
$$
Knowing $a,k$ gives $\epsilon$ uniquely since $k\mid2(a-\epsilon)$ when $k\ge3$ and smaller indices require $\epsilon=0$. It also gives $s$.

Put
$$
 \xi=d-1/24+\frac{\epsilon(k^2-1)}{2k^2},\qquad
 T=\frac{\epsilon(k^2-1)(k^2-4)}{2k^2}.
$$
The sum of squared deviations of the exponents from their mean, divided by two, plus $dk$ is $k^3/24+k\xi$. The sum of cubed deviations is $T$. Indeed for $\epsilon=0$ the centered exponents are symmetric, with second moment sum $k(k^2-1)/12$. Increasing the largest by one raises their first, second and third sums of powers about the old mean by $1,k,(3k^2+1)/4$. Centering again gives the formulas.

The quartic identity of round 11 now reads
$$
 N=F_a(k)-a^2/12+a^2 C,\qquad
 F_a(x)=\frac{a^4}{12x^2}+\frac{a^2x^2}{24}-\frac{x^6}{576},
$$
$$
 C=\xi\left(1-\frac{k^4}{12a^2}-\frac{k^2\xi}{a^2}\right)+\frac{T}{3a}.
 \tag{2}
$$
Here $-1/24\le C\le 43/24$. To check this, $-1/24\le\xi\le35/24$ and $0\le T\le k^2/2$. The factor in parentheses lies in $[0,1]$ by $2a\ge k(k+3)$ and $k^2/3+4\xi<(k+3)^2$. Also $T/(3a)\le1/3$. At fixed $a,k$ the two modes have different $N$ because raising $d$ from zero to one increases $C$ by
$$
 1-\frac{k^4}{12a^2}-\frac{k^2(\xi_0+\xi_1)}{a^2}>0,
$$
where $\xi_d$ denotes the corresponding choice. Indeed $\xi_0+\xi_1\le23/12$ and $k^2/3+23/3<(k+3)^2$.

## 2. Distinct initial indices

Suppose two histories at $a$ have equal $N$ and indices $k<l=k+j$. Define
$$
 R=2a,\qquad v=R/(kl)=1+\delta.
$$
By (1) at the larger index,
$$
 \delta\ge (j+3)/k.
$$
The difference between the two half-integers $k+s+3/2$ and $l+s'+3/2$ is
$$
 \frac{j\delta}{2}-\frac{\epsilon}{k}+\frac{\epsilon'}{l}.
$$
This is strictly positive by the preceding bound and $j\ge1$. It is an integer, so
$$
 j\delta\ge 2-2/l. \tag{3}
$$
On the other hand, exact subtraction in (2) gives
$$
 \frac{11}{6}\ge\frac{F_a(k)-F_a(l)}{a^2}
 =\frac{l^2-k^2}{48}\left[
 (v-v^{-1})^2+\frac{(l^2-k^2)^2}{3R^2}
 \right]\ge\frac{kj}{24}(v-v^{-1})^2. \tag{4}
$$

If $k\ge100$, then $j\delta\ge3/2$. When $\delta\ge1/2$, (4) is at least $k/32>11/6$. Otherwise $v-v^{-1}=\delta(1+1/v)\ge5\delta/3$ and $\delta\ge\sqrt{3/(2k)}$ by multiplying $\delta\ge j/k$ and $\delta\ge3/(2j)$. Hence (4) is at least
$$
 \frac{25}{216}(3/2)^{3/2}\sqrt{k}>11/6.
$$
Both cases are impossible.

Thus $k<100$. Since $v-v^{-1}\ge\delta\ge j/k$, (4) implies $j^3\le44k$, giving $j\le16$. It also gives $\delta^2\le44/(kj)$. Consequently
$$
 2a=l(k+k\delta)\le l(k+7\sqrt{k})<116\cdot170<20000.
$$
Any counterexample has count below 10,000.

## 3. Finite part

Run [rigidity.py](rigidity.py) with Python 3.9 or newer. It uses the defining coefficient recurrence in integer arithmetic. For each allowed initial exponent and mode it reads the coefficients directly from the exponent list, then tries every allowed final shift with $D(P)+sk\le10000$ and both modes. The initial exponent need only run through $\lfloor\sqrt{20000}\rfloor$ by (1). It also includes the single-operation paths, verifies (2) after clearing denominators and inserts each pair $(a,N)$ into a dictionary, stopping on any repetition.

The [output](rigidity.txt) has 170,057 histories and 170,057 distinct pairs. This completes the proof. The analytic separation used the special form of the one-operation parent. The result does not decide whether the normalized triples remain distinct at arbitrary depth.

## 4. Recovering the parent count at arbitrary depth

There is also a range of uniform separation without any depth restriction. For a history of count $a$, write $b$ for its penultimate count, using the virtual parent of count one for a single operation.

**Large-shift theorem.** If $a>32b^{5/2}$, any other restricted history with the same $(a,N)$ has the same penultimate count $b$. If the linear residues also agree, then the two outputs agree through degree two in $u$ **without** a shift. Equivalently their inputs to the last lift, including the padding and any $K$ factor, agree through degree three.

**Proof.** Let $P$ denote the parent and $L_0$ its degree in $z$. Its exponent list has minimum two and contains every integer from two to $L_0$, with the possible exception of $L_0-1$. This follows just from the contribution of a highest monomial to the preceding lift. Hence
$$
 L_0-2\le b,\qquad L_0(L_0-1)/2\le P'(1)\le a.
$$
Choose an exponent of $z^sP$ uniformly with multiplicity, with $s$ the final shift. Write $m=a/b$, $v$ and $t$ for its mean, variance and third central moment. Its range is at most $w=\min(b,\sqrt{2a})$. Therefore
$$
 v\le w^2/4,\qquad v\le wm,\qquad |t|\le wv.
$$
The first inequality follows by using the midpoint of the range as a trial center, and the second by centering at the lower endpoint and using nonnegativity. We also have $t\ge v^2/m-vm$ by $\mathbb E X^3\ge (\mathbb E X^2)^2/\mathbb E X$ for the chosen exponent $X$.

Put $r=v/2+d$, so the adjusted variance of the parent is $br$. The general quartic identity gives
$$
 N/a^2=m^2/12-1/12+R,\qquad
 R=r+t/(3m)-r^2/m^2,\qquad 0\le R\le w^2. \tag{5}
$$
For the lower bound use
$$
 R\ge v/6+v^2/(12m^2)+d(1-v/m^2-1/m^2).
$$
This is nonnegative since $m\ge3$ whenever $d=1$. For the upper bound use $R\le w^2/8+1+w^2/3$ when $b\ge2$. At $b=1$, $v=t=0$ and $R\le1$.

If two different penultimate counts $b<c$ give equal $(a,N)$, then
$$
 \frac{a^2}{12}\left(\frac1{b^2}-\frac1{c^2}\right)\le\min(c^2,2a).
$$
For $c\ge2b$ this forces $a\le32b^2$. For $b<c<2b$ we have $c^2-b^2\ge2b$, so $a^2\le12 b^2c^4/(c^2-b^2)<96b^5$. In either case $a\le32b^{5/2}$ for the **smaller** count, proving the first assertion.

Now take two parents of the same count $b$ and use subscripts for the two sets of data. Equality modulo $a$ of the linear sums implies $b(r_1-r_2)\in a\mathbb Z$ by the linear formula in round 11. From (5),
$$
 (r_1-r_2)\left(1-\frac{r_1+r_2}{m^2}\right)=\frac{t_2-t_1}{3m}.
$$
The parenthesis exceeds $1/2$ since $r_i\le b^2/8+1$ and $m>32b^{3/2}$. Thus $|r_1-r_2|\le b^3/(3m)<m$ by $|t_i|\le b^3/4$. It follows that $r_1=r_2$ and $t_1=t_2$. In particular the exact linear sums agree. The equal $N$ then fixes the quadratic sums. Finally, if the output is $G=L(F)$, then $F=b+uG/z$, so its first four coefficients are fixed. This proves the theorem.

## 5. Consequences against deeper competitors

* Every single-operation history is distinguished by $(H,N)$ from **all** restricted histories. The large-shift theorem proves this for $a>32$, and the [finite check](rigidity.py) handles the rest.
* For a history of two operations with first count $b$ and last count $a>32b^{5/2}$, its triple $(H,D\bmod H,N)$ distinguishes it from **all** restricted histories.

For the second assertion, a deeper competitor must have a parent $P$ of count $b$ and depth at least two. It must share the adjusted variance $r$ in (5), and its parent linear residue must also agree since that residue is $a\bmod b$. For a one-operation parent, $r\ge(b^2-1)/24$. For the deeper parent, let its own parent have degree $l\ge3$, and let the shift used to obtain $P$ be $h$. Then
$$
 b\ge2h+l(l-1)/2,\qquad \deg P\le h+l+2.
$$
Thus the range of exponents of $P$ is at most $b/2+3/2$, using $l-l(l-1)/4\le3/2$ for $l\ge3$. For $b\ge24$ it follows that
$$
 r\le (b/2+3/2)^2/8+1 <(b^2-1)/24.
$$
For smaller $b$ the finite check compares $(b,D\bmod b,N+2db^2)$ for both adjustments $d$. Since its last component equals $2b^2r$, this excludes the remaining deeper parents. The check directly enumerates the exponent lists of all 150 histories through count 32, independently of the coefficient recurrence in Section 3.
