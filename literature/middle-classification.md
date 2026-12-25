# A finite test for every fixed hare endpoint

Further research draft for Rudik Rompich, developed by OpenAI Codex. Independent verification and novelty review remain open. We use the notation, bounded-length estimate (2), weighted estimate (4) and block constructions of [the growth note](middle-growth.md), together with the exact order recursion in §2 of [the small endpoint note](middle-small.md). The finite-state proof of the small spectra is unnecessary here.

Fix $h>1$. Let $A_h(K)$ be the maximum number of distinct middle counts achieved on $K$ labels by 3-uniform words with $T=1$, $H=h$ and common complete endpoint cut polynomials. If there are no words, set $A_h(K)=0$. Write $\mathcal S(h)$ for the union of all middle counts with these endpoint counts, over all alphabet sizes.

The forward block decomposition at repeated maxima is [Khan, Theorem 7.5](https://arxiv.org/pdf/2609.05681#page=10). The inverse counts here also track empty slots and cuts crossing a repeated maximum. See the [classification audit](../research-notes/simultaneous/audit.md) and [literature comparison](middle-priority.md).

## The test

For each divisor $p\ge3$ of $h$, consider every nonempty gap word $B$ with multiplicities at most three and length at most $2p+3$, relabeled by ranks. Include the pair $(p,t)$ in a list if, with $x$ a fresh largest letter,
$$
 v_H(B)<2,\qquad H(Bxx)=p,\qquad M(B)>0,\qquad
 \lambda_T(B)=1,\qquad t=v_T(B).
$$
For composite $h$ let $c(h)$ be the largest length $c$ of a list of such pairs, repetitions allowed, subject to
$$
 \prod_{i=1}^c p_i\mid h,\qquad
 \sum_{i=1}^c(\Omega(p_i)+t_i-1)\le\Omega(h)-2.                  \tag{1}
$$
The empty list qualifies. Equivalently, with $q=\Omega(h/\prod_i p_i)$ the inequality is $\sum_i t_i\le c+q-2$. This is a finite test, since $p_i\ge3$.

**Theorem.** For prime $h$, eventually $A_h(K)=0$. For composite $h$ the following hold.

* If $c(h)=0$, all sufficiently long words with these endpoint counts have $M=0$, and $A_h(K)=1$ for all large $K$.
* If $c(h)>0$, then as $K\to\infty$ through all integers,
$$
 A_h(K)=K^{2c(h)-1+o(1)}.
$$
Every word with these endpoint counts satisfies $M\ll_h K^{2c(h)-1}$ for sufficiently large $K$.

In particular $\mathcal S(h)$ is infinite precisely when $h$ is composite and $c(h)>0$. No common endpoint polynomial is required for the upper bound. For $h=3^r$ or $2\cdot3^r$ with $r\ge2$, the singleton gap gives $(3,0)$, and $c(h)=r$ by size. At $h=6$ the same argument gives $c=1$.

## 1. Counting the relevant separated maxima

For a nonempty word $X$ write $v=v_H$, $\lambda=\lambda_H$ and $e=\Omega(\lambda)+v_T-v$. Keep $g=\Omega(\lambda)+e$. We follow the upper-bound induction of the growth note on words with $\lambda\mid h$ and $\lambda_T=1$. During this induction collect a list $\mathcal L(X)$ as follows.

* Constants have empty list. At a forced split just after the last maximum, take the union of both lists, retaining multiplicities.
* At a fresh terminal run $X=U x^a$ with nonempty $U$ below $x$, inherit the list of $U$ if $v(U)\ge a$, and take the empty list otherwise. In the former case $\lambda_T(U)=1$, since $v_T(U)=0$ would give at least two preimages of $X$, and otherwise the tortoise leading coefficient persists.
* At $X=Y B x^b$ with $Y$ ending in the maximum $x$, $B$ nonempty below $x$ and $b=1,2$, keep the list of $Y$. Both $Y$ and $B$ have $\lambda_T=1$ by the repeated maximum identity. For $v(B)\ge b$ add the list of $B$. For $v(B)<b$ put $p=H(Bx^b)$. Add just the pair $(p,v_T(B))$ if $b=2$ and $M(B)>0$. Otherwise add nothing further.

All inherited children have $\lambda$ dividing the parent leading coefficient. Each new pair passes the test by (2) of the growth note, since $|B|\le2p+3$ and $p\ge3$. The product of all listed factors divides $\lambda(X)$ by induction. The cost in (1) is at most $e(X)$, since $e$ adds at forced splits, does not decrease at inherited lifts, and in the last case equals
$$
 e(Y)+e(B)+b-1\quad(v(B)\ge b),\qquad
 e(Y)+\Omega(p)+v_T(B)-1\quad(v(B)<b).
$$
In particular even when we add no pair the extra cost is nonnegative.

Set $a(X)=|\mathcal L(X)|$. The upper bound (4) of the growth note sharpens to
$$
 C_2(X;1/n)\le D_h^{g(X)}(1+1/n)^{3|X|}n^{2a(X)-v(X)}.          \tag{2}
$$
Here are all changes to that induction. Replace $w(\lambda(X))$ by $2a(X)$. It still adds at forced concatenations, persists at fresh full decreases and is zero at a fresh short decrease, where the finite bound suffices. In the separated case it adds for $v(B)\ge b$. When $v(B)<b$ it is at least $2a(Y)$, enough for the separated term. For the crossing estimate involving $Z(Y)$ the same substitution works because $Y$ is either a singleton or a fresh single lift, so its list is inherited at a full decrease and empty otherwise. A nonzero crossing with $v(B)<b$ can occur only at $b=2,M(B)>0$. Precisely then $a(X)=a(Y)+1$, providing the two extra powers of $n$ needed for $M(B)Z(Y)$. The bounds using $D_h$ are unchanged. This proves (2).

For $V=Xxxx$ on $K$ labels, $T(V)=1$ gives $v_T(X)=1,\lambda_T(X)=1$ and $H(V)=h$ gives $v(X)=3,\lambda(X)=h$ for $3K-3>2h+3$. Thus $e(X)=\Omega(h)-2\ge0$, impossible for prime $h$. Otherwise $a(X)\le c(h)$. Taking $n=3K$ and using the three-slot bound yields
$$
 M(V)\le 3n^2 C_2(X;1/n)\ll_h n^{2c(h)-1}.
$$
At $c(h)=0$ this forces integer $M(V)=0$ for all large $K$.

## 2. Realizing the list

Fix a maximizing list and choose one witness $B_i$ per entry. Factor the remaining quotient as a product of $q$ primes, including repetitions. For each such prime $p'$ take a word
$$
 Z_{p'}=Q(U_{p'-1})
$$
from the growth note. Its tortoise count is one and its middle and hare polynomials have order one and leading coefficient $p'$, because both equal $u^{p'}-1$ with $u=1+z$.

For a fixed witness $B$ with data $(p,t)$ and a varying positive odd integer $a$, put
$$
 W_a(B)=U_a\,s\,x\,B\,x x
$$
where $s$ is a fresh singleton below the permutation $U_a$, $x$ is fresh above everything, and $B$ uses disjoint labels below $x$. Write $\beta=M(B)>0$ and $\gamma=M(Bxx)$. The cut polynomials are
$$
 \begin{aligned}
 C_1(W_a)&=u^{a+4}C_1(B),\\
 C_3(W_a)&=z u^{a+1} C_3(Bxx),\\
 C_2(W_a)&=\beta\frac{u^{a+2}-1}{z}+z u^{a+1} C_2(Bxx).
 \end{aligned}
$$
Indeed $U_a s x$ is a single join. The repeated-maximum identity gives the first formula and separated maxima force the hare cut. The middle cuts crossing this boundary must have all three maxima in the last piece and gap output $B$, contributing the first term by the three-slot transform. In particular the three orders are $t,0,1$ respectively in channels $T,M,H$ and the corresponding leading coefficients are $1,\beta(a+2),p$.

If $c>0$, keep one such block unmodified. For each of the other $c-1$ entries use instead
$$
 E_{a,b}(B)=Q(J_1(W_a(B),U_b)),\qquad b\text{ positive odd}.
$$
This leaves both endpoint orders and leading coefficients unchanged, multiplying both endpoint polynomials by $u^{b+3}$. The middle polynomial now has order one with leading coefficient
$$
 P_B(a,b)=\beta\frac{(a+2)(a+2b+7)}2+\gamma.                   \tag{3}
$$
This follows by taking the linear coefficient of $u^{b+3}C_2(W_a)$.

Combine the $c$ variable blocks and $q$ fixed blocks by single joins on descending disjoint alphabets. There are at least two blocks by (1). Let $t_*=\sum_i t_i$ and $l=c+q$. In channels $T,H,M$ the orders are now
$$
 t_*,\quad l,\quad l-\mathbf1_{c>0}.
$$
Their leading coefficients are respectively $1,h$ and the product of the middle leading coefficients above.

Append $t_*$ successive fresh single maxima. Each order decreases by one at each step, since $t_*\le l-2$. The leading coefficients persist. Then use $l-2-t_*$ successive double joins $J_2(\text{current word},\text{singleton})$ with fresh descending singleton children and fresh largest roots. These leave the tortoise count one and decrease the two other orders by one per step, preserving their leading coefficients by the double-join formula. The final orders in channels $T,H,M$ are $0,2,2-\mathbf1_{c>0}$.

## 3. Completion and counting

The number of double labels and the number $r_0$ of private triples are fixed by the chosen witnesses and do not depend on the odd parameters. Fix an odd $d\ge5$ at least three more than this number of doubles. Choose all parameters independently among positive odd integers up to $K/(8(c+1))$. For all large $K$ the singleton count is at most $L=K-d-r_0-1$, since each parameter contributes exactly its value plus a bounded offset to this count. Raise the count to $L$ by single joins with at most one equal pair and then with singletons. Raise the number of doubles to $d$ by $Q$. There are at least two such applications. These operations preserve the three orders and leading coefficients.

The complete endpoint polynomials now agree. Before the append operations they are fixed polynomials times powers of $u$, with only the powers varying. At a fresh single lift with positive input order the multiplier is $u^2/z$. At each double join with a singleton the tortoise multiplier is $u^3$ and the hare multiplier is $u^2(1+z+z^2)/z$ because the input constant vanishes. Subsequent padding multiplies by powers of $u$. Thus the endpoint polynomials are fixed Laurent factors times powers of $u$, with the powers forced by the common length since the nonempty cut degree is always length minus one.

Complete to $K$ labels by the two tight permutations and final triple join of §3 of the interval note. This gives $T=1,H=h$ and common complete endpoint records. The middle count is zero when $c=0$. When $c>0$ it is the prescribed product of leading coefficients, with $2c-1$ independent odd parameters. As in the growth note the number of parameter choices yielding each integer product is $K^{o(1)}$. Indeed each factor divides the product, and for each factor in (3) the positive integer $2(P_B-\gamma)/\beta$ determines $a+2$ up to a divisor choice and then determines $b$. All numbers are polynomially bounded in $K$ at fixed $h$. The elementary divisor bound proves the matching lower exponent. $\square$

Run **python3 -B classification.py | diff -u classification.txt -** for direct checks of the construction, including witnesses where $t_i>0$. The list is finite but can be expensive to enumerate. No complexity bound for evaluating it is asserted.
