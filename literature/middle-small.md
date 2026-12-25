# Exact middle spectra at $(1,6)$ and $(1,9)$

Companion research draft for Rudik Rompich, developed by OpenAI Codex. The exclusion proof uses an explicitly bounded finite calculation. A [two-coefficient induction](middle-elementary.md) gives the same exclusions by hand. Independent review remains open. We use the stack rules and elementary cut identities of [the interval note](middle-power.md). Here $C_m$ is its nonempty cut polynomial, $u=1+z$, $G=3+3z+z^2$ and $D=2+z$.

**Theorem.** Let $\mathcal S(h)$ consist of all middle counts $M$ for 3-uniform words of arbitrary alphabet size with $T=1,H=h$. Then
$$
 \mathcal S(6)=\{0,2,6,8\}\cup\{10,11,12,\ldots\},\qquad
 \mathcal S(9)=\{0,3,5\}\cup\{7,8,9,\ldots\}.
$$
Moreover $\mathcal S(1)=\{1\}$, $\mathcal S(4)=\mathcal S(8)=\{0\}$ and $\mathcal S(h)=\varnothing$ for $h=2,3,5,7$. The least positive $h$ with $\mathcal S(h)$ infinite is $6$. For every $K\ge18$ of either parity, a single family on $K$ letters realizes all allowed values through $2K-22$ for $h=6$. For $h=9$ the same holds through $K-8$. In each family even the complete endpoint cut polynomials coincide.

## 1. Constructing the witnesses

Recall $J_1(A,B)=ABx$ on descending disjoint alphabets with fresh largest $x$. Its polynomials are $u^2 C_m(A)C_m(B)$. For $Q(A)=xAx$ one has $C_1(Q(A))=u^2 C_1(A)$ and
$$
 C_m(Q(A))=u^2 C_m(A)-F_m(A)\quad(m=2,3).
$$
Write $Y=2122$, $Z=212$, $I=22112$. Direct cuts give
$$
 \begin{array}{c|ccc}
 &C_1&C_2&C_3\\\hline
 Y&u^3&u^3&zG\\
 Z&u^2&zD&zD\\
 I&u^4&zuG&zuG
 \end{array}
$$
For $I$ the middle and hare cuts must separate $22|112$, with polynomials $u$ and $G$. For tortoise the two repeated maxima after the initial $2$ give a product with the intervening gaps empty and $11$, respectively, as in §2 below.

Let $U_a$ be a word of any length $a\ge1$ with $C_m(U_a)=u^{a-1}$ for all capacities. Start from a singleton for odd $a$ and an equal pair for even $a$, adding two labels at a time by single joins with singleton children. This uses at most one double and no triple.

Our intermediate words $P_0$ will have $C_1(P_0)=u^{|P_0|-1}$, $r$ private triple labels, with $r=1$ at $h=6$ and $r=2$ at $h=9$, and
$$
 C_3(P_0)=z^2G^rD^{2-r}u^{|P_0|-5-r},\qquad
 C_2(P_0)=m z+O(z^2).                                      \tag{1}
$$
The target $m=0$ is allowed.

### The $h=6$ family

For $m=0,2$ take $J_1(Q(Y),Z)$ and $J_1(Y,Z)$ respectively.

For even $m\ge6$ let $a=m/2-2$ and put $W=U_a c x y x x$ with distinct fresh labels $c,y$ below $U_a$ and $x$ above it. Then $C_1(W)=u^{|W|-1}$ by the forced join $U_a c x$ and the repeated maxima. At capacity two the third input $x$ emits the first output $x$ and the gap afterward must have output $y$. Thus $M(W)$ equals the three-slot count of $U_ac$, which is $3+(a-1)=a+2$. At capacity three the cut $U_a c x|yxx$ is forced by separated maxima, giving $C_3(W)=zu^{a+1}G$. Take $P_0=J_1(W,Z)$.

For odd $m\ge11$ put $l=(m-11)/2$. Concatenate $Z$ with $U_{l+1}$ on disjoint lower labels to make $A$. Thus
$$
 C_1(A)=zu^{l+2},\qquad C_2(A)=C_3(A)=z^2D u^l.
$$
Take $X=Axyxx$ with fresh $y<x$ and $x$ above all labels of $A$. As before, $C_1(X)=u^{|X|-1}$ and $C_3(X)=z^2G D u^{l+2}$. At capacity two the cuts separating the first $x$ from the last two contribute $zC_2(Ax)G$, of order two. Cuts leaving all three maxima together in one piece contribute the three-slot transform $[u^3C_2(A)/z^2]_{\ge0}$, where brackets discard negative powers. Hence
$$
 C_2(X)=D u^{l+3}+O(z^2)=2+(2l+7)z+O(z^2).
$$
Take $P_0=Q(X)$. Formula (1) follows since the new linear coefficient is $2l+11$.

### The $h=9$ family

For $m=0,3,8$ take respectively
$$
 J_1(Q(Y),Q(Y)),\qquad J_1(I,Y),\qquad J_1(Q(J_1(Y,11)),Y).
$$
In the third expression $C_2(J_1(Y,11))=u^6$, so the next $Q$ gives $u^8-1$. For odd $m\ge5$ take $j=1,n=m-4$, and for even $m\ge10$ take $j=2,n=m-7$. Use
$$
 P_0=J_1(Q(B_{n,j}),B_{1,2-j})
$$
from §2 of the interval note. Here $B_{n,j}$ consists of $(n+1)/2$ leaves under single joins, $j$ leaves equal to $Y$ and the others singletons. Thus $C_2(B_{n,j})=u^{n-1+3j}$ and $C_3(B_{n,j})=u^{n-1}(zG)^j$. This verifies (1).

### Common alphabet and endpoint records

Fix $K\ge18$ and put $L=K-8-r$. Each seed has at most three doubles and at most $L$ singletons in the stated ranges. Indeed at $h=6$ the even construction uses at most $a+4=m/2+2$ singletons and the odd construction uses at most $l+3$. At $h=9$ the general construction uses $n+2\le m-2$. The five exceptional seeds together require at most four singleton labels per seed.

Raise the number of singletons to $L$. If the shortfall is odd, first single-join with an equal pair, adding one singleton and one double. Single joins with singletons add two singleton labels apiece. Then repeat $Q$ until there are exactly seven doubles. These operations preserve (1), since all middle and hare constants vanish. The final word $P$ has length $L+14+3r$.

Use the completion in §3 of the interval note with seven doubles. In detail, let the double labels be $a_1<\cdots<a_7=x$. The last two exceed every singleton, since we added at least two outer copies of $Q$. Take two permutations of type $B_{n,0}$, each using all singleton labels once. In the second include also the smallest two double labels if $L$ is odd and only the smallest if $L$ is even. In the first include all remaining doubles except $x$. Both lengths are odd and the first permutation ends above all labels of the second. Concatenate the two and append $x$, obtaining a tight word $R$. In $PR$, a positive crossing piece would have to end at the last $x$ of $R$. This is impossible at capacities two and three because the last maximum is separated from the earlier one. At capacity one, the split at the last input maximum would require the two permutations concatenated to have positive count, but they end below their maximum. The boundary is forced.

Appending three copies of a fresh maximum to $PR$ gives a 3-uniform word on $L+7+r+1=K$ letters. Its counts are $T=1,M=m,H=3^r2^{2-r}$ by the triple-join rule and (1). The full endpoint records agree because the endpoint polynomials of $P,R$ depend only on $K,r$.

## 2. A prime factor bound and its equality cases

For a nonempty word let $v_F$ and $\lambda_F$ be the order and leading coefficient of its cut polynomial in channel $F=T,M,H$. We recall the project's [prime factor bound](https://github.com/RudiksChess/mathematical-research/blob/98243d08f8810cf117454ef845d8fecd2bc875b8/research-notes/fertility-frontiers/round6/finite.md) and prove the required special case here. For words of multiplicities at most three,
$$
 e(X)=\Omega(\lambda_H(X))+v_T(X)-v_H(X)\ge0,                 \tag{2}
$$
where $\Omega$ counts prime factors with multiplicity.

For fresh largest $x$ and nonempty lower $A$, appending $a$ copies of $x$ reduces $v_H(A)$ by $a$ and $v_T(A)$ by one, stopping at zero. When the old order is at least the indicated decrease, its leading coefficient persists. Indeed, for capacity $m$ the cut transform is
$$
 C_m(Ax^a)=\sum_{i=1}^a E_{a-i}
 \left[z(1+z^{-1})^{1+\min(i,m)}C_m(A)\right]_{\ge0},
 \qquad E_0=1,\quad E_j=zu^{j-1}\ (j>0).
$$
This is the slot argument for (1) in the interval note, with initial polynomial $C_m(A)$ instead of a forced product. The maximal decrease can occur only when all $a$ copies are in the last piece. If $v_H(A)<a$, placing the $v_H(A)+1$ positive parts into $a+1$ slots gives $H(Ax^a)\ge a+1$.

For tortoise, if $Y'$ ends in $x$ and $B'$ is nonempty below $x$, then
$$
 C_1(Y' B'x)=u^2 C_1(Y')C_1(B').
$$
Indeed pieces containing both designated maxima contribute $C_1(Y') T(B')$ by the split at the last input maximum. Other cuts separate at the end of $Y'$ and contribute $z C_1(Y') C_1(B'x)$. The fresh lift gives the identity. A further adjacent maximum multiplies by $u$, since cuts leaving it in the previous last piece preserve the count and cuts separating it contribute a factor $z$.

Now induct on length, with constant words satisfying equality.

1. If the last maximum has a nonempty suffix, the cut after this maximum is forced in every channel. Orders add with an extra one, leading coefficients multiply and $e$ adds.
2. If all maxima are terminal, with nonempty lower part $A$, then $v_H(A)<a$ gives $e>0$. Otherwise $e(Ax^a)=e(A)+a-\min(1,v_T(A))$. Thus equality requires $e(A)=0$, $a=1$ and $v_T(A)\ge1$.
3. Otherwise write $X=Y' B' x^b$ with $Y'$ ending in $x$, $b\in\{1,2\}$, and $B'$ nonempty below $x$. For hare the boundary after $Y'$ is forced. If $v_H(B')\ge b$, the preceding identities give $e(X)=e(Y')+e(B')+b-1$. Equality requires $b=1$, and both children have $e=0$. If $v_H(B')<b$, put $p=H(B'x^b)\ge b+1$. Then $e(X)=e(Y')+\Omega(p)+v_T(B')-1\ge0$. Equality requires $p$ prime, $T(B')>0$ and $e(Y')=0$. The hare leading coefficient is then $\lambda_H(Y')p$.

This proves (2). At equality each recursive factor of $\lambda_H$ divides the original one.

**Small proper cuts.** A positive hare word of length at least two has a positive proper two-piece cut, and at length at least three its proper cuts have total weight at least two. For constant words this is immediate. Otherwise write it as $A x^a$ and split $A$ into $q\le a+1$ positive pieces by the slot rule. If $q\ge2$, cut after the first piece. The others fit into the last part in $\binom{a+1}{q-1}\ge2$ ways. If $q=1$, cut at $A|x^a$. For $|A|\ge2$, induction gives a positive proper cut of $A$, so the preceding $q\ge2$ argument applies with $q=2$. For $|A|=1,a\ge2$, use also $Ax|x^{a-1}$.

Consequently the last case of step 3 with $p\le3$ is very restricted.
* For $b=1$, $H(B')=1$ and $2+[z]C_3(B')=p$. Thus $p=2$ requires a singleton and $p=3$ an equal pair (among two-letter words only an equal pair has count one).
* For $b=2$, $p=3$ forces $B'$ to be a singleton. If $v_H(B')=1$, the equality $3[z]C_3(B')+[z^2]C_3(B')=3$ contradicts (2) since $v_T(B')=0$. At order zero the three-slot count can be $3$ only without a proper positive cut.

## 3. Reducing the small endpoints

Let $T(V)=1$ and $0<H(V)\le9$. If $V$ uses one label, $M=H=1$. Otherwise $V=Bxxx$ with $B$ nonempty below $x$. The tortoise two-slot count of $B$ equals one. Thus $v_T(B)=1$ and $\lambda_T(B)=1$. Write $b_i=[z^i]C_3(B)$. We have $H(V)=4b_0+6b_1+4b_2+b_3$.

* For $v_H(B)=0$ or $1$, the first two nonzero terms give at least $10$. A minimal split into one or two parts can be refined since $|B|\ge3$.
* For $v_H(B)=2$, (2) gives $b_2\ge2$. Then $|B|\ge6$ because its length is a multiple of three and the all-singleton split has weight one. Refine a fixed positive three-piece split. Either some part has length at least three, or two have length at least two. Hence $b_3\ge2$ by the proper-cut bound and $H(V)\ge10$.

Thus $v_H(B)=3$ and $\lambda_H(B)=H(V)$. For $H(V)<6$ only $4$ has at least two prime factors. At $4,6,9$ we have $e(B)=0$.

**Power-of-two observation.** If $\lambda_H(X)$ is a power of two, including one, and $e(X)\le1$, then $C_2(X)=C_3(X)$. Induct on length using §2. A forced concatenation preserves the claim. For a fresh terminal run with $v_H(A)\ge a$, the inequality permits only $a\le2$ and $e(A)\le1$, so both transforms coincide. With $v_H(A)<a$, the count is a power of two at least $a+1$ with at most one prime factor. This forces $a=1$, $H(Ax)=2$ and $A$ a singleton by the proper-cut bound.

In step 3, when $v_H(B')\ge b$, both children have power-of-two leading coefficients and $e\le1$. For $b=1$ the boundary $Y'|B'x$ is forced also at capacity two, since a crossing piece would have a repeated maximum with final run of length one. For $b=2$ any positive crossing piece would have to use all three maxima, forcing the gap $B'$ to be a positive middle output. But $M(B')=H(B')=0$ by induction, so again the boundary is forced. Both suffix transforms agree.

When $v_H(B')<b$, the identity $e(X)=e(Y')+\Omega(p)+v_T(B')-1$ permits only $p=2,4$, both with $e(Y')\le1$. The first requires $b=1$ and a singleton gap. For $p=4$ one has $v_T(B')=0$. If $b=2$ and $v_H(B')=1$, (2) forces $[z]C_3(B')\ge2$, making the three-slot count at least six. If $b=2$ and $H(B')>0$, the three-slot count is three for a singleton and at least six otherwise. Hence $b=1$ also at $p=4$. Then $2H(B')+[z]C_3(B')=4$ forces $H(B')=1$ by the proper-cut bound. This gives $e(B')=0$, so the induction applies to both children. This proves the observation.

For $H(V)=4$ or $8$ we have $e(B)=0$ or $1$ respectively, so $v_M(B)=3$ and $M(V)=0$. The words $212121333$ and $311132322444$ attain these cases by direct recursion. The prime factor bound rules out $2,3,5,7$, and $1$ requires a single label. This proves minimality of $6$.

## 4. A bounded calculation for $H=6,9$

Retain only $e=0$ and $\lambda_H=2^f3^{j-f}$ with $0\le f\le1$ and $f\le j\le2$. Put
$$
 t=v_T,\qquad d=v_H-v_M,\qquad v=v_M=t+j-d,\qquad R=z^{-v}C_2.
$$
Each state consists of $(f,j,t,d,R)$. The following transitions **overestimate** possible states by ignoring restrictions on alphabet overlaps and ordering. Every actual equality case is included. Products of normalized polynomials are ordinary products. The index $f$ adds under combination, increases by one at a new prime $2$ and is otherwise unchanged. Discard states violating the stated bounds on $f,j$.

* A constant of length $i=1,2,3$ has $f=j=t=d=0$ and $R=u^{i-1}$. The extra seed $2122$ gives $(0,1,0,1,u^3)$.
* A forced concatenation adds $j,d$, adds $t$ with an extra one, and multiplies the two $R$.
* A fresh lift with $t\ge1$ decreases $t$ by one and keeps $j$. The operation on $R$ is
$$
 L_v(R)=\begin{cases}u^2R&v\ge1,\\ (u^2R-R(0))/z&v=0.\end{cases}
$$
It decreases $d$ by $\mathbf1_{v=0}$.
* For $Y' B' x$ with $v_H(B')\ge1$, add the two $t$ and the two $j$. Use the sum of $d$ minus $\mathbf1_{v_M(B')=0}$ and the product $R_{Y'} L_{v_M(B')}(R_{B'})$. For $p=2,3$ with $b=1$ instead, $C_2(B'x)$ equals $D,G$ respectively. Increase $j_{Y'}$ by one, keep $t_{Y'},d_{Y'}$ and multiply $R_{Y'}$ by this polynomial.
* For $p=3,b=2$ the word has the form $A x y x x$ with $y<x$. Empty $A$ gives the extra seed. Otherwise $Y'=Ax$ falls under step 2 of §2, so $t_A\ge1$. Starting with the state of $A$, increase $j$ by one, decrease $t$ by one and increase $d$ by $\min(v,2)$. Use
$$
 R_{\rm new}=\operatorname{drop}_{\max(0,2-v)}(u^3R)
    +z^{1+\mathbf1_{v\ge2}}G L_v(R),                 \tag{3}
$$
where dropping $r$ coefficients means shifting down by $r$ and discarding negative degrees.

To verify (3), cuts separating the first $x$ from the terminal pair contribute $zC_2(Ax)G$. A cut piece containing the first $x$ and a later one must include both later copies and end the word. Its final gap $y$ has count one, so the other cuts contribute the three-slot part of the formula for appending $xx$ to $A$, namely $[u^3 C_2(A)/z^2]_{\ge0}$. The first summand in (3) has positive constant since $u^3$ has positive coefficients through degree two. This gives the stated orders.

The transitions give $0\le d\le2j$. Store $t$ capped at four, and when decrementing the capped value allow either three or four. This retains every case since $t\ge4$ always gives $v\ge2$. Store the first $\max(1,4-2j+d)$ coefficients of $R$, capping each at eleven. The formulas use nonnegative sums, products and drops of coefficients, so capping commutes with all required calculations. An ordinary product asks for at most the available number on each side because $d\le2j$. A one-place drop decreases the required size by one, and in (3) the size decreases by $2-\min(v,2)$, enough for both terms. When the minimum size one is in effect, no additional coefficient is needed.

The [finite program](small.py) starts at the seeds and repeats all transitions until the set is unchanged. It tests explicit witnesses by inverse recursion as well. The [transcript](small.txt) reports a stable set of 533 states. For the prefix $B$ take $j=2,t=1$. Here $M(V)=[z^2]\,(1+3z+3z^2)C_2(B)$, so $d$ determines how many normalized coefficients are needed.

| $d$ | Allowed $\min(11,M(V))$ for $h=6$ | For $h=9$ |
|---|---|---|
| 0 | 0 | 0 |
| 1 | 2, 6, 8, 10, 11 | 3, 5, 7, 8, 9, 10, 11 |
| 2 | 11 | 9, 11 |
| 3 | none | 11 |

This excludes every missing value in the theorem. Run **python3 -B small.py | diff -u small.txt -** beside the interval note's program. $\square$
