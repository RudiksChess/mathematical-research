# Polynomial rows when only the top reverses

Use the [letter-dependent operators](../round7/mixed.md) with **TH** at a fixed largest letter $m$ and **TT** everywhere below. In other words, the first operator splits at the last maximum and the second does the same except at $m$, where it splits at the first. There are arbitrarily many available labels below $m$ and one may omit labels. Write $F,G$ for the two preimage counts.

Prescribe $k\ge2$ copies of $m$. For each used lower letter independently allow any multiplicity from a fixed set $S\subseteq\mathbb N_{>0}$ containing at least one number $\ge2$. Write $g=\gcd S$, $K_*=\sup S$ (possibly infinite). Fix $n\ge1$ and consider
$$
 \mathcal R_n=\{G(W):F(W)=n,\ G(W)>0\},
$$
where the notation denotes the set of positive second counts.

**Theorem.** There is an explicit finite nonempty catalogue $\mathcal Q_n$ of integer polynomials $Q$ with $Q(0)=n$, depending only on $n,K_*$. For every sufficiently large total lower length $L\in g\mathbb N$, the possible positive second counts at this exact length are precisely
$$
 f_Q(L)=\sum_{i=0}^{k-1} [t^i]Q(t)\binom{L+k-1-i}{k-1-i},
 \qquad Q\in\mathcal Q_n. \tag{1}
$$
No other lower lengths are possible outside $g\mathbb N$. If $S=\{K\}$ the formula holds at every $L=Kr$ with $r\ge3n$. In particular it applies to uniform words by taking $K=k$.

Let $J$ be the number of equivalence classes of the catalogue under
$$
 Q\sim Q' \quad\Longleftrightarrow\quad
 Q\equiv (1-t)^{-gc}Q'\pmod{t^k}
 \quad\text{for some }c\in\mathbb Z.
$$
Then
$$
 \#(\mathcal R_n\cap[1,Y])=
 \frac{J}{g}\left(\frac{(k-1)!\,Y}{n}\right)^{1/(k-1)}+O(1). \tag{2}
$$
Thus **every row is infinite of density zero for $k\ge3$**. For $k=2$ the row eventually consists of exactly the residue classes $n+[t]Q\pmod{gn}$. This decides cofiniteness from a finite calculation once $g,K_*$ are known. Even one reversal therefore admits behavior beyond the finite and cofinite alternatives for the [HT top](mixed.md).

## 1. Extracting a finite catalogue

Write $T$ for the lower count, $C_j$ for its weak cut sum into $j+1$ pieces, $P_X=\sum C_j(X)t^j$, $v_X$ for its order and $\lambda_X$ for its leading coefficient. Put $Z=(1-t)^{-1}$. Positivity of $G$ forces $W=Xm^k$ with $X$ below $m$, and then
$$
 F(W)=C_1(X),\qquad G(W)=C_k(X).
$$
The first equality follows by removing repeated terminal maxima for T, the second by splitting at all $k$ maxima for H.

For TT the [cut recurrences](../round7/mixed.md#1-cut-data-and-a-length-inequality) give the strengthened estimate
$$
 q(X)=C_{v_X+1}(X)-\lambda_X\ge |X|.
$$
Indeed $q(\varnothing)=0$. At the forced boundary after a last maximum with nonempty suffix we have $P_{AB}=tP_A P_B/Z$ and $q(AB)=q(A)\lambda_B+q(B)\lambda_A$. If $Y$ ends at a maximum $y$ and $B$ is below it, $P_{YBy}=P_Y P_B$ and $q$ is the preceding weighted sum plus $\lambda_Y\lambda_B$, covering the extra letter. At a fresh maximum $y$ we have $P_{Uy}=Z(P_U-T(U))/t$. The new $q$ is $C_{v_U+1}(U)$ if $v_U>0$ and $C_2(U)\ge C_1(U)$ otherwise. This covers all cases by induction. Consequently $C_1(X)=n$ implies either $v_X=0$ and $|X|\le n-1$, or $v_X=1$ and $\lambda_X=n$.

Define
$$
 Q_X=t^{-v_X}(1-t)^{|X|+1}P_X .
$$
This is an integer polynomial. For nonempty $X$, let $a_r$ count weighted cuts into $r$ nonempty pieces, with weights given by products of $T$. Inserting empty pieces gives $P_X=\sum_r a_r t^{r-1}Z^{r+1}$, since $r$ slots among the $j+1$ may be occupied. Nonzero terms have $r-1\ge v_X$ and $r\le |X|$. For the empty word $Q=1$.

At the two product steps just given, $Q$ multiplies. At a fresh maximum over $v_U>0$ the order drops by one and $Q$ is unchanged. The empty base and constant runs have $Q=1$. Hence the only additional factors needed are
$$
 Q_V,\qquad V=U y,\quad U\ne\varnothing,\quad T(U)>0,\quad y>\max U,
 \qquad p=C_1(U)\ge |V|\ge2.
$$
Here $Q_V(0)=p$. To form $\mathcal Q_n$, take all products of these factors with $\prod p=n$ and each local letter multiplicity in its own $V$ at most $K_*$. Include the empty product at $n=1$. Each factor can be listed on a normalized alphabet with no gaps, since $|V|\le p$. The factorization is finite as well. The catalogue is nonempty because for $p=n\ge2$ we can take $U$ a tight word of length $n-1$ with multiplicities at most two, as in [Section 2](mixed.md#2-two-complementary-tight-words). Its series is $Z^n$.

In a word of admissible multiplicities every subword automatically meets the local bound. Thus for $|X|\ge n$ we have $Q_X\in\mathcal Q_n$ and $P_X=tZ^{|X|+1}Q_X$. Extracting $C_k$ gives (1) in one direction.

## 2. Filling all lengths

Choose a common $K\in S$ at least two and large enough for every multiplicity in the catalogue. Take $K=K_*$ when finite. For a specified product place the corresponding $V_i$ on disjoint descending alphabets. Combine positive blocks by
$$
 [A,B]_{y^K}=A B y^K
$$
where $A$ ends above every letter of $B$ and $y$ is a fresh maximum. The forced boundary raises the order to one, the fresh maximum lowers it to zero, and terminal repetitions multiply $P$ by $Z$ at each step. Hence $Q$ multiplies, and the result ends at its maximum. Denote the combined block by $A$. For the empty product use a single constant run of length $K$.

For each symbol $x$ in $A$ occurring fewer than $K$ times, take a constant block of its missing copies. Starting with a fresh run of length $K$ above $A$, append these blocks successively by the same join with fresh increasing roots. The result $B$ has order zero and $Q_B=1$. The boundary $B|A$ is forced. Thus $X=B A$ has order one, $Q_X$ equal to the requested product, and every multiplicity exactly $K$.

For $s\ge1$ factors let $N=\sum_i |V_i|\le\sum_i p_i\le\prod_i p_i=n$. The last inequality follows by iterating $a+b\le ab$ for $a,b\ge2$. There are at most $N+s-1$ symbols in $A$, of which at most $N$ need completion. Counting the initial run of $B$ and its new roots, there are at most $2N+s\le3n$ symbols overall. For $n=1$ there are two.

For every $d\in S$ with $d\ge2$, replace $X$ by $y^{d-1} X y$ using a new maximum $y<m$. The T product preserves the order and $Q$ and adds $d$ letters. This proves the uniform bound. If $1\in S$, one may also replace $X$ by $a^K X y$ for fresh $\max X<a<y<m$. The forced boundary raises the order by one, and the fresh maximum restores it, preserving $Q$ and adding $K+1$ letters. These are constructions on finite ordered alphabets, which may be relabelled below $m$ at the end.

The available increments have gcd $g$, witnessed by a finite subset. After division by $g$, nonnegative sums of the chosen increments meet every residue modulo any chosen increment. Indeed they form a submonoid of a finite cyclic group and hence the whole group by coprimality. Adding further copies of that increment gives every sufficiently large integer. The initial lengths are multiples of $g$ and the catalogue is finite, so the converse holds simultaneously for every $Q$.

## 3. Counting distinct values

All polynomials $f_Q(gr)$ have degree $d=k-1$ with the same leading coefficient $\alpha=ng^d/d!$. They are eventually strictly increasing. If $f_Q(gr)=f_{Q'}(gs)$ for arbitrarily large indices, then $r-s=O(1)$, by taking the positive $d$th root of both sides. Some integer shift $s=r+c$ therefore recurs infinitely often, giving a polynomial identity. Conversely each identity of this kind gives the same tail up to a shift. In the coefficient expression $[t^d]Z^{gr+1}Q$, shifting $r$ by $c$ multiplies the numerator by $Z^{gc}$. The binomial basis terms in (1) have distinct degrees, so equality of the polynomials is equivalent to the displayed congruence defining $\sim$. The coefficient of $t$ already determines the only possible $c$. Distinct classes have finite intersection and each contributes $(Y/\alpha)^{1/d}+O(1)$ values up to $Y$. This proves (2).

## 4. Two exact rows for uniform words

For $K=k$ we have
$$
 \mathcal R_1=\{1\}\cup
 \left\{\binom{kr+k-1}{k-1}:r\ge2\right\},\qquad
 \mathcal R_2=
 \left\{2\binom{kr+k-1}{k-1}-\binom{kr+k-2}{k-2}:r\ge2\right\}.
$$
Indeed $Q=1$ for $n=1$. For $n=2$ the only factor has length two with distinct increasing letters, giving $Q=2-t$. The case $v_X=0$ requires $|X|\le1$, leaving only the empty word at $n=1$. Order one needs at least two different lower letters. At $r=2$ the respective examples are $2^k 1^k$ and $1\,2^k 1^{k-1}$. For the second the forced cut after $2^k$ gives order one with $Q=2-t$. Apply the $k$-letter extension from Section 2. In particular for $k=2$ the two rows are $\{1,5,7,9,\ldots\}$ and $\{9,13,17,\ldots\}$.

## 5. Distinct lower letters

The remaining nonempty menu $S=\{1\}$ permits arbitrary common or differing signs below $m$, since no lower letter repeats. Use the catalogue with $K_*=1$, recording for each factorization the pair
$$
 (Q,\eta),\qquad \eta=\sum_i(|V_i|+1)\pmod 2.
$$
At every $L\ge 2n$ the exact positive spectrum is (1) restricted to $\eta\equiv L\pmod 2$. Indeed in the decomposition of Section 1 the parity of $|X|+1-v_X$ equals $\eta$ for nonempty $X$. It is zero at a singleton, adds at forced cuts, and is unchanged on adjoining a fresh maximum above positive order. The repeated-maximum product cannot occur. For the converse combine the $s\ge1$ permutation factors with singleton fresh roots as in Section 2 and prepend a larger singleton, giving order one and length $\sum_i|V_i|+s\le2n$. For the empty product start with a descending pair. Extend any of these words by $X\mapsto a X y$ with $\max X<a<y<m$, adding two.

A positive row is therefore nonempty exactly when $n$ is the preimage count of some permutation. In one direction $F(W)=C_1(X)$ is the preimage count of the permutation $X m$. Conversely every positive permutation count yields a catalogue factorization by Section 1 and hence infinitely many targets. Formula (2) holds with $g$ replaced by $2$ and the equivalence test applied to $Z^\eta Q$, since $L=2r+\eta$. For $k=2$ the eventual residues are $n(1+\eta)+[t]Q\pmod{2n}$.

[The script](profile.py) tests the catalogue, realizations and small uniform rows by inverse cuts. Run `python3 -B profile.py` here for the [recorded output](profile.txt).
