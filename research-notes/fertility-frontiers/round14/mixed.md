# A finite threshold with reversals

Take the [letter-dependent operators](../round7/mixed.md). The sign H splits an input at its first maximum and T at its last. Two operators assign one of HH, TT, HT, TH to each letter. Write $F,G$ for their preimage counts. In this note the top letter $m$ has type HT and occurs $k\ge2$ times. Below the top let
$$
 h=\sum_{x:\,HT}(\#x-1)_+,\qquad r=\sum_{x:\,TH}(\#x-1)_+ .
$$
Write $\Omega(n)$ for the number of prime factors with multiplicity.

**Bound.** If $F(W)=n>0$, then
$$
 r+\min(h,\Omega(n))<k
 \quad\Longrightarrow\quad G(W)\le\operatorname{Cat}_{2n-2}.
 \tag{1}
$$
There is no restriction on multiplicities below $m$.

For uniform multiplicity $k$, $r$ is a multiple of $k-1$. Even one reversed letter changes the threshold. The following constructions require an ordered alphabet with arbitrarily many letters below the three specified levels. All signs on those lower labels are arbitrary.

* With $u<z<m$ of types HT, TH, HT, exactly the rows $n\ge2$ are cofinite **if the lower signs agree**. In every case the construction gives all sufficiently large second counts in every row $n\ge2$. The finiteness at $n=1$ uses (1) with no other TH.
* With the three types TH, TH, HT the row at one is cofinite. This supplies the smallest possible first count despite arbitrary uniformity $k$.

These statements concern targets with the prescribed top letters. The lower labels and their number may vary. The constructions use every one of the three indicated letters exactly $k$ times.

## 1. Proof of the bound

For an arbitrary word $X$ count all HT and TH excess occurrences in it by $h(X),r(X)$, including any maximum of $X$. For either score $S$ let $C_i^S$ be its sum over weak cuts into $i+1$ pieces. Write $v_S$ for the first nonzero index and $\lambda_S$ for that coefficient. Use the cut recurrences and [length bound (2)](../round7/mixed.md#1-cut-data-and-a-length-inequality). In particular when $X$ is nonempty and $v_S(X)<a$, the number $p=C_a^S(X)$ is at least two and $|X|\le2p-3$.

The two nonnegative quantities are
$$
 e=\Omega(\lambda_F)+r+v_G-v_F,\qquad
 d=h+r+v_G-v_F .
$$
At equality $e=0$ we have $\lambda_G\le\operatorname{Cat}_{2\lambda_F-2}$. At equality $d=0$ we have $\lambda_G\le\lambda_F$.

Here are the induction details extending [the ordered proof](../round7/mixed.md#2-two-bounds-on-the-difference-of-orders). At common forced boundaries and common TT products, $h,r$ are superadditive and the orders add, with the same extra one for both maps at a forced boundary. The leading coefficients multiply. This suffices by $\Omega(ab)=\Omega(a)+\Omega(b)$ and $\operatorname{Cat}_i\operatorname{Cat}_j\le\operatorname{Cat}_{i+j}$. Constant and empty words are immediate.

For a terminal run $X=U x^a$ with $U$ nonempty below $x$, put $\alpha=a$ for H on the first side and $1$ for T, and use $\beta$ on the second. If $v_F(U)\ge\alpha$, the first leading count is inherited. The increments in both quantities are bounded below by
$$
 (\beta-\alpha)_+ + \alpha-\min(\beta,v_G(U))\ge0.
$$
Indeed the first term is supplied by the TH excess. Equality requires $v_G(U)\ge\beta$, hence inheritance on both sides. Otherwise $v_F(U)<\alpha$ gives $v_F(X)=0$ and $\lambda_F(X)\ge2$. Thus $e>0$, and $d=0$ requires no repeated differing letter, so the rules agree on this word and all its subwords.

It remains to consider a separated maximum $X=Y B x^a$, where $Y$ ends at $x$ and $B$ is nonempty below it. For HT the ordered proof still applies. Its lower estimates for $e,d$ persist since $r$ is superadditive and equality requires all the former equalities. More explicitly if $v_F(B)\ge a$, then $e(X)\ge e(Y)+e(B)+a-1$ with both leading counts products. Otherwise $p=C_a^F(B)\ge2$, $e(X)\ge e(Y)+\Omega(p)+v_G(B)-1$, and equality forces $v_G(B)=0$. The bound $G(B)\le\operatorname{Cat}_{2p-3}$ then suffices. In both cases $d(X)\ge d(Y)+d(B)+a-1+\min(v_F(B),a)$. Equality requires $a=1,v_F(B)=0$, so $C_1^F(B)\ge\lambda_F(B)$ suffices.

For TH the recurrences are instead
$$
 v_F(X)=v_F(Y)+v_F(B),\quad
 \lambda_F(X)=\lambda_F(Y)\lambda_F(B),\quad
 v_G(X)=v_G(Y)+1+(v_G(B)-a)_+ .
$$
Now $r(X)\ge r(Y)+r(B)+a$. Both quantities exceed the sums of their child values by at least $1+a-\min(a,v_G(B))\ge1$. This closes the induction.

If both full counts are positive, $W=Xm^k$ with $X$ below $m$. The constant case is trivial. Otherwise $v_F(X)\le k$ and $v_G(X)\le1$. For $v_F(X)<k$ the length bound gives $|X|+1\le2n-2$ and $G(W)=G(Xm)$. For $v_F(X)=k$ we have $\lambda_F(X)=n$, and the hypothesis in (1) forces $v_G(X)=1$ and equality in at least one invariant on $X$. This proves (1).

## 2. Two complementary tight words

Call a word tight if both weak cut series are $Z^{|X|+1}$, where $Z=(1-t)^{-1}$. A nonempty constant run is tight. The join $[A,B]_y=A B y$ is tight when $A,B$ are tight, the last letter of $A$ exceeds all letters of $B$, and $y$ is above both. This follows by the forced boundary and the fresh-maximum formula. Tight words of any length are available by starting with one or two copies of a minimum and surrounding it repeatedly by two increasing fresh letters.

The two constructions use a tight word $L$ of arbitrary sufficiently large length and a complementary tight word $R$. Here are the details to ensure uniformity even when the lower signs are adversarial.

For $k=2$ take $L$ of the desired length on disjoint labels. Place in $R$ every singleton still needed from $L$ and any additional low tight word $X$ in the construction. In increasing order use the first as a minimum if their number is odd, or begin with a fresh doubled minimum if it is even. Wrap the remaining ordered pairs around this base. Thus all these letters have multiplicity two in total.

For $k\ge3$, reserve high letters $h_1>h_2$ above all material of $L$ and $X$, each requiring one further copy in $R$. For each label in $X$, list its deficit from $k$ as individual singletons. If there is no $X$ the list is empty. Let its length be $D$. Begin $L$ with a fresh run of length $k$ and use successive tight joins with right leaves given by these $D$ singletons and additional constant runs. For every length
$$
 |L|\ge k+2D+k(k+1)
$$
write $|L|-k-2D=(k+1)j+e$ with $0\le e\le k\le j$. Add $j$ fresh right labels. Use $j-e$ as single runs of length $k$ and split each other one into runs of lengths $1,k-1$. The initial run exceeds the right labels. All joining roots are fresh, above those labels, increasing and below $h_2$.

Write $y_1>\cdots>y_s$ for these roots and $(q_1,\ldots,q_{s+2})=(h_1,h_2,y_1,\ldots,y_s)$. With three fresh runs $E_1,E_2,E_3$ of length $k$ below all roots and $E_3$ above $E_2$, form
$$
 R_{s+2}=[E_3,E_2]_{q_{s+2}},\qquad R_{s+1}=[R_{s+2},E_1]_{q_{s+1}},
 \qquad R_i=[R_{i+1},y_i^{k-2}]_{q_i}\quad(i=s,\ldots,1).
$$
The inequalities $q_i>q_{i+1}>y_i$ give tightness. Set $R=R_1$. Each $y_i$ occurs once in $L$ and $k-1$ times in $R$. All remaining fresh labels except $h_1,h_2$ already have their full multiplicities.

## 3. One reversal and a positive first count $n\ge2$

The types at $u<z<m$ are HT, TH, HT. Take a tight $X$ of length $n-1$ below $u$. For $k\ge3$ choose $h_2<h_1<p<u$ above the low labels, and put
$$
 P=[h_1^{k-1},h_2^{k-1}]_p .
$$
Thus $|P|=2k-1$. For $k=2$ use a fresh doubled letter $P$ above both $R$ and $L$ and below $u$. In both cases $P$ ends above $R$.

Write $B$ as a descending concatenation of $k$ tight blocks. For $k\ge3$ they are $u^{k-2},p^{k-1},L$ followed by $k-3$ fresh runs of length $k$ in descending order below all of $L$. For $k=2$ they are a fresh doubled letter above $L$ but below $u$, then $L$. Set
$$
 W=Bz^k P R u X u m^k .
$$
The constructions of $L,R$ ensure uniformity. In the first map $z$ is T, so the $k-1$ forced boundaries of $B$ leave $Bz^k$ of order $k-2$ and leading count one. In the second map $z$ is H, so its count is $C_k^G(B)=|B|+1$, since the series of $B$ is $t^{k-1}Z^{|B|+1}$. On $P R u X u$ the first map requires a boundary after the first $u$ and has leading count $C_1^F(X)=n$. The second map gives count one there. The split after $z^k$ is forced under both rules. Thus the orders before $m^k$ are $k$ and one and the desired counts are
$$
 (F(W),G(W))=(n,|B|+1).
$$
Varying $|L|$ gives every sufficiently large second count.

## 4. Two reversals and first count one

Change $u$ to TH, leaving $z$ TH and $m$ HT. Use the same $P,L,R$ without $X$. Form $C$ as a descending concatenation of $k+1$ tight blocks. For $k\ge3$ these are $u^{k-2},p^{k-1},R$ followed by $k-2$ descending fresh runs of length $k$ below all of $R$. For $k=2$ take a fresh doubled label followed by $R$ and a lower fresh doubled label, in strict descending alphabet order. Set
$$
 W=C z^k P L u^2 m^k.
$$
Now $C z^k$ has first order $k-1$ with leading count one and second count one. The boundary $P|L$ is forced, so $P L u^2$ has first count one and second count $C_2^G(P L)=|P|+|L|+1$. Again the split after $z^k$ is forced, giving
$$
 (F(W),G(W))=(1,|P|+|L|+1).
$$
Thus every sufficiently large value occurs. In particular a single fixed sign policy with two TH levels and two HT levels including the top can realize all positive rows cofinitely if the unused high letters may be omitted and the ordered triples are available.

## Checks

[The script](mixed.py) checks the two invariants and both equality bounds under all four sign pairs. It also checks the two uniform constructions by inverse cuts for various multiplicities and lower policies. Run `python3 -B mixed.py` here. The [output](mixed.txt) records the counts.
