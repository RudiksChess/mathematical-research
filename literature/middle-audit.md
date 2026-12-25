# Referee checks for the fixed endpoint classification

Research notes for Rudik Rompich, developed with OpenAI Codex. These are internal checks. The general mathematical arguments remain subject to independent review.

## Finite checks

Run the following with assertions enabled beside [classification.py](classification.py).

    python3 -B endpoint_attack.py | diff -u endpoint_attack.txt -
    python3 -B completion_attack.py | diff -u completion_attack.txt -

The [forward test](endpoint_attack.py) computes all three fibers directly by pushing and popping, then computes nonempty cut records by recursing on the first cut. It tests both contributions at a separated maximum, including the extra middle contribution, list divisibility, the cost inequality, and the stronger constants of [the binomial envelope](middle-envelope.md). Its [transcript](endpoint_attack.txt) includes all rank words of multiplicity at most three through length seven, up to four labels through length nine, and a separate pass over all four-label 3-uniform inputs.

The [completion test](completion_attack.py) reuses the builder and its product predictions in classification.py. It replaces its counting functions by independent interval tables with slot sums, then computes **every** nonempty coefficient by a last-cut recurrence. This second test shares the mathematical inverse identities. It checks uniformity, endpoint and middle counts, and agreement of both full endpoint vectors within each parameter family. Its [transcript](completion_attack.txt) has 143 words in 11 families with list lengths zero through three, budget slack zero and one, and endpoint degrees up to 188. The chosen lists need only be admissible. In particular $J_1(32144,32144)$ gives the pair $(57,2)$, tested both as an unchanged block and as a modified block. The tests found no discrepancy.

## An additional prediction for every word

Here is a candidate strengthening of the envelope near the top degree. Use the notation $L,D,B_h,D_h,g,r,v$ from [the envelope](middle-envelope.md). For **every** eligible word $V$ with $N>h/2$, and $i=o(N)$,
$$
 [z^{L-1-i}] C_2(V;z)=\binom{D}{i}\bigl(1+O_h(i/N)\bigr).
$$
This applies to nonmaximizing families as well.

For a polynomial associated with a word $X$ put $\widehat C(X)=t^{|X|-1}C_2(X;1/t)$, $w=1+t$, $F=1+D_h t$, $E=2h+6$, and $k(X)=|X|-1-v(X)$. The induction of the envelope gives the refinement
$$
 w^{\max(0,k(X)-E g(X))} \preceq \widehat C(X)
      \preceq w^{r(X)}F^{g(X)}.
$$
Here are the details. Reversal turns multiplication with a forced cut into ordinary multiplication. The parameters $k,r,g$ add, and constant words give equality. All reversed polynomials have constant coefficient one.

* A fresh run of length $a$ with $v(U)\ge a$ adds $2a$ to $k,r$ and $a-1$ to $g$. The upper multiplier is at most $w^{a+b}$ by (4) of the envelope, $b=\min(a,2)$. The summand using all $a$ maxima in the last piece gives $w^{b+1}\widehat C(U)$ truncated above degree $|U|+a-1$. This retains the entire claimed lower bound, since $2a-E(a-1)\le b+1$ and $k(U)+b+1\le |U|+a-1$. For a short fresh run the word has length at most $E$, $g\ge1$ and $r=|X|-1$. The lower estimate reduces to one, and each positive degree is bounded by $B_h$, so $w^r(1+B_h t)$ suffices above.
* At a separated maximum the split contributes $\widehat C(Y)\widehat C(Bx^a)$. If $v(B)\ge a$, apply the full fresh estimates to the factor with $B$, using its inductive bounds directly. Indeed $k,r$ add with extra $2a$, and $g$ with extra $a-1$. If $v(B)<a$, then $k(X)=k(Y)+|B|+a-1$, $r(X)\ge r(Y)+|B|+a-1$, and $g(X)\ge g(Y)+1$. The increase in $k$ is bounded by $E$. As above the short factor is between one and $w^{|B|+a-1}(1+B_h t)$.
* The extra crossing for $a=2$ contributes $t^{|B|+2}M(B)\widehat Z(Y)$, reversing $Z$ at degree $|Y|-1$. We have $\widehat Z(Y)\preceq w^{r(Y)+1}F^{g(Y)}$. For $Y=x$ this is immediate. For $Y=Ux$ with $v(U)\ge1$ use the truncated product $w^3\widehat C(U)$ and induction. Otherwise use the same bounded-length estimate as for a short fresh run, since $Z(Y)$ is monic and a summand of $C_2(Uxx)$. In the full gap case, $M(B)t^{|B|-1}\preceq\widehat C(B)$ and $t^3 w^{r(Y)+1+r(B)}\preceq t w^{r(X)}$. Thus one extra factor $1+t$ covers both terms, using the increase of one in $g$. In the short gap case $M(B)\le B_h$ and $t^{|B|+2}w^{r(Y)+1}\preceq t w^{r(X)}$ when the crossing is nonzero. Together with the split this costs $1+2B_h t=F$. This completes the induction.

At the final triple $V=Axxx$ the lower bound uses $k(V)=L-1$ and $g(V)=2\Omega(h)$. For the upper bound use $w^5\widehat C(A)$ and $r(A)+5\le D$. Hence the reversed coefficient of index $i$ lies between
$$
 \binom{\max(0,L-1-2E\Omega(h))}{i}
 \qquad\text{and}\qquad
 \sum_{j=0}^{2\Omega(h)-2}
 \binom{2\Omega(h)-2}{j}D_h^j\binom{D}{i-j}.
$$
Dividing by $\binom Di$ proves the assertion by cancellation of finitely many factors. At index zero both sides agree exactly. At any fixed positive fraction of the degree bounded away from one in reversed order, the same argument gives two-sided comparison up to fixed factors.


## A failed simplification

The finite [forward scan](endpoint_attack.txt) even passes the preceding reversed bounds with $E=1$ and $F=1+4t$ on 229,331 coefficient positions. The smaller upper multiplier fails in the induction on auxiliary words. Consider
$$
 X=(10,5,4,6,3,7,2,8,1,9,9,1,9,10,10).
$$
The gap inside the outer maximum has hare order one and zero middle fertility, so it adds no active entry. We have $T(X)=1$, $v(X)=1$, $\lambda(X)=137$, $d(X)=0$, $g(X)=1$ and $r(X)=13$. At reversed index eleven,
$$
 [t^{11}]\widehat C(X)=1449>\binom{13}{11}+4\binom{13}{10}=1222.
$$
The [interval calculation](completion_attack.py) checks these coefficients as a negative control. This rules out replacing $D_h$ by four in the auxiliary inequality. It leaves the endpoint-dependent bound and the classification intact.
