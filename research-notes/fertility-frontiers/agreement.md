# A sharp asymptotic for the probability of identical outputs

Proposed proof for review. This note uses the recursive definition of [Defant and Kravitz](https://arxiv.org/abs/1809.09158). The novelty of the result has not been checked comprehensively.

For fixed $k\ge2$, let $P_{n,k}$ denote the probability that hare and tortoise agree on a uniformly chosen arrangement of $k$ copies of each of $n$ letters. Define
$$
 d=\lceil\log_2 k\rceil,\qquad
 a=k(d+1)-2^d,\qquad
 B=\prod_{j=1}^{d-1}\binom{k-1}{2^j-1}.
$$
The empty product is one. We claim
$$
 P_{n,k}\sim \frac{e^{k-1} B(k!)^d}{(2^d-k)!}
 \frac{(kn-a)!}{(kn)!}.
$$
At $k=2$ this reads $P_{n,2}\sim e/\binom{2n}2$. At $k=3$ it gives $72e^2/(3n)^5$ to leading order.

## Exact characterization

In a word call a position a repeat if its letter occurred earlier with no strictly larger letter between those two occurrences. Equivalently its copy is not the first in the maximal contiguous block of letters weakly below its own value. Mark the gap immediately after every repeat.

The maps agree exactly when each marked gap is at the end of the word or followed by an equal or larger letter. Indeed, in a decomposition $A_0 m A_1 m\cdots m A_r$ at all maximal letters, hare puts all $r$ maxima last. Tortoise does so exactly when $A_2,\dots,A_r$ are empty, imposing the stated condition at the maxima. When it does so, agreement is equivalent to agreement within $A_0$ and $A_1$ by length preservation. The condition at all smaller letters is inherited inside the blocks because the maxima act as boundaries. Induct from the empty word.

### Counting common preimages

Write $C(w)$ for the number of inputs giving $w$ under both maps. The same argument gives $C(\epsilon)=1$ and zero unless all copies of the maximum are terminal. If $w=U m^r$ with $U$ below $m$, then
$$
 C(w)=\sum_{A B=U} C(A)C(B).
$$
Indeed, every agreeing input has the form $a m b m^{r-1}$ with the two child words sorting to $A,B$ under both maps. Its first maximum determines the cut uniquely. See [common_check.py](common_check.py).

## Descending insertions

Insert the $k$ copies of each symbol in decreasing symbol order. After $j$ classes, let $t$ count marked gaps and $f=kj+1-t$ count free gaps. Marked gaps cannot be used by smaller symbols. Violations persist through further insertions. Inserting into $g$ distinct free gaps, with a positive number of copies in each, creates $k-g$ marks. The number of distinct extensions is
$$
 \binom fg\binom{k-1}{g-1},\qquad
 f'=f+g,\quad t'=t+k-g,\quad 1\le g\le k.
$$
Every final word has a unique history, obtained by deleting smallest classes. The initial free count is one before any insertions. Maximizing $f$ therefore gives $2^j$ through step $d$, and $F_j=kj+1-t_*$ afterwards, with $t_*=kd+1-2^d$. The only way to reach this maximum at any step is to use the maximum possible number of free gaps at all previous steps, since $f+\min(f,k)$ is strictly increasing.

For $j\ge d$ write $A_{j,r}$ for the number of surviving words with $t=t_*+r$, thus $f=F_j-r$. The maximal-free-gap count is
$$
 A_{n,0}=B\prod_{j=d}^{n-1}\binom{F_j}{k}
 =B\frac{(kn-a)!}{(2^d-k)!(k!)^{n-d}} .
$$
At $j=d$ the product of insertion counts is $B$ by the recurrence. From then on all $k$ inserted copies must occupy distinct gaps for $r=0$, yielding the telescoping product.

## Asymptotics of the excess number of marks

Let $u_{j,r}=A_{j,r}/A_{j,0}$, taking impossible states as zero. With $F=F_j$ we have
$$
 u_{j+1,r}=
 \sum_{h=0}^{\min(r,k-1)}
 \binom{k-1}h\frac{\binom{F-r+h}{k-h}}{\binom Fk}u_{j,r-h}.
$$
The binomial coefficient is zero for an insufficient or negative upper argument. In particular $u_{j,0}=1$. For fixed $r\ge1$ the coefficient of $u_{j,r}$ is $1-r/j+O_{r,k}(j^{-2})$. The coefficient of $u_{j,r-1}$ is $(k-1)/j+O_{r,k}(j^{-2})$, and all further coefficients are $O_{r,k}(j^{-2})$. Hence by induction
$$
 u_{j,r}\to\frac{(k-1)^r}{r!}.
$$
For detail, if the preceding limit is $v$, subtract $L=(k-1)v/r$ from the recurrence. The difference $e_j=u_{j,r}-L$ obeys $|e_{j+1}|\le(1-r/(2j))|e_j|+o(1/j)$. For every $\epsilon>0$ and sufficiently large $j$, the positive part $(|e_j|-\epsilon)_+$ therefore contracts by the factor $1-r/(2j)$. Their product tends to zero.

To justify summation, choose $J\ge d$ so $F_j\ge2k$ for $j\ge J$. For $r\le F+k$, the diagonal coefficient is at most $1-r/(F+k)$, since for $r\le F$ the probability that a random $k$-subset avoids $r$ objects is at most $1-r/F$ and for $r>F$ the coefficient is zero. For $1\le h<k$ each coefficient is at most $C_k/(F+k)$ for a finite constant $C_k$ independent of $r,j$. Indeed replace $F-r+h$ by $F$, then use
$$
 \frac{\binom F{k-h}}{\binom Fk}
 =\prod_{i=0}^{h-1}\frac{k-i}{F-k+i+1}.
$$
For $r>F+k$ the next state is impossible. Choose $b_0\ge1$ and recursively $b_r=(C_k/r)\sum_{h=1}^{\min(r,k-1)} b_{r-h}$, increasing $b_0$ enough to dominate the finitely supported sequence $u_{J,r}$. These bounds and induction in $j$ give $u_{j,r}\le b_r$ for every $j\ge J$. The generating function
$$
 \sum_{r\ge0} b_r z^r=b_0\exp\left(C_k\sum_{h=1}^{k-1}z^h/h\right)
$$
follows by differentiation. In particular $\sum b_r<\infty$. Dominated convergence gives $\sum_r u_{n,r}\to e^{k-1}$. Dividing $A_{n,0}\sum_r u_{n,r}$ by the multinomial count $(kn)!/(k!)^n$ proves the formula.

As a byproduct, the excess $t-t_*$ conditional on agreement converges in law to a Poisson variable of mean $k-1$.
