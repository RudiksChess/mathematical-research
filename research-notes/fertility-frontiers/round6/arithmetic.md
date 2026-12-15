# Reading arithmetic from joint attainability

Write $J_k(n)$ for the set of all tortoise counts on $k$-uniform words
with hare count $n$. Throughout $k\ge2$. The [finite bound](finite.md)
and [uniform completion](cofinite.md) together give
$$
 J_k(n)\text{ cofinite}\quad\Longleftrightarrow\quad\Omega(n)\ge k
 \quad(n\ge1).
$$
Indeed $\Omega(n)\ge k$ is equivalent to a factorization into $k$
integers at least two, by grouping prime factors. All other rows are
finite. The same conclusions hold for any intermediate class between
the $k$-uniform words and the words with exactly $k$ occurrences of
their largest letter, since the two proofs work at opposite extremes.

## One specified count suffices

For $n\ge2$ put $t_n=n^{\lceil\log_2 n\rceil+3}$. For every $k\ge2$,
$$
 t_n\in J_k(n)\quad\Longleftrightarrow\quad k\le\Omega(n).
$$
In fact this holds for every $t\ge t_n$ in place of $t_n$.
For the finite side, writing $x=\log_2 n\ge1$ gives
$(1+x)^2/4\le x^2<\log_2 t_n$.

For the cofinite side, $2^k\le n$ and $\sum_i a_i\le n$, since
$x+y\le xy$ for integers at least two. The construction has $d\le n$,
$D\le kn$, $|P|\le2k$ and $a_0\le n$. Thus for $k\ge3$ the threshold
is at most
$$
 (k+2)n+2k^2+5k+2\le 2(k+2)n.
$$
The last inequality follows from $2^k\ge 2k+2$ for $k\ge3$.
This is below $t_n$ since $k\le n$ and $n\ge8$. For $k=2$ the
threshold $a_0+4$ also suffices.

Consequently
$$
 \Omega(n)=1+\sum_{k=2}^{\lfloor\log_2 n\rfloor}
       \mathbf1_{\{t_n\in J_k(n)\}} .
$$
This is an identity about exact membership. It gives no fast
algorithm for deciding membership from scratch. In particular, for
$n=12=2^2\cdot3$, the rows at multiplicities two and three are
cofinite, while those at four and above are finite. For $n=8$ the
same transition occurs despite there being just one distinct prime.

## A family on the equality boundary

For every $k\ge2$ take the $k$-uniform word
$$
 W=4\,(2\,3\,4)^{k-1}\,2\,1^k\,3\,5^k .
$$
Here exponentiation denotes concatenation. The $k$ copies of $4$
force $k$ hare cuts before the last run. The first piece is $4$,
each next piece $234$ contributes $D_H(23)=5$, and $2\,1^k\,3$
is tight. For tortoise the last $4$ forces one cut, then each gap
$23$ contributes $T(23)=2$. Thus
$$
 (H(W),T(W))=(5^{k-1},2^{k-1}).
$$
This attains $v_H(X)-v_T(X)=k-1=\Omega(\lambda_H(X))$ on the prefix
$X$ before $5^k$. No uniform improvement of (6) in the finite note
by even one is possible. It makes no sharpness claim for the size bound.

## Generating functions

For fixed $k$, set $F_k(x,y)=\sum_{n\ge2}\sum_{t\in J_k(n)}x^ny^t$
and $B_k=(1-y)F_k$. Since each row is finite or cofinite,
$B_k\in\mathbb Z[y][[x]]$ and
$$
 B_k(x,1)=\sum_{n\ge2} \mathbf1_{\{\Omega(n)\ge k\}} x^n .
$$
The specialization must come after multiplication. Consecutive
differences $B_k(x,1)-B_{k+1}(x,1)$ isolate exactly $k$ prime
factors. The sum over $k\ge2$ is coefficientwise finite after
specialization and has coefficients $\Omega(n)-1$ for $n\ge2$.

The [prime-rows argument](../../../publications/prime-rows/main.tex)
extends to each fixed $k$. We give the details for both fields.

* Over the rationals, no nonzero polynomial-coefficient linear
  differential operator in $x$ annihilates $F_k$. Otherwise it also
  annihilates $B_k$. Remove common powers of $1-y$ from its coefficients
  and specialize at one. Comparing coefficients yields a nontrivial
  eventual recurrence $\sum_{i=0}^d P_i(n)c_{n+i}=0$ for
  $c_n=\mathbf1_{\{\Omega(n)\ge k\}}$, $P_d\ne0$. Indeed monomials
  $x^i\partial_x^j$ at a fixed shift $j-i$ contribute falling
  factorials of distinct degrees. Arbitrarily far out one has
  arbitrarily long runs of ones. For a prescribed length $L$, choose
  distinct primes $p_i$ and solve $N+i\equiv0\pmod{p_i^k}$ for
  $1\le i\le L$ by the Chinese remainder theorem. It follows that
  $\sum_i P_i$ vanishes identically. Hence $1-c_n$ satisfies the same
  recurrence. Beyond the roots of $P_d$, any $d$ consecutive zeros
  force all later terms to vanish, also immediate for $d=0$.
  This contradicts the infinitely many primes. In particular $F_k$
  is not D-finite.
* Over a finite field of order $q$, algebraicity would likewise
  yield a nonzero polynomial relation for $B_k(x,1)$ after clearing
  denominators and removing common powers of $1-y$ from the coefficients
  of a relation for $B_k$. By [Christol's theorem, as stated by
  Bridy](https://arxiv.org/abs/1604.08241), a finite automaton would
  recognize canonical base-$q$ representations of $n\ge2$ with
  $\Omega(n)<k$. One may read most significant digit first by closure
  of regular languages under reversal. Take an accepted
  $N=p^{k-1}$ for a prime $p\nmid q$ so large that two states repeat
  after the first digit. Write its expansion $uvw$ with $u,v$ nonempty
  and $v$ a loop. Appending $v$ permutes residues modulo $N$ because
  $q$ is invertible there. For the order $e$ of this permutation,
  $uv^{1+e}w$ is accepted and represents a strictly larger multiple
  of $N$. That integer has at least $k$ prime factors, a contradiction.
  Thus $F_k$ is transcendental over the rational function field.

At $k=1$ all letters are distinct and both maps coincide. At most
the singleton $\{n\}$ can occur on a row. The classification also
excludes $n=0$, for which $\Omega$ is undefined. The argument uses
one pass of these specific two maps.

## The two smallest rows

For $k\ge2$ the unit row is exactly $\{0,1\}$. The upper bound is
the empty-product assertion in (7) of the finite note. A constant
run of length $k$ gives one. Take $k+1$ constant runs of length $k$
on strictly decreasing distinct labels, then append $k$ copies of
a fresh maximum. Each run boundary in the prefix forces a cut for
both maps. The hare count is one and the tortoise count zero.

The zero row is cofinite. For any nonempty $k$-uniform $U$ and a
fresh maximum $v$, the word $v U v^{k-1}$ has hare count zero by
separation and tortoise count $T(U)$ by (4). Thus the zero row is
exactly the individual tortoise spectrum on $k$-uniform words, which
contains a tail already by taking $n=2^k$ in the joint construction.
