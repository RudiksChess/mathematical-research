# A quantitative exceptional set for the prime diagonal

This proof draft uses both prime constructions. Write $L(p)$ for the
minimum double-occurrence length giving $H=T=p$, with infinity allowed.
For large $X$ put $Z=X^{1/100}$. Uniformly for $16\le Y\le Z^{1/4}$,
put $u=\log X/\log Y$. We claim
$$
 \#\{p\le X:p\text{ prime},\ L(p)>3p/Y\}
 \ll \frac{X}{\log X}\frac{(1+\log u)^2}{u}. \tag{1}
$$
Thus, for example, all but $O(X(\log\log X)^2/(\log X)^2)$ primes
up to $X$ occur on the diagonal. Taking $Y=\exp(\sqrt{\log X})$
shows that almost every prime has a witness of length at most
$3p\exp(-\sqrt{\log p})$. The implied constants are not optimized.

## A sufficient pair of divisors

Restrict to $\sqrt X\le p\le X$. Suppose there are primes $h,\ell$
such that
$$
 Y\le h,\quad 2h<\ell\le Z,\quad h\equiv\ell\pmod4,\quad
 h\mid2p-1,\quad \ell\mid4p-1.
$$
Use [the odd seed](density-one.md) for the class 1 modulo 4 and
[the even seed](unified.md) with $a=2$ for the class 3 modulo 4.
Here odd and even refer to the length of $P$. Both give
$d=(\ell+1)/2$, $s=(p-((d+1)^2-2))/\ell$ with the required parity,
and $D_H(V)=2hs+O(Z^2)$. The constant is absolute by their displayed
formulas. In particular $s\gg X^{1/2}/Z$. The adjustment is integral
by the divisor conditions, and
$$
 2hc=p-D_H(V)=(\ell-2h)s+O(Z^2)\ge s-O(Z^2).
$$
Consequently the constraints on $s$ and $c\ge2$ hold uniformly for
large $X$. Since $s\le p/\ell$ and $c\le p/(2h)$, the completed
length is at most
$$
 2(d+s+c)+8\le 2p/h+O(Z)\le3p/Y.
$$

## Locating the obstruction

Partition $[Y,Z]$ into intervals with successive endpoints
$Y,Y^2,Y^4,Y^8,\ldots$, truncating the last at $Z$. Use half-open
intervals and include the final endpoint. There are $O(1+\log u)$
intervals. Treat the two odd residue classes modulo four separately.
In each class record the first interval $i$ containing a prime
$h$ of that class dividing $2p-1$. If none exists, then $p$ avoids
$2^{-1}$ modulo every prime of that class in the range.

Otherwise $p$ avoids $2^{-1}$ at every such prime in earlier intervals.
If there is no sufficient pair, it also avoids $4^{-1}$ at all primes
of the same class in intervals from $i+2$ onward, since these exceed
twice the chosen $h$. We may ignore intervals $i,i+1$. Their reciprocal
prime sum is $O(1)$ by [Mertens' estimates](https://personal.science.psu.edu/rcv4/CENT.pdf#page=119), since their union lies in
$[B,B^4]$ for some $B\ge16$.

For each of the $O((1+\log u)^2)$ choices of the two recorded indices,
including the absent cases, sieve all integers up to $X$. At every
prime $q\le Z$ forbid zero. At every prime in $[Y,Z]$ outside the
omissions for its class forbid the specified additional nonzero residue.
Let $\rho(q)$ be the number of prohibited classes. The surviving primes
under consideration avoid all of them. The product satisfies
$$
 \prod_{q\le Z}(1-\rho(q)/q)
 \ll \frac{1}{\log Z}\frac{\log Y}{\log Z}.
$$
Indeed, the first factor comes from excluding zero and the additional
factor is at most the exponential of minus the reciprocal sum over
the doubly restricted primes. That sum is
$\log\log Z-\log\log Y+O(1)$. Only ordinary Mertens estimates are
needed here, since the two constructions together cover both classes.

## Uniform upper sieve

Here are the details of the [Selberg upper bound sieve](https://ford126.web.illinois.edu/sieve2023.pdf#page=43)
in this application. Sum over squarefree products of primes up to $Z$,
with $R=X^{1/10}$. Extend $g(q)=\rho(q)/q$ and
$w(q)=g(q)/(1-g(q))$ multiplicatively on these products.
Put $G=\sum_{r\le R}w(r)$. For real weights supported on $d\le R$
with $\lambda_1=1$, majorize the survivor indicator at $n$ by
$$
 \left(\sum_{d\le R:\ n\text{ is forbidden at every }q\mid d}
 \lambda_d\right)^2 .
$$
By CRT the main term upon summation over $n\le X$ is $X$ times
$$
 \sum_{d,e}\lambda_d\lambda_e g([d,e])
 =\sum_{r\le R}\frac1{w(r)}
 \left(\sum_{r\mid d}\lambda_d g(d)\right)^2,
$$
where $[d,e]$ is lcm. This uses
$1/g((d,e))=\sum_{r\mid(d,e)}1/w(r)$.
Prescribe the inner sum as $\mu(r)w(r)/G$, with $\mu$ the Möbius
function. Inversion gives $\lambda_1=1$ and
$|\lambda_d|\le 1/g(d)\le d$ by bounding the sum of weights over
multiples of $d$ by $G$. The main term is $X/G$ and the total rounding
error is $O(R^6)$, since there are at most $de$ residue classes per
pair of weights.

Normalize the full product $\prod_{q\le Z}(1+w(q))$ to a probability
distribution on squarefree products $r$. Each prime is included with
probability $g(q)$. Thus
$$
 \mathbb E\log r=\sum_{q\le Z}g(q)\log q
 \le 2\log Z+O(1)
$$
by the first Mertens estimate. Markov's inequality leaves at least
half the mass at $r\le R$ for large $X$. Hence
$1/G\le2\prod_{q\le Z}(1-g(q))$.
Summing over the choices of indices and restoring primes below
$\sqrt X$ proves (1). No uniform prime number theorem for growing
moduli is required.

## Finite comparison

[The arithmetic replay](coverage.py) checks the two construction
criteria for all primes through one million, without the asymptotic
cutoffs on the auxiliary primes. The condition $s>0$ forces
$\ell<2\sqrt p$, so only small divisors are needed. For both families
$D_H(P)=2s+1$. The script checks parity, integrality, length constraints
and the exact identity $2h(2(d+s+c)+8)=2p+h^2+10h-1$.

The [table](coverage.tsv) records 17,481 successes among 78,498 primes.
These are sufficient conditions. Failure to find a pair gives no
exclusion. Indeed the criteria miss both 223 and 233. The computation
does not expand the words for this table. Separate checks in
[the first construction](density_one.py) and [the second](unified.py)
verify concrete words by inverse cuts.
