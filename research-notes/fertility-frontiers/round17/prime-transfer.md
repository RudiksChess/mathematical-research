# Many eligible offsets on almost every prime

**Rudik Rompich · Proof draft for review**

An initial record consists of a count $b=H(U)\ge2$ and a unit residue $D_H(U)\bmod b$. Require multiplicities at most two, $T(U)>0$ and $|U|\le2b$. Write $W(y)$ for the sum of $1/b$ over distinct records with $b\le y$. One can instead use just records with coincident hare and tortoise cut series, with mass denoted by $V(y)$. For prime $p$, write $S_p$ for the attainable unit residues at $p$ with the additional requirement that the word end at a unique maximum above a nonempty prefix positive under both rules. These are the [prime offsets](../round14/quarter.md). Use $S_p^{\rm com}$ when requiring coincident cut series for both the word and its prefix.

**Theorem.** Write $\ell(z)=\log(2+\log^*z)$, with natural logarithms. For some $c>0$ and every sufficiently large $z$, all but at most
$$
 z\exp(-c\log z/\ell(z))
$$
primes $p\in(z,2z]$ have
$$
 |S_p^{\rm com}|\ge \exp(c\log z/\ell(z)). \tag{1}
$$
In particular the exceptional proportion tends to zero by the prime number theorem. The argument does not require primes in prescribed progressions. It uses concentration on **integers** before restricting to primes.

There is also a fixed-power implication. Put $\beta=\limsup_{y\to\infty}\log(1+W(y))/\log y$. For every
$$
 0<\delta<\frac{\beta}{4+3\beta} \tag{2}
$$
there are arbitrarily large $z$ at which $|S_p|\ge z^\delta$ for all but $O(z^{1-\eta})$ primes in $(z,2z]$, with $\eta>0$ depending on the strict gap. The liminf version gives every sufficiently large $z$. The same assertions apply to $V$ and $S_p^{\rm com}$. Thus the prime-pool exponent $\gamma$ of [Round 14](../round14/quarter.md) satisfies $\gamma\ge\beta/(4+3\beta)$. This improves the classical factor in the [previous two-lift transfer](../round11/prime-transfer.md#a-stronger-transfer-by-two-successive-lifts), with a stronger quantifier on the number of primes. The [fixed-power argument](power.md) would make the liminf version of (2) applicable with a fixed $\delta>0$ even for common series. The weaker bound (1) is independent of that argument.

## 1. A finite-scale statement

Use any initial collection of mass $1/2\le W\le y$ up to count $y$. For fixed $0<\epsilon<1$, put
$$
 E=\exp(\log y/\log\log y),\quad Y=y^{2+\epsilon}W,
 \qquad z\ge Y^2 W y^\epsilon .
$$
For some fixed $C,\eta>0$, except for
$$
 O_\epsilon\!\left(z(E^C/W+y^{-\eta})\right) \tag{3}
$$
primes in $(z,2z]$, there are at least $WE^{-C}$ distinct eligible offsets. The constants may depend on $\epsilon$. Common-series inputs give common-series outputs.

We use the [ordinary lift and determinant identities](../round11/prime-transfer.md). Write $b+D u+E_2 u^2+\cdots$ for the hare cut series and put $N=2bE_2-D(D+b)$. The [coefficient bounds](../round10/residues.md#1-converting-arbitrary-records-to-separated-factors) give
$$
 D\ll b^2,\qquad 0<|N|\ll b^4,\qquad (b,N)=1.
$$
At any integer $q\equiv D\pmod b$ with $s=(q-D)/b\ge2$, pad by the tight factor of parameter $s$ and lift by a fresh maximum. The new binary sum satisfies
$$
 2bD_q=q^2+3bq+N. \tag{4}
$$
Both its word and its nonempty prefix are positive under both rules. The length is below $2q$, and common series are preserved. Two different unit inputs with data $(b,D,N),(b',D',N')$ giving the same lifted residue at a common $q$ must have $q\mid b'N-bN'$. At a collision this integer is nonzero. Equality of the two reduced fractions would give $b=b'$, and the common $q$ would then give identical original residues.

First keep one representative per distinct fraction $N/b$. The resulting mass $W_0$ is at least $W E^{-O(1)}$. Indeed a common fraction fixes $b,N$, and $D^2\equiv-N\pmod b$ has at most $2^{1+\omega(b)}$ unit roots by CRT and the prime-power root counts. Here $\omega(b)!\le b$ gives $\omega(b)\ll\log y/\log\log y$.

## 2. Rough first lifts

For every retained input take all $Y<q\le2Y$ satisfying (4)'s progression, $(q,N)=1$ and with every prime divisor above $Z=Y^\theta$ for a sufficiently small fixed $\theta>0$. These are legal shifts since $Y/y^2\to\infty$. They have $(q,D_q)=1$ by (4). There are $\gg Y/(b\log Y)$ such choices per input by the sieve argument below.

Merge duplicates of $(q,D_q\bmod q)$, retaining one path. Each pair of original inputs costs $O_\theta(1)$ duplicates. Indeed the nonzero determinant has size $O(y^5)$, hence only $O_\theta(1)$ divisors supported on primes above $Z$, and each $q$ specifies a unique shift per input. There are at most $yW$ original inputs. Thus the surviving collection $\mathcal I$ has mass
$$
 \mu=\sum_{i\in\mathcal I}1/q_i
 \gg W_0/\log Y\ge W E^{-O(1)},\qquad \mu\ll W .
$$
The loss is $O(y^2W^2/Y)=O(W y^{-\epsilon})$.

### A sieve justification

Here is a direct version of the [rough progression argument](../round12/typical.md#3-lifting-with-controlled-collisions). Partition the primes through $Z$ outside $b$ into the nonempty bands $(Z^{2^{-j-1}},Z^{2^{-j}}]$, $j\ge0$. Each has bounded reciprocal sum by the elementary prime-count upper bound and partial summation. Its product $v_j=\prod(1-1/p)$ is therefore bounded below by an absolute constant, and the total product is $\gg1/\log Z$ by Mertens' bound.

For each band use the upper and lower Bonferroni truncations $U_j,L_j$ through orders $2(K+j)$ and $2(K+j)+1$ on divisibility by its primes. If $I_j$ is the indicator of avoiding them, then $U_j\ge I_j\ge0$, $L_j\le I_j$, so
$$
 \prod I_j\ge\prod U_j-\sum_j(U_j-L_j)\prod_{i\ne j}U_i.
$$
On replacing each squarefree divisibility condition $d\mid q$ by $1/d$, the bands are independent. The upper averages are at least $v_j$, and the average differences at most $C_0^{2(K+j)+1}/(2(K+j)+1)!$ for an absolute $C_0$. A large fixed $K$ makes the displayed lower average at least half the product of the $v_j$. Every product of selected divisors is at most $Z^{C_1}$ with $C_1=\sum_{j\ge0}(2(K+j)+1)2^{-j}$. Within each expanded term a squarefree product determines its band selections. Summing the $O(1)$ CRT rounding errors from $Y/(bd)$ costs $O((1+\log\log Z)Z^{C_1})$. Take $\theta C_1<1/4$, so this is negligible since $Y/b\ge\sqrt Y$. The $O_\theta(1)$ primes dividing $N$ above $Z$ cost $O_\theta(Y/(bZ)+1)$ further deletions. This proves the required lower bound.

## 3. A variance estimate before restricting to primes

For uniform integers $u\in(z,2z]$ let $F(u)$ count the congruences $u\equiv D_{q_i}\bmod q_i$ over $i\in\mathcal I$. We have
$$
 \mathbb E F=\mu+O(YW/z),\qquad
 \operatorname{Var}F\ll W\log Y+W^2 y^{-\eta_0}+Y^2 W^2/z \tag{5}
$$
for some $\eta_0>0$. The rounding error for each intersection is $O(1/z)$, and $|\mathcal I|\ll YW$ controls the total error, including the first moment squared. Coprime moduli have zero main covariance by CRT. Incompatible pairs contribute nonpositively. It remains to bound $g/(qq')$ for compatible pairs with $g=(q,q')>1$.

For different initial fractions, (4) forces $g\mid b'N-bN'$. Again there are $O_\theta(1)$ possibilities and each $g>Z$. Since $(g,bb')=1$, the total for a fixed $g$ and these two initial inputs is at most
$$
 \frac g{Y^2}\left(\frac{Y}{bg}+1\right)\left(\frac{Y}{b'g}+1\right)
 \ll \frac{1}{bb'}\left(Z^{-1}+\frac{y^2}{Y}\right).
$$
Here $g\le2Y$ and $b,b'\le y$. This saves a fixed power uniformly.

For identical initial input, the diagonal costs $O(1/b)$. For $q\ne q'$, $g$ divides the nonzero difference of the shifts, so $g\le Y/b$. Summing the same estimate before expansion over all such $g$ costs $O((\log Y)/b^2)$. Summing over the initial inputs proves (5).

By Chebyshev, $F\ge\mu/2$ except on $O(z(E^{O(1)}/W+y^{-\eta_1}))$ integers, since $Y^2/z\le y^{-\epsilon}/W$. Subtracting the coprime main terms gives the saving.

## 4. The second lift

For prime $p$ in the interval, each hit of $F(p)$ gives a legal second lift since $p\gg Y^2y^\epsilon$ and $D_q\ll Y^2$. Its binary residue is a unit unless $p$ divides the corresponding nonzero $N_q=O(Y^4)$. There are $O(1)$ such primes per first lift. Distinct first records can coincide at the output only when $p$ divides their nonzero determinant of size $O(Y^5)$, again costing $O(1)$ primes per pair. Hence the total number of deletions over all primes, merging equal offsets and discarding nonunits, is $O(Y^2 W^2)$. The number losing at least $\mu/4$ hits is at most
$$
 O(Y^2 W^2/\mu)\le z E^{O(1)}y^{-\epsilon}.
$$
Together with (5) this proves (3). All lifts have the required fresh maximum and positive prefix.

## 5. Parameters

By [the dyadic common-series bound](../round16/logarithm.md#3-projection-the-dyadic-inventory-and-typical-rows), $\log V(y)\gg\log y/\ell(y)$. Take $\epsilon=1/4$, $y=z^{1/9}$ and $W=V(y)\le y$. Then $Y^2W y^\epsilon=y^{4+3\epsilon}W^3\le y^{31/4}\le z$. As $\log E=o(\log y/\ell(y))$ and $\ell(y)\le\ell(z)$, (3) gives (1) by reducing $c$.

For (2), choose $0<\beta'<\beta$ and thin to $W\asymp y^{\beta'}$ on good scales. This is possible since each record has weight at most one. Take $z=y^{4+3\beta'+4\epsilon}$. The hypotheses hold for large $y$. We get at least $y^{\beta'-o(1)}$ offsets with a fixed power saving in the exceptional fraction. Choose $\beta'$ close enough to $\beta$ and then $\epsilon$ small enough for (2). Under a liminf hypothesis the same choices work at every large $y$, so the specified $z$ runs over all large real cutoffs.

## Finite checks

[The diagnostic script](prime-check.py) checks the lift and determinant identities, integer moment sums with CRT rounding, and product overlaps in finite examples. Run `python3 -B prime-check.py` here to reproduce [the output](prime-check.txt). The asymptotic arguments are independent of these tests.
