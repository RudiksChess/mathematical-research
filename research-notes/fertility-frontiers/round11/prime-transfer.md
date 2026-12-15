# From arbitrary records to records at prime counts

This is a separate application of [James Maynard, *On the Brun–Titchmarsh theorem*, Theorem 3.3, p. 252](https://www.impan.pl/shop/publication/transaction/download/product/83060#page=4). It concerns **distinct residues**. The [coprime polynomial theorem](survival.md) alone does not supply that distinctness.

Recall [round ten's weighted count](../round10/residues.md)
$$
 W(y)=\sum_{2\le b\le y}|S_b|/b,
$$
where $S_b$ contains the unit residues of $D_H(Y)$ modulo $b$ from words with $H(Y)=b$, $T(Y)>0$, multiplicities at most two and $|Y|\le2b$. The sum $W_{\rm pr}$ uses only prime counts and representatives $Zv$ with a unique maximum $v$ and nonempty $Z$ with $H(Z),T(Z)>0$.

**Transfer.** For each fixed $\epsilon>0$ and all sufficiently large $y$,
$$
 W_{\rm pr}(y^8)\ \ge\ y^{-\epsilon} W(y).
 \tag{1}
$$
In fact only primes in $(y^6,y^8]$ are needed on the left. The threshold is ineffective. For either lower or upper logarithmic growth exponents this gives
$$
 \tfrac18\beta(W)\le\beta(W_{\rm pr})\le\beta(W),
 \qquad \beta(F)=\liminf_{y\to\infty}\frac{\log(1+F(y))}{\log y}
$$
and likewise with limsup. In particular the existence of *some* fixed power of growth is equivalent in the two problems. This does not give exponent one, which would be needed for the [abundant quarter](../round10/abundance.md).

## Proof

For each record choose one representative $Y$ with hare cut series $b+Du+Eu^2+\cdots$. Put $N=2bE-D(D+b)$. As in [the general record construction](../round10/residues.md), $|N|\ll y^4$, $(b,N)=1$, and one may retain a set with all rational values $N/b$ distinct and reciprocal mass $\ge W(y)y^{-o(1)}$. Indeed the denominator gives $b$, and $D^2\equiv-N\bmod b$ has at most $2^{1+\omega(b)}=y^{o(1)}$ unit solutions.

Set $X=y^8$. For each retained record choose **all** primes $a$ with $y^6<a\le X$ and $a\equiv D\bmod b$. For any fixed $\eta\in(0,1/2)$, Maynard's theorem gives
$$
 \pi(X;b,D)\gg_\eta b^{-\eta}\frac X{\varphi(b)\log X}.
$$
The hypotheses hold since $(b,D)=1$ and $X\ge b^8$. The finitely many small moduli below the theorem's threshold follow from the fixed-modulus prime number theorem. Discarding $a\le y^6$ costs at most $y^6$, negligible uniformly because the displayed bound is at least a constant times $y^{7-\eta}/\log y$.

Pad by $s=(a-D)/b\ge2$ and append a fresh maximum, using an ordinary lift. For the resulting word $V$,
$$
 H(V)=a,\qquad 2D_H(V)=a^2/b+3a+N/b.
$$
The positive truncated word is the separated join before that lift. The spare-root length bound gives $|V|<2a$. Since $0<|N|\ll y^4$, the new residue is a unit. At a given $a$ it determines $N/b$ exactly, as two different fractions have nonzero cross difference $O(y^5)<a$. Thus every pair consisting of a retained record and a prime contributes a distinct record. Weighting each by at least $1/X$ gives (1) by taking $\eta<\epsilon$ and absorbing the logarithm, constants and subpower loss.

## Many primes with many distinct residues

One can prevent the new records from concentrating on a sparse set of prime counts at the cost of a larger scale. Suppose $W(y)\ge y^\delta$ on an unbounded sequence, with $\delta>0$. Put $X=(4y^2)^8$. For every fixed $\eta>0$, at all sufficiently large such scales at least $X^{1-\eta}$ primes $a\in(X^{3/4},X]$ have at least $X^{\delta/16-\eta}$ distinct residues counted by $W_{\rm pr}$. By taking dyadic intervals and then a diagonal sequence this yields arbitrarily large $z$ and pools of $z^{1-o(1)}$ primes in $(z,2z]$ with at least $z^{\delta/16-o(1)}$ residues per prime.

To prove this, take one representative of every original record. For every prime $c\in(2y,4y]$ join it by separated alphabets and a fresh maximum to the [standard seed](../round8/construction.md) of count $c$ and binary sum $d_c=(c^2+6c+1)/4$. The new word has positive scores and
$$
 h=bc,\qquad D_*=cD+bd_c.
$$
Thus $(h,D_*)=1$. All records $(h,D_*\bmod h)$ are distinct since $c$ is the unique large prime factor of $h$ and $D$ is recovered modulo $b$. The length is at most $2b+2c+1\le2h$ for large $y$. Write $S$ for their total reciprocal mass. The ordinary prime number theorem gives $S\asymp W(y)/\log y$.

Retain one representative per distinct fraction as in the proof of (1) and apply that proof with cutoff $4y^2$. Let $F(a)$ be the number of retained congruences $a\equiv D_*\bmod h$ holding at an integer $a$. For prime $a$ in the stated range these hits all give distinct eligible residues. Maynard's estimate now gives
$$
 \sum_{X^{3/4}<a\le X,\ a\ \mathrm{prime}} F(a)
 \ge X^{1-o(1)} S.
$$
The little-oh means the inequality with an arbitrarily small fixed exponent loss for large enough $X$.

For the second moment enlarge to the original list of joined records. At the same $c$ all distinct events are disjoint, since $4a\bmod c$ identifies $b$, and then $a\bmod b$ identifies the original residue. The diagonal costs at most $2XS$. For $c\ne c'$ and fixed original records with moduli $b,b'$ put $g=\gcd(b,b')$. Compatibility requires $cD\equiv c'D'\bmod g$. For each $c$, allowed $c'$ have reciprocal sum $O(1/g)$ by counting all integers of one class, as $g\le y$. Each compatible pair contributes at most $2Xg/(bb'cc')$ since the least common multiple is below $X$. Summing first over $c'$ and then the remaining choices gives
$$
 \sum_{a\le X} F(a)^2\ll X(S+S^2\log y).
$$
Since $S\ge X^{\delta/16-o(1)}$, primes with $F(a)<X^{\delta/16-\eta}$ contribute negligibly to the first moment for each fixed $\eta>0$. Cauchy applied to the other primes gives the assertion. Both the first-moment lower bound and the argument require **distinct original residues**. Merely counting many polynomials would invalidate the disjointness assertion.

## A test that dispenses with primes in the input

For a typical prime row, a fixed power of $W$ suffices by [round ten](../round10/residues.md). Conversely, if for every sufficiently large scale $z$ there are $z^{1-o(1)}$ primes in $(z,2z]$ carrying at least $z^\epsilon$ distinct eligible residues, then $W(2z)\ge z^{\epsilon-o(1)}$ by summation. The forward statement in the preceding section yields dyadic pools on selected scales. It need not produce the pool on every specified interval. Neither direction gives the character cancellation or large support needed by [the quarter tests](../round10/analytic.md).

## A stronger transfer by two successive lifts

The following argument improves both scale losses above and works with a single dyadic interval of output primes. It uses the zero-density estimates in [the two-lift proof for polynomials](sieve.md#8-a-prime-count-after-two-more-lifts) and a separate argument for collisions of **residues**.

Write $V=W(y)$, fix $0<\epsilon<1$, and put
$$
 Y=y^{2+\epsilon} V,\qquad X=Y^a y^\epsilon,
 \qquad a=12/5.
$$
One may take $a=7/3$ using the all-modulus estimate in [Chen, Gupta and Li v2, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3) instead of the classical bounds. For all sufficiently large $y$ we have
$$
 W_{\rm pr}(2X)-W_{\rm pr}(X)\ge V y^{-o(1)}. \tag{2}
$$
In fact, for every fixed $\eta>0$ at least $X^{1-\eta}$ primes $p\in(X,2X]$ have $|S_p^{\rm pr}|\ge V X^{-\eta}$. All little-oh errors here allow dependence on the fixed $\epsilon$.

### The first lift and selection of moduli

We have $1/2\le V\le y$ for $y\ge2$, using the word $12$ for the lower bound. Thus $\log Y,\log X\asymp\log y$. Three size inequalities used below are
$$
 Y/(y^2 V)=y^\epsilon,\quad
 X/(Y^2 V)\ge y^\epsilon,\quad
 2Y\le X^\lambda\quad\text{for a fixed }\lambda<1/a
$$
once $y$ is sufficiently large. For the second, $Y^{a-2}\ge Y^{1/3}\ge V$, since $V\le y$. For the third, $\log Y\le(3+\epsilon)\log y$ gives a fixed margin.

As in the proof of (1), keep one representative per distinct fraction $N/b$, writing $G=b+Du+Eu^2+\cdots$ and $N=2bE-D(D+b)$. Let $\mathcal I$ denote these initial representatives. Their reciprocal mass $V_0=\sum_{i\in\mathcal I}1/b_i$ satisfies $V y^{-o(1)}\le V_0\le V$. Their number is at most $yV$. We have $D=O(y^2)$, $0<|N|\ll y^4$ and $(b,N)=1$. Negative $N$ are allowed.

For each representative take all first lifts
$$
 q=D+sb\in(Y,2Y],\qquad 2bD_q=q^2+3bq+N .
$$
We will restrict these lifts so $(q,D_q)=1$ and the class $D_q\bmod q$ contains $\gg X/(q\log X)$ primes in $(X,2X]$. The shifts $s$ form an interval of length $Y/b\ge y^{1+\epsilon} V$ and are at least two since $Y\gg y^{2+\epsilon}$. The modulus $q$ need not be prime.

For precision, the modulus selection in [Section 8 of the sieve proof](sieve.md#8-a-prime-count-after-two-more-lifts) applies as follows. Sieve out prime divisors of $q$ through $Z=\lceil\log X\rceil^4$ and those dividing $N$. For each prime not dividing $b$ one class of $s$ is forbidden. Primes dividing $b$ never divide $q$. The elementary Bonferroni bound in Section 4 there gives $\gg(Y/b)/(\log X)^2$ survivors, since $\log|N|=O(\log X)$ and $Y/b$ is at least a fixed positive power $X^\gamma$ uniformly. By the determinant formula $(q,D_q)=1$.

Choose a sufficiently small fixed $0<\nu<1/100$ with $\lambda+\nu<1/a$. At height $X^\nu$ discard lifts admitting a nonprincipal primitive character of conductor $d\mid q$ with a zero of real part at least
$$
 \begin{cases}
 1-\log\log X/(10\log X),& 1<d\le X^\nu,\\
 1-\xi,& d>X^\nu,
 \end{cases}
 \qquad 0<9\xi<\min(\nu,\gamma).
$$
By [Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17), bounding both conductor and height by $X$, these two lists of exceptional characters have sizes $O((\log X)^{9/10})$ and $O(X^{9\xi})$. For any relevant $d$, $(b,d)=1$ and $d>Z$, so $d\mid q$ costs at most $Y/(bd)+2$ shifts. With $d>X^\nu$ in the second list the combined loss is $o((Y/b)/(\log X)^2)$. The explicit formula argument of Section 8 now gives the stated prime lower bound uniformly. Its fixed-modulus zero estimate is $(qX^\nu)^{aw+o(1)}$ at real part $1-w$, and the strict inequality $a(\lambda+\nu)<1$ is exactly the required margin. No derivative or length hypothesis on the original representative beyond the displayed bounds on $D,N$ is needed for this selection.

### Removing collisions at both lifts

We use this observation twice. For two distinct unit records with counts $b,c$ and chosen invariants $N,M$, a coincidence of lifted records at the same new count $q$ implies
$$
 q\mid cN-bM. \tag{3}
$$
This follows by multiplying their binary sum identities by $c,b$ respectively and subtracting modulo $q$. If $cN=bM$, reduction to lowest terms gives $b=c$, and the common $q$ requires equal original residues modulo $b$. This contradicts distinctness. Thus for two distinct records the number of coincidences is at most $y^{o(1)}$ whenever the counts and invariants are bounded by fixed powers of $y$, by the ordinary divisor bound. At a given new count the shifts are unique. This is the [determinant argument](projection.md#1-one-fewer-coefficient).

After the first selection there are at least $Y V y^{-o(1)}$ lifts and at most $O(Y V)$. Duplicate pairs cost at most $(yV)^2 y^{o(1)}=o(Y V y^{-o(1)})$ by the fixed margin in $Y$. Keep one representative per first-lift record. Each has length below $2q$ by the spare-root estimate. Thus $D_q=O(Y^2)$ and its invariant $N_q$ is nonzero with $|N_q|\ll Y^4$, by the [coefficient ratio bound](../round9/transfer.md) and $(q,D_q)=1$.

For each retained record take every prime $p\in(X,2X]$ in its selected class except divisors of $N_q$. Only $O(1)$ primes per record are excluded since $X>Y^2$. The second lift uses shift $(p-D_q)/q\ge2$ since $X/Y^2\to\infty$. Its residue is a unit by the binary sum identity. These second lifts all have the positive prefix and unique final maximum required by $S_p^{\rm pr}$. We have at least $X V y^{-o(1)}$ outputs before merging, and (3) gives at most $Y^2 V^2 y^{o(1)}$ duplicate pairs. This is negligible by the fixed margin in $X/(Y^2V)$. Weighting the distinct records by at least $1/(2X)$ proves (2).

### Distribution over the primes without a further increase of scale

For an integer $n\in(X,2X]$, let $F(n)$ count first-lift congruences $n\equiv D_q\bmod q$, including all the choices **before** merging the first records. We claim
$$
 \sum_{X<n\le2X} F(n)^2\le X y^{o(1)}(V+V^2). \tag{4}
$$
This second moment does not require primality. For two congruences with moduli $q,q'$ let $g=(q,q')$. If compatible, the number of simultaneous solutions is $\le Xg/(qq')+1\ll Xg/Y^2$, since $X/Y^2\to\infty$. Consider their original representatives $(b,D,N)$ and $(c,D_*,M)$.

* For different original representatives compatibility gives $g\mid cN-bM$, by exactly the subtraction in (3) modulo $g$. This is a nonzero determinant because the initial fractions were made distinct. Thus $g$ has at most $y^{o(1)}$ possible values. For fixed $g\le2Y$ we have $(g,bc)=1$ since $q,q'$ are coprime to $b,c$ respectively. The sum of the weights $g$ for the corresponding pairs is bounded by
  $$
   g\left(\frac{Y}{bg}+1\right)\left(\frac{Y}{cg}+1\right)
   \ll \frac{Y^2}{bc}.
  $$
  This follows by counting the two progressions modulo $bg,cg$ and using $Y\ge bc$.
* For the same initial representative, the diagonal $q=q'$ costs $O(Y^2/b)$ in these weights. If $q\ne q'$ then $g\mid s-s'$ because $(g,b)=1$, so $g\le Y/b$. Summing $g(Y/(bg)+1)^2\ll Y^2/(b^2g)$ over this shorter range costs $O(Y^2\log Y/b^2)$.

Multiply by $O(X/Y^2)$ and sum over representatives to get (4). If $A(p)$ counts distinct final residues actually produced at prime $p$, then $A(p)\le F(p)$ and $\sum_p A(p)\ge XVy^{-o(1)}$ by the collision estimates. The primes with $A(p)<V X^{-\eta}$ contribute at most $O(X^{1-\eta}V)$. Cauchy and (4) give $X^{1-o(1)}$ primes above this threshold since $V\ge1/2$. This proves the many-prime assertion.

### Exponents

For either choice of lower or upper logarithmic exponent, the stronger transfer gives
$$
 \frac{\beta(W)}{a(2+\beta(W))}\le\beta(W_{\rm pr})\le\beta(W).
$$
Indeed, with $v=\log V/\log y$ the denominator exponent for $X$ is $a(2+\epsilon+v)+\epsilon$. The quotient $v/(a(2+\epsilon+v)+\epsilon)$ is increasing in $v$. For the limsup take a realizing subsequence. For the liminf take integer $y$ and interpolate between successive output cutoffs $2X(y)$ using monotonicity. Their ratios are bounded because $V\ge1/2$ and each integer increases $W$ by at most one. Finally let $\epsilon$ decrease to zero. Replacing $\log V$ by $\log(1+V)$ costs $O(1)$, and when the exponent is zero the lower bound is automatic.

In particular the universal lower factors $1/(3a)$ are $5/36$ classically and $1/7$ with the CGL preprint. If $W(y)\ge y^\delta$ on a sequence for $0<\delta\le1$, the many-prime assertion gives arbitrarily large dyadic scales $X$ with $X^{1-o(1)}$ primes each carrying at least $X^{\delta/(a(2+\delta))-o(1)}$ distinct residues by a diagonal choice of $\epsilon,\eta\to0$. A positive power remains insufficient for the exponent-one criterion in [abundance.md](../round10/abundance.md).
