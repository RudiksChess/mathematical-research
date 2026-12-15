# Recursive recovery and the size of a typical prime row

Written proof for review. All logs are natural. Write $\log^* x$ for the number of iterated logarithms needed to reach at most $1$, and $R(x)=(\log x)^2/\log\log x$.

**Proposed theorem.** There is an absolute $C$ such that, for each fixed $B>0$, outside $O_B(X/(\log X)^B)$ exceptional integers $1\le n\le X$,
$$
 \log|\mathcal B_n|\gg_B R(X)\exp(-C\log^* X). \tag{1}
$$
Here $\mathcal B_n$ consists of $T(U)$ with $H(U)>0$, $D_H(U)=n$ and each letter occurring at most twice. These values are in the double-occurrence row $\mathcal J_n$ by [completion](../round8/construction.md). In particular for almost all primes $p$,
$$
 \log|\mathcal J_p|,\ \log M(p)
 \ \ge\ \frac{(\log p)^2}{(\log\log p)^{1+o(1)}} .
$$
Together with the [upper bound](../round8/upper.md), this fixes the exponent of $\log\log p$ in the denominator. The loss $\exp(C\log^* X)$ still diverges. Equation (1) gives no positive constant on the $R$ scale.

The [previous second moment](../round8/typical.md) used one internal label per factor. Here the same outer factor can encode a whole unordered forest. The key to repeating this trick is that the next cut coefficient remembers the **square** of the previous residue.

## 1. Seeds and a recoverable rational number

Use the common cut series $G$ of a word for which the hare and tortoise series agree. All constructions before the final shared wraps use separated products, tight words and fresh unique maxima, so equality is preserved. Write $z=(1-u)^{-1}$. Each series is a polynomial in $z$ with nonnegative integer coefficients of degree length plus one. Write
$$
 G=b+Du+Eu^2+\cdots,\qquad K(G)=E-\frac{D(D+b)}{2b}.
$$
For a series with odd $b$ and $(b,D)=1$, the fraction $K$ has reduced denominator exactly $b$, since $D(D+b)$ is even and coprime to $b$. With exponents of $z$ weighted by their coefficients divided by $b$, $K$ equals $b/2$ times the variance of the exponent. It is positive for a nonmonomial series. For a product of such series indexed by $i$,
$$
 b=\prod a_i,\quad D=\sum_i (b/a_i)D_i,\qquad K/b=\sum_i K_i/a_i.
$$
Here $a_i,D_i,K_i$ are the respective input data. Pairwise coprime $a_i$ and reduced $D_i$ make $D$ reduced modulo $b$.

If $a\equiv D\bmod b$ and $s=(a-D)/b\ge2$, multiply by $z^s$ and append a fresh maximum. This is possible because tight words supply $z^s$ and joining them multiplies series. The new count is $a$, the count after deleting the maximum is $b$, and the binary sum is
$$
 D_a=a+E+sD+b s(s+1)/2
     =a^2/(2b)+3a/2+K(G). \tag{2}
$$
Thus $D_a\equiv K(G)\bmod a$ for odd $a$ coprime to $b$. This step preserves nonmonomiality. The degree of the new polynomial is at most $a+1$ since the degree before the lift is at most the sum of the exponents with integer weights, namely $a$. No bound on the depth of the expression is needed.

A **label** includes its construction, count $a$ and a designated prime $P$ with $a=Pv$, $P\nmid v$. Different labels may have the same count. Our invariant is that $P$ can be read off from the product of any pairwise coprime collection at the same level (as one of its large prime factors), and
$$
 \left(P,\ \{\pm D_a/v\bmod P\}\right) \tag{3}
$$
determines the entire label, including $v$. Throughout, a rational residue has denominator invertible at the indicated modulus.

**Product recovery.** For a pairwise coprime collection at one level, $K(G)$ of the product determines the unordered collection. First read $b$ from the reduced denominator and find its designated primes. For each such $P$, corresponding to $a=Pv$,
$$
 -2bK(G)\equiv D^2\equiv (b/P)^2(D_a/v)^2\pmod P. \tag{4}
$$
The left side is an integer. Since $P$ occurs once, the factor $b/P$ is invertible. Over the prime field the square determines the pair of signs in (3). This proves recovery assuming the invariant at the child level.

## 2. Building many labels

We prove that for all sufficiently large real $U$ there is a finite family with (3), all counts odd, all $(a,D_a)=1$, and the following bounds.
$$
 \log a\le F(U),\qquad U\le F(U)\le U\exp(O(1+\log^* U)),\qquad
 W(U)=\sum_{\text{labels}}1/a\ge e^U. \tag{5}
$$
The implicit constants are absolute. With probabilities proportional to $1/a$, each count has $O(U)$ distinct prime divisors, all greater than $e^U$, and each fixed prime divides the random count with probability $O(Ue^{-U})$. The statement on the number of divisors is deterministic. All designated primes at one level are above a common threshold, with all other prime divisors below it.

We use the [fundamental lemma of the combinatorial sieve, conditions C1–C2](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf#page=1). Fix a sufficiently large absolute integer $M$ so the relative sieve error at parameter $M-2$ is below $1/2$. All subsequent constants may depend on $M$.

**Base.** For a fixed large $U_0$ and $2\le U\le U_0$, take as labels primes $a=P>e^{U_0}$ in a single sufficiently long finite interval of reciprocal mass at least $e^{U_0}$, using divergence of the prime harmonic series. Take $F(U)$ constant above the log of the largest of these primes and above $U_0$. Use the initial series in [the earlier construction](../round8/construction.md), with $D_a=(a^2+6a+1)/4$, $v=1$ and truncated count two. They are nonmonomials. The prime alone determines the label. The base constant may be very large, but is fixed.

**Induction.** For $U>U_0$ take
$$
 V=(\log U)^2,\qquad j=\lceil 3U/V\rceil,\qquad
 L=jF(V),\qquad R_0=\max(U,F(V)).
$$
Thus $R_0\le L\le jR_0$ and $V<U$. Draw $j$ labels independently at level $V$. By a union bound and the divisor estimates at that level, failure of pairwise coprimality has probability $O(j^2 V^2 e^{-V})=o(1)$ uniformly as $U$ increases. After discarding failures and forgetting order the resulting collections have mass
$$
 \sum_{\text{collections}}1/b\ \ge\ W(V)^j/(2j!) .
$$
Each has $b\le e^L$ and all its prime factors are at most $e^{R_0}$. Its product series has degree at most $\sum_i (a_i+1)\le 2b$ (all counts are at least five). Thus $D\le2b^2$ and the positive reduced numerator $bK(G)$ is at most $2b^4$.

For each collection choose
$$
 e^{(2M+18)L}<P\le e^{(2M+19)L}\text{ prime},\qquad
 e^{ML}<v\le e^{(M+1)L},\quad v\equiv D/P\bmod b .
$$
Require all prime divisors of $v$ to exceed $e^{R_0}$ and $(v,bK(G))=1$. Form the new label $a=Pv$ by (2). The size condition for $s$ is immediate. The denominator $b$ is coprime to $a$ and $P>2b^4$, so $(D_a,a)=1$.

**Checking (3).** The indicated prime $P$ is the only prime divisor of $a$ above $e^{(2M+18)L}$. Its signed residue equals that of the positive rational $K(G)/v$. The reduced numerator is at most $2e^{4L}$ and the denominator is exactly $bv\le e^{(M+2)L}$. Two such fractions with equal residues up to sign must coincide, since the sum of cross products is at most $4e^{(M+6)L}<P$ and both are positive. Split the denominator at the prime cutoff $e^{R_0}$ to find $b$ and $v$. Then (4) recovers the collection, proving injectivity. This is why we required coprimality of $v$ with the numerator and kept a common prime cutoff.

**Weight of the allowed choices.** On any full interval $(Y,2Y]$ in the displayed range for $v$, the prescribed class is reduced. Sieve primes up to $e^{R_0}$ that do not divide $b$. For each squarefree divisor $d$ of the sieving product, CRT gives $Y/(bd)+O(1)$ integers in the class divisible by $d$. The dimension-one product condition holds uniformly by Mertens' theorem since removing primes only decreases the inverse product. At level $e^{(M-2)R_0}$ the sum of absolute errors is $O(e^{(M-2)R_0})=o(Y/(bR_0))$. The fundamental lemma gives $\gg Y/(bR_0)$ survivors. Of these at most
$$
 O\big(L(Y e^{-R_0}/b+1)\big)
$$
are lost to the prime divisors of $bK(G)$ above the cutoff, by counting each in the progression. This is negligible since $L\le jR_0\ll R_0^2$. Thus the sum of $1/v$ over allowed choices is $\gg L/(bR_0)$, using $\gg L$ disjoint dyadic intervals. The sum of $1/P$ is bounded below by a positive constant depending only on $M$ by the prime number theorem. Hence
$$
 W(U)\gg \frac{L}{R_0}\frac{e^{jV}}{2j!}\ge e^U,
$$
since $jV\ge3U$ and $j\log j=o(U)$.

**Uniformity of the induction.** Each $a$ has at most $1+(M+1)L/R_0=O(U)$ distinct prime factors. For a fixed prime $p>e^{R_0}$ not dividing $b$, the same dyadic counting before the sieve bounds the contribution with $p\mid v$ by $O(L/(bp)+L e^{-ML})$ for each $P$ and collection. Dividing by the lower mass bound gives probability $O(R_0(e^{-R_0}+e^{-(M-1)L}))$. For $p$ in the designated range the one choice $P=p$ contributes at most $O(L/(bp))$ for each collection, so the same estimate holds. No smaller prime divides $a$. These constants are independent of the induction depth and of the base interval, so one may take $U_0$ large enough once and for all.

Set $F(U)=(3M+20)L$. Then $F(U)/U\le4(3M+20)F(V)/V$. Two successive applications of $U\mapsto(\log U)^2$ give $4(\log\log U)^2\le\log U$ above a fixed threshold. Iteration proves (5).

## 3. Applying the outer second moment

Let $t=\log X$, $U=(B+20)\log t$, $r=\lfloor t/(100F(U))\rfloor$. Draw $r$ labels with probabilities as in (5), discarding any shared prime and forgetting order. Write $A_I,D_I$ for the count and binary sum of a collection $I$ before the extra prime below. Its reciprocal mass sums to $S=\sum_I1/A_I\ge W(U)^r/(2r!)\ge2^r$. Indeed the probability of a shared prime among even $2r$ labels is $O(r^2 U^2 e^{-U})\ll_B t^{-B-16}$. Conditioning on each tuple having coprime labels changes this upper bound by a bounded factor. Every $A_I\le X^{1/100}$.

For primes $q\in(Z,2Z]$, $Z=X^{1/10}$, consider
$$
 n\equiv qD_I+A_I(q^2+6q+1)/4\bmod qA_I.
$$
For the same $q$, distinct collections specify disjoint events. First $4n\bmod q$ identifies $A_I$ since it is smaller than $q$. For each of its designated primes $P$, the value $n/(q(A_I/P))\bmod P$ equals $D_a/v\bmod P$. Thus (3) recovers the collection.

Here are the second-moment details to include all multiplicities of the same product. Write $V_0=\sum_q1/q\asymp 1/t$, and $\mu=SV_0$. For uniform integers through $\lfloor X\rfloor$, the event count has expectation $\mu$ up to a relative $O(X^{-1/2})$. In the second moment there is a diagonal term of this size, and different $q,q'$ with coprime $A_I,A_J$ contribute at most $\mu^2$ before rounding. All rounding errors for pairs total $O(X^{-1}(2ZX^{1/100}S)^2)=O(X^{-1/2}\mu^2)$, since the number of events is at most $2ZX^{1/100}S$.

If $g=(A_I,A_J)>1$, simultaneous events require $qD_I\equiv q'D_J\bmod g$. For fixed $q$ the compatible $q'$ have reciprocal mass at most $2/g$ by counting every integer in one class, since $g<Z$ and both binary sums are units modulo $g$. This cancels the factor $g$ in the CRT density $g/(qq'A_IA_J)$. Thus these pairs contribute $O_B(V_0 S^2 t^{-B-16})$ before rounding. Dividing the variance by the squared expectation bounds the probability of no events by $O_B(\mu^{-1}+t^{-B-15}+X^{-1/2})=O_B(t^{-B})$.

## 4. Getting many different values from each event

Discard $n<X^{9/10}$. For a successful event let $A=qA_I\le2X^{11/100}$ and $D=qD_I+A_I(q^2+6q+1)/4$. The factors now include the ordinary seed at $q$ and the $r$ labels. Each seed ends at a unique fresh maximum. Denote by $b_i$ the tortoise count with that maximum deleted. This is either two or the product used in (2). In all cases $b_i\le a_i$ and $a_i\le2X^{1/10}$. The degree bounds give $D/A\le\sum_i(a_i+1)$.

As in [the shared-wrap construction](../round8/construction.md), $k_i$ wraps on a factor preserve $H=a_i$, add $2a_i k_i$ to its binary hare sum and add $2b_i k_i$ to its tortoise count. Joining these words and one tight block of parameter $c$ therefore gives
$$
 D_H=D+A(2\sum k_i+c),\qquad T=\prod_i(a_i+2b_i k_i).
$$
To avoid any distribution hypothesis about primes modulo the varying $b_i$, select an unordered multiset of $r+1$ primes in $[X^{1/2},2X^{1/2}]$ and assign them in sorted order to the factors in a fixed order. For each assigned prime $l_i$ choose the least $k_i\ge0$ with $l_i\mid a_i+2b_i k_i$. Such $k_i<l_i$ exists since $l_i>2b_i$. The complementary factor is at most $a_i/l_i+2b_i<X^{1/2}$, so the large prime factors of the product recover exactly the selected multiset. The integer $c=(n-D)/A-2\sum k_i$ is at least two since $n/A\gg X^{79/100}$ and $r\le t$. The product therefore belongs to $\mathcal B_n$. Unique factorization and the prime number theorem give
$$
 \log|\mathcal B_n|\ge(r+1)(t/2-O(\log t))-\log((r+1)!)\gg rt.
$$
By (5) this proves (1). To obtain a density-one conclusion among primes take $B>1$ and use the prime number theorem. The proof uses no information on zeros of Dirichlet $L$-functions.

## Limitation

The basic labels with several possible residues can share the same first count. Replacing their weighted mass by a count of distinct moduli would lose the recursive gain. Conversely, the loss of a constant factor in the logarithmic size at each level prevents this argument from proving a fixed positive coefficient on the $R$ scale. All constants are asymptotic and the base interval makes the current implementation unsuitable for predicting small numerical thresholds.
