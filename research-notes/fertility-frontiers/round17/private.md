# Recovering factors from short lists of prime powers

**Rudik Rompich · Round seventeen · proof draft for review**

This gives a direct input for the [integer projection in prime-power boxes](rootadic.md). It uses neither the complex saddle argument nor a recursion in the iterated logarithm. Each product has many factors. We allow their counts to have common prime divisors. For each factor we need only a few prime powers belonging uniquely to it. A resultant argument shows why this small amount of information is enough.

## 1. Statement

Use base-two logarithms in this note. Let $L$ tend to infinity and set
$$
 a=1/10000,\quad n=\lfloor L^a\rfloor,\quad
 r=\lfloor L/(4n)\rfloor,\quad
 M=\lceil L^{1-a/2}\rceil,\quad
 Z=L^{1-3a/4},\quad k_0=\lfloor L^{1-a/4}\rfloor .
$$
The hierarchies $r\ll Z\ll M\ll k_0\ll L/\log L$ here all have ratios tending to zero. Suppose for every large $n$ we have at least $2^{\sigma n}$ distinct monic polynomials $P$ with nonnegative integer coefficients, two consecutive degrees in the support, positive variance and
$$
 2^{\kappa n}\le b=P(1)\le2^n,\qquad (b,P'(1))=1,\qquad \deg P\le n^{4000},
 \tag{1}
$$
where $1<\sigma<2$ and $\kappa>0$ are fixed. Assume these are hare cut polynomials of words positive under both rules, with multiplicities at most two. Then for all sufficiently large $L$ there are at least
$$
 2^{\sigma L/4-o(L)}
$$
distinct exact records through order $k_0$ of products of ordinary lifts of such inputs, with log count $\le L/4+o(L)$, log degree $O(\log L)$, and order at $z=1$ at every prime at most $r$. The records are realized by separated joins, and common cut series are preserved if available. The $o(L)$ in the log count bound can be removed by replacing $r$ with $\lfloor L/(4(n+3\log L))\rfloor$, which we do below. Notice $r=o(k_0)$.

## 2. Incompatible roots at equal shifts

For a fixed $M\le s\le2M$ use the ordinary lift
$$
 Q_{P,s}(z)=z^2 U_{P,s}(z),\qquad U_{P,s}=\frac{z^s P(z)-b}{z-1}.
$$
It is monic with count $q=sb+P'(1)$. Every complex root of $U_{P,s}$ has modulus strictly larger than one by the consecutive degrees in the support. Indeed in the open disk $|z^s P(z)|<b$, on the unit circle equality requires all monomials to have the same phase and hence $z=1$ for consecutive degrees, and $U_{P,s}(1)=q>0$.

If two distinct inputs $P,P'$ with counts $b,b'$ have a common root $\rho$ of their $U$ at the same shift, then
$$
 b'P(\rho)-bP'(\rho)=0 .
$$
Here $P'$ denotes a second polynomial. The combination is nonzero by monicity. The degree $d$ of $\rho$ over the rationals is at most $n^{4000}$. It is an algebraic integer and every conjugate has modulus greater than one, so the absolute norm is an integer at least two. Taking the product of $\rho^s P(\rho)=b$ over its conjugates yields
$$
 2^s\le b^d\le 2^{n^{4001}},
$$
impossible since $M>n^{4001}$. Hence $U_{P,s}$ and $U_{P',s}$ are coprime over the rationals. Their integer resultant is nonzero with
$$
 \log|\operatorname{Res}(U_{P,s},U_{P',s})|\le 20 M n . \tag{2}
$$
In fact each degree is at most $3M$, and each coefficient vector has sum of absolute values at most $2^{n+3\log L}\le2^{2n}$ since the polynomials are nonnegative and have counts $q\le b(2M+n^{4000})$. Apply Hadamard's bound to the Sylvester determinant. We will only use that this determinant is an integer combination of the two polynomials over $\mathbb Z[z]$. This follows by the adjugate identity applied to the Sylvester map $(A,B)\mapsto A U_{P,s}+B U_{P',s}$, targeting the constant vector.

## 3. Typical draws have enough private primes

For each $P$ choose an integer shift from $[M,2M]$ leaving the output a unit. There are $\gg M/\log n$ such shifts, uniformly. Indeed avoid the one residue where $q\equiv0$ at each prime of twice the variance determinant outside $b$. At primes dividing $b$, $q$ is automatically a unit. This works by the [ordinary determinant identity](../round11/sieve.md#4-restoration-lemma). The determinant has log size $O(n)$. Use the [elementary sieve](rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff) through $n^4$, whose error is $O(n^{3240})$, then remove at most $O(n(M/n^4+1))$ shifts for the other primes. All constants are uniform. Draw uniformly among the allowed shifts.

For any prime power $p^v$, counting shifts in one class gives
$$
 \Pr(p^v\mid q)\ll (\log n)(p^{-v}+M^{-1}). \tag{3}
$$
For $p\le Z$ sum over $v\le 2n/\log p$ with weight $\log p$. The expected log of the part of $q$ on these primes is at most
$$
 O\big((\log n)((\log Z)^2+nZ/M)\big)=o(n).
$$
Here one can sum the first term of (3) using all integers up to $Z$. This estimate does not require the count to be rough.

Take a uniform independent input from a fixed set of $\lceil 2^{\sigma n}\rceil$ choices at each of $r$ positions and choose its shift independently as above. Call a prime private to a position if it divides that count and no other count in the tuple. Conditional on one realized position, each of its primes above $Z$ is nonprivate with probability at most $O(r\log n/Z)=o(1)$ by (3). Hence the expected log of the part supported on these shared large primes is also $o(n)$. By (1) and Markov's inequality the expected fraction of positions having less than $\kappa n/2$ log weight on private primes above $Z$ tends to zero. With probability at least $1/2$ all but $o(r)$ positions pass, with a deterministic bound on the number of failures, by another use of Markov's inequality.

Keep exactly $r'=r-o(r)$ passing positions from such tuples, in their original order, using a fixed deletion convention. There are at least $2^{\sigma n r-o(L)}$ resulting lists of inputs with realizing shifts. In detail, the original list of inputs is uniform, so at least half the input tuples admit success. Fix one realization for each successful input tuple. Recording all deletion positions and the discarded inputs costs $\le r+o(r)(\sigma n+1)=o(L)$ bits. Each retained position still has private log weight at least $\kappa n/2$.

## 4. Decoding with a negligible list of instructions

For each position write down its shift and an ordered list of primes private to it in the retained product, all above $Z$. Stop on first reaching
$$
 \sum_{p\text{ listed}}\nu_p(q)\log p\ \ge\ 30 M n/k_0 .
$$
This is possible since $M/k_0=o(1)$. The log cost per position is $o(n)$ even if the final prime is enormous. In fact, given the product count $B$, label primes by their indices among its prime divisors. There are at most $\log B\le L$ indices, and their valuations in the individual count equal the known valuations in $B$ by privacy. All but the last selected prime have total log weight below $30Mn/k_0$, so the list length is at most $1+30Mn/(k_0\log Z)$. Thus the cost including a length field and the shift is $O(\log L+Mn/k_0)=o(n)$. The full instruction list has length $o(L)$.

Suppose two retained lists have the same instructions and equal product Taylor coefficients through order $k_0$ at $z=1$. Their product counts agree, so the prime indices agree as actual primes. Fix a position, the common shift $s$ and a listed prime $p$, with $v=\nu_p(B)$. The first factor $Q_{P,s}$ at this position has a simple root at one modulo $p$, since $p\mid q$ and the lift is a unit record. Set $h=(k_0+1)v$. There exists an integer $x\equiv1\bmod p^v$ such that $Q_{P,s}(x)\equiv0\bmod p^h$. Indeed beginning at one, a change by a multiple of $p^j$ kills the next digit of the value at every $j\ge v$, since the derivative is invertible modulo $p$.

The first whole product vanishes at $x$ modulo $p^h$. The second does too because the difference is an integer polynomial divisible by $(z-1)^{k_0+1}$. All its factors outside this same position are units at $x$ by the privacy condition for the second list. Also $x$ itself is a unit. Thus $U_{P,s}$ and $U_{P',s}$ both vanish at $x$ modulo $p^h$. It follows from the integer combination in Section 2 that $p^h$ divides their resultant. Over the listed primes this would force its log size at least $30Mn$ if nonzero, contradicting (2). Therefore $P=P'$ at this position, and hence at every position. The argument also works for normalized agreement by multiplying the product with smaller aligning exponent by the appropriate nonnegative power of $z$.

The instructions cost $o(L)$, so the number of records has the claimed lower bound. Each product has degree at most $r(3M+2)$ and count at most $2^{r(n+3\log L)}$. Its modular order is additive across factors, each at most one by construction. This proves the statement.

## 5. The input and an explicit consequence

For $\sigma=32/25$ use the ordinary law of [the entropy calculation](power.md#1-the-entropy-requirement), starting at $L(B_4)$ in the notation of the [side-factor proof](../round11/survival.md). For $\sigma=176/125$ use its two-mode counterpart. In either case take $m=\lfloor n/(\ell+\nu)\rfloor$ independent letters, with entropy $\mathcal H$ and expected log weight $\ell$ now measured in bits, and sufficiently small fixed $\nu>0$. With probability tending to one their total weight has log at most $m(\ell+\nu/2)$, and the negative log of each typical list's probability is at least $m(\mathcal H-\nu/2)$. The [prime-order argument](../round11/survival.md#2-deterministic-drift-between-nonzero-evaluations) applies because the side orders have expectations strictly below one and, given the modes and sides, the shift laws have positive masses at 2 and 3 uniformly. Use a smaller drift constant in that argument if needed. Thus all prime orders are at most $2\lceil m^{1/4}\rceil$ with probability tending to one.

Restore coprimality by that many ordinary shifts in $[n^{3500},2n^{3500}]$, applying the elementary sieve through $n^4$ as in Section 3. Throughout, the log count is at most the original log count plus $O(m^{1/4}\log n)=o(n)$, the degree stays below $n^{4000}$ and the determinant has log size $O(n)$. Thus the upper bound $2^n$ holds eventually. The lower bound in (1) holds since each regular step multiplies the count by at least two. The [root-of-unity decoding](../round10/polynomials.md#reading-a-step-backwards) ensures different lists still have distinct polynomials, and the last ordinary step gives consecutive positive coefficients. The entropy slack in (1) of the entropy calculation gives at least $2^{\sigma n}$ inputs. All word requirements hold, with common cut series for the ordinary case.

This reduces the quantitative question to a single product and the [prime-power projection lemma](rootadic.md). The inputs have $k_0=o(L/\log L)$ and $r<k_0/2$ for all sufficiently large $L$.

At fixed order $K=10^{10}$ with $\sigma=32/25$, the normalized unit records after projection have log count at most $0.255L$, log degree at most $201 L/K^{3/2}$ and log cardinality at least $0.313L$ for all sufficiently large $L$, by the losses there. If necessary thin the initial family to log cardinality at most $L$ before projection. These records have common series and end in an ordinary lift. Thus for every large $Y=2^{0.255L}$ we have at least $Y^{1+1/5}$ records of order $K$ and degree at most $Y^{1/\sqrt K}$. The same method gives a bound at any sufficiently large fixed order by substituting the loss formulas. The supremum for the restricted alphabet in [the analytic approach](power.md) is a separate statement, as products need not be restricted histories.

## 6. An explicit exponent at order one

A terminal use of the [short inverse](../round12/inverse.md) substantially reduces the cost of projecting $K$ times. Put $B_K=\log Y$, and require log count $\le B_k$, log degree $\le B_k/\sqrt k$ at order $k$. The reciprocal mass at order $K$ is at least $2^{B_K/5}$. For each $k=K,\ldots,3$ put
$$
 R_k=2^{B_k/\sqrt k},\qquad
 M_k=100 R_k 2^{2B_k/k},\qquad B_{k-1}=(1+3/\sqrt k)B_k .
$$
From each representative keep all ordinary shifts with new count ratio in $[M_k,2M_k]$ giving a unit by the determinant sieve. They are legal as the input mean is at most $R_k$. The inverse at output order $k-1$ applies since
$$
 R_k^{1/(k-2)}\le 2^{2B_k/k},\qquad
 2^{B_k/k}\le 2^{2B_k/k}.
$$
Consequently there is no duplication after normalization. Indeed equality would force equal parent counts, then agreement of the padded parent records, which identifies our chosen representative and its shift. Output counts have log at most $B_k+\log(2M_k)\le B_{k-1}$ for large $L$. Degrees are at most $4M_k$, and
$$
 \log(4M_k)\le B_k(1/\sqrt k+3/k)
 \le B_{k-1}/\sqrt{k-1}.
$$
The [elementary sieve](../round11/sieve.md#4-restoration-lemma) leaves a fraction $\gg B_k^{-2}$ of the possible shifts since the determinant has log size $O(B_k)$ and $\log M_k\gg_K B_k$. This costs only $O_K(\log L)$ bits of mass over the fixed number of steps.

At order two the mass is thus at least $2^{B_K/5-o(L)}$. Thin to mass between $2^{B_K/6}$ and $2^{B_K/6}+1$, and lift at counts in $(y/2,y]$ for $y=2^{4B_2}$. There are at most $2^{B_2}(2^{B_K/6}+1)$ inputs. By the same sieve each contributes $\gg B_2^{-2}$ times its original mass. By [the determinant comparison](power.md#4-projection-and-rows) each pair costs at most $2^{o(B_2)}$ duplicates, each of weight at most $2/y$. Thus the total loss from duplicates tends to zero and the resulting mass exceeds $2^{B_K/7}$. The starting $B_K$ is a free real parameter, so these $y$ cover all large cutoffs. Finally,
$$
 B_2/B_K\le\exp\!\left(3\sum_{k=3}^K k^{-1/2}\right)\le\exp(6\sqrt K).
$$
In particular, with $\exp$ denoting the natural exponential, the common-series mass satisfies
$$
 V(y)-V(y/2)\ge y^\xi,\qquad
 \xi=\exp(-600000)/28 .
$$
This is an explicit existence bound. The exponent and the implicit threshold make it unsuitable for numerical prediction.
