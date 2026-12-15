# An explicit input budget for the projection

**Rudik Rompich · Round seventeen · proof draft**

This gives a numerical choice of the absolute constant $A$ in [Section 6 of the projection proof](roots.md#6-a-fixed-power-for-the-common-inventory). It is optional for positivity of the exponent. The construction uses [ordinary lifts and separated products](../round15/products.md) and includes explicit sieve and initialization costs. All logarithms here are **natural**.

Set
$$
 C_s=10^4,\quad V_0=\exp(10^6),\quad U_0=\exp(V_0^{1/4}),
 \quad F_0=\exp(\exp(2U_0)),\quad
 A_0=\exp(\exp(3U_0)),\quad A=2A_0,
$$
$$
 Z_*=\exp(\exp(\exp(\exp(10U_0)))).
$$
We will construct, for each sufficiently large $u$, common-series unit records of reciprocal mass $\ge e^u$ with
$$
 \log H\le Au,\qquad
 k_0=\lfloor(\log u)^{2/25}\rfloor,\qquad
 \log\deg P\le Au/k_0^{3/2},
$$
distinct through normalized order $k_0$. Taking $u=U\log 2$ converts both budgets and the mass to base two. In particular $k_0\le(AU)^{1/30}$ eventually.

## 1. An elementary sieve with an absolute cutoff

If an interval of real length $T$ is sieved by one forbidden residue for each of any subset of the primes through $Z\ge3$, at least
$$
 e^{-20} T/\log Z- 2 Z^{810} \tag{1}
$$
integers survive. Intervals can have either convention at their endpoints.

Here are details. For $x\ge2$ the product of primes between $2^{j-1}$ and $2^j$, excluding the lower endpoint, divides $\binom{2^j}{2^{j-1}}\le2^{2^j}$. Summing dyadically gives $\sum_{p\le x}(\log p)/p\le 8\log x$. Consequently the reciprocal sum over $\sqrt x<p\le x$ is at most 16. Also
$$
 \prod_{p\le x}(1-1/p)^{-1}\le e^{16}(1+\log x).
$$
Indeed compare its logarithm with the product at exponent $1+1/\log x$. The difference is at most $(\log x)^{-1}\sum_{p\le x}(\log p)/(p-1)\le16$, and the latter product is bounded by the sum of $n^{-1-1/\log x}$, at most $1+\log x$.

Split the selected primes into the nonempty groups in $(Z^{2^{-j-1}},Z^{2^{-j}}]$ for $j\ge0$. Let $U_j$ be the even inclusion-exclusion upper sum through order $r_j=400+2j$ for avoiding the group, and $E_j$ the unsigned next term. The true indicator lies between $U_j-E_j$ and $U_j$. As $U_j\ge0$, telescoping the difference of products gives the lower bound
$$
 \prod_j U_j-\sum_j E_j\prod_{l\ne j}U_l .
$$
In the main term replace simultaneous congruences at distinct primes by the product of reciprocal primes. This is the independent model. There the group survival probability is at least $e^{-32}$ by $-\log(1-1/p)\le2/p$, and the expectation of $E_j$ is at most $(16e/(r_j+1))^{r_j+1}\le 2^{-1200-5j}$. Thus the displayed lower bound has expectation at least half the full survival probability, giving the first term in (1). All squarefree divisors in the expansion are at most $Z^{\sum_j(401+2j)2^{-j}}=Z^{806}$. They are distinct, since the correction terms use exactly one group at its first omitted order. The CRT error is at most two per divisor, proving (1).

## 2. Supplies on a fixed initial range

Use the common-series notation of [the product argument](../round15/products.md#1-records-and-two-estimates). In particular for a unit input $b=P(1)$, $D=P'(1)$, and $N=b^2$ times the exponent variance, an ordinary lift by $s$ gives $a=D+sb$ and $2bD_+=a^2+3ba+N$. All representatives have positive variance and nonnegative integer polynomials. Each product below has pairwise coprime counts, so its linear residue is a unit by the product rule.

For $V_0\le u\le Z_*$ construct distinct order-one records of mass at least $e^u$. Require log count and log degree at most $F(u)$, where $u\le F(u)\le A_0u$. Use at most $4C_s$ prime factors per count, even with multiplicity. Each prime has inclusion probability at most $e^{-u/(2C_s)}$ when sampling proportionally to reciprocal counts.

For $u\le U_0$ take [the standard labels](../round8/construction.md) at primes $e^{2U_0}<p\le e^{F_0}/2$, using $F(u)=F_0$. Their degree is at most $p+1$, their residues are units and their mass is at least $e^{U_0}$. Indeed $\sum_{p\le x}1/p\ge\log\log x-2$ by expanding the finite Euler product, which dominates the harmonic sum through $x$, and bounding the logarithmic tail from prime powers by $\sum_{n\ge2}1/(n(n-1))$. The sum through $e^{2U_0}$ is at most $1+2U_0$ by the ordinary harmonic sum. The inclusion bound follows from the lower prime cutoff.

At $U_0<u\le Z_*$ put
$$
 v=(\log u)^4,\quad j=\lceil2u/v\rceil,\quad L=j F(v),\qquad F(u)=4L.
$$
We have $V_0\le v\le\sqrt u$. The ratio $F(u)/u$ increases by a factor at most 12 over $F(v)/v$. At most five such reductions reach $u\le U_0$. Indeed if $z_0=10U_0$, $z_{i+1}=e^{z_i}$, successive upper bounds from $z_4$ are $z_3^4,z_2^8,z_1^8,z_0^8,(8\log z_0)^4<U_0$. Hence $F(u)/u\le12^5 F_0\le A_0$.

Take $j$ independent factors at $v$. The shared-prime probability is at most $4C_s j^2 e^{-v/(2C_s)}<1/2$, using $\log j\le2v^{1/4}$. Forgetting order and retaining one representative per product record costs at most $j!j^{4C_s j}$ in multiplicity. Indeed assign each entire prime power to a bin. The linear residue of the product gives the individual linear residues by CRT, hence the records. The remaining log mass is at least
$$
 jv-\log 2-(1+4C_s)j\log j\ge 3u/2.
$$
Thin to mass $S$ between $e^{3u/2}$ and $2e^{3u/2}$. Product counts are at most $e^L$ and degrees at most $j e^{F(v)}\le e^L$, giving $0<N\le e^{4L}$.

For each retained input take all lifts with $e^{3L}<a\le e^{4L}$, avoiding prime factors of $a$ through $Z=e^{L/C_s}$ and requiring $(a,N)=1$. Shifts are legal since $D/b\le e^L$. On a full dyadic interval $(Y,2Y]$ the progression in shifts has length $Y/b\ge e^{2L}$. Formula (1), omitting primes of $b$, and removal of at most $4C_s$ primes of $N$ above $Z$, leave at least $e^{-22}Y/(bL)$ shifts. The latter removal costs at most $4C_s(Y/(bZ)+2)$. There are at least $L$ full dyadic intervals by starting the first at $e^{3L}$. Thus the mass before merging outputs is at least $e^{-24}S$.

By [the determinant calculation](../round12/typical.md#3-lifting-with-controlled-collisions) a collision forces $a$ to divide a nonzero determinant of size at most $2e^{5L}$. There are at most $2^{6C_s}$ choices per pair by roughness, since the entire part supported above $Z$ has at most $6C_s$ prime factors. There are at most $e^L S$ inputs. The loss in merging is at most $2^{6C_s}S^2 e^{-L}$, leaving mass at least $e^{-25}S\ge e^u$ since $L\ge2u$. Every remaining count has at most $4C_s$ factors and the degree bound follows from $\deg Q\le a+1$ or directly from $\deg Q\le e^L+a/b+1$. For the asserted exact bound $\deg Q\le e^{4L}$, the latter inequality suffices since $b\ge2$.

For a prime $p>Z$ the mass divisible by $p$ before merging is at most $8LS(1/Z+e^{-2L})$, using a dyadic cover with at most $2L$ intervals and at most $Y/(bp)+2$ choices per interval when $p\nmid b$. Primes dividing $b$ contribute zero for this input. Dividing by $e^{-25}S$ gives at most $e^{-u/(2C_s)}$. This completes the finite-range recursion.

## 3. Higher orders after the initial range

Write $k(u)=\lfloor u^{1/50}\rfloor$. At all $u\ge V_0$ require mass at least $e^u$ with representatives distinct at normalized order $k(u)$, log count and log degree at most $F(u)$, at most $4C_s k(u)$ prime factors per count, and inclusion probability at most $e^{-u/(2C_s k(u))}$. Section 2 supplies these requirements on its range.

For $u>Z_*$ set
$$
 v=(\log u)^4,\quad h=k(v),\quad k=k(u),\quad
 j=\lceil(1+100A/h)u/v\rceil,\qquad
 L=jF(v),\quad R=j e^{F(v)},\quad M=100R e^{2L/k},\quad F(u)=L+\log(4M).
$$
Here $h\ge1000A$, $j\ge\sqrt u$ and $\log(400R)\le 2F(v)\le L/k$. Thus $F(u)\le(1+3/k)L$ and
$$
 \frac{F(u)}{u}\le(1+3/k)(1+101A/h)\frac{F(v)}v.
$$
The sum of $1/h$ over the reductions above $Z_*$ is at most $4(\log Z_*)^{-2/25}$, since each $v\le\sqrt u$ and $1/h\le2v^{-1/50}$. By the displayed constants $110A$ times this sum is less than $\log 2$. Hence $u\le F(u)\le Au$, uniformly, without needing the number of reductions as an input parameter.

As in Section 2 sample $j$ independent records at $v$. The shared-prime bound is now $4C_s h j^2 e^{-v/(2C_s h)}<1/2$. Retain coprime collections and merge products through normalized order $h$. Assigning prime powers and forgetting order cost at most $j!j^{4C_s h j}$. For each fixed assignment the product determines all individual cumulants through $h$ modulo one, by [the cumulant calculation](../round13/ledger.md#2-a-product-bound-with-variable-means). Factors from the initial range are already distinguished by their first cumulant modulo one and their count. For a later factor let $L_v,R_v,M_v,j_v$ denote its construction parameters. The [integer ambiguity estimate](../round13/ledger.md) bounds the extra log multiplicity per factor by
$$
 \log M_v+\log 3+100 h^2\log(2R_v)\le4F(v)/h.
$$
Indeed its ratio lies in $[M_v,2M_v]$, the parent width is at most $R_v\le M_v$, and formulas (1) and (2) there imply the first bound directly. For the second use $\log M_v\le3L_v/h$, $\log(2R_v)\le 2L_v/j_v$, $j_v\ge\sqrt v$ and $h\le v^{1/50}$. Exact cumulants and count give the exact moments and thus determine the selected record. Since $(1+4C_s h)\log j+1\le v/h$, the log mass after merging is at least
$$
 jv(1-5A/h)\ge u+50 A u/h. \tag{2}
$$

These products have counts at most $e^L$, degrees at most $R$ and are distinct through order $k+1\ge h$. Lift with $M\le a/b\le2M$. The [short inverse](../round12/inverse.md) gives distinct normalized outcomes at order $k$ including the choice of shift. Indeed $\log R\le L$, $1/(k-1)\le2/k$ and $1/(k+1)\le2/k$. Degrees are at most $4M$ and counts at most $2M e^L$.

Apply (1) with $Z=e^{L/(C_s k)}$ on this shift interval of length $M$, omitting primes dividing $b$ since $a=D+sb$ is already a unit at those primes. Also remove at most $4C_s k$ prime factors of $N$ above $Z$, losing at most $4C_s k(M/Z+2)$ shifts. This leaves at least $e^{-22}M/L$ shifts and hence mass at least $e^{-24}/(bL)$ per input, sufficient by (2) and $\log L\le2\log u$. There are at most $4C_s k$ prime factors in each output count, and the probability of containing any specified prime is at most $e^{26}L(1/Z+1/M)\le e^{-u/(2C_s k)}$ by counting shifts before sieving. This proves the recursion.

At the top $u$ stop just before this last lift. By (2) we have the required mass and order $h=\lfloor(\log u)^{2/25}\rfloor$. The log degree is at most $\log R\le2Av\le Au/h^{3/2}$. This proves the stated input budget.
