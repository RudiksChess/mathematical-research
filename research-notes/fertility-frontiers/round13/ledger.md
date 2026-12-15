# How much information is lost by taking cumulants modulo one?

This is a finite bound for the ambiguity in [round twelve's product problem](../round12/inverse.md#why-a-product-needs-another-argument). It separates one cost for the integer part of a mean from much smaller costs for all the other cumulants. It applies to ordinary lifts without a coprimality assumption on the parent or child.

## 1. A bound independent of the large shift after fixing the mean

For a polynomial $P$ with nonnegative integral coefficients, draw an exponent according to the coefficients divided by $b=P(1)>0$. Write $Z$ for that exponent after a nonnegative integral shift $s$. Assume the support lies in an interval of width at most $R\ge1$. Write
$$
 U(z)=\frac{z^2(z^sP(z)-b)}{z-1},\qquad a=U(1),\qquad m=\mathbb E Z=a/b.
$$
For the child $U$ let $c_j$ be the $j$th derivative at zero of $\log(U(e^v)/a)$. Thus $c_1$ is its mean. Fix $k\ge2$, a positive count $a$, the **exact** $c_1$, and the residues $c_j\bmod1$ for $2\le j\le k$. Assume $m\ge R$.

**Claim.** Among all these lifts the number of possible exact lists $(c_1,\ldots,c_k)$ is at most
$$
 B_k(R)=\prod_{j=2}^k\left(1+\left\lfloor\frac{5(2R)^j}{j+1}\right\rfloor\right).
 \tag{1}
$$
In particular $\log B_k(R)=O(k^2\log(2R))$, independently of the child count and the shift. Only the width of the **parent** occurs here.

**Proof.** Compare two children $U,V$ with their first $j-1$ cumulants equal, $j\ge2$. Use $b,c$ for the parent counts and $Z,W$ for their shifted exponent variables. Order them so $m=a/b\ge n=a/c$. By the ordinary mean formula,
$$
 2c_1-3=m+\operatorname{Var}(Z)/m=n+\operatorname{Var}(W)/n.
$$
Since both variances are at most $R^2/4$ by comparison with the midpoint, $0\le m-n\le R^2/(4n)\le R/4$. Both supports therefore lie within $2R$ of $m$.

Set $\Delta=c_j(U)-c_j(V)$. The equality of lower cumulants gives
$$
 U(e^v)-V(e^v)=a\Delta v^j/j!+O(v^{j+1}).
$$
Multiplying by $(e^v-1)e^{-2v}$, the difference of the two shifted parent series, after subtracting their constant values at $v=0$, is
$$
 b(\mathbb E e^{vZ}-1)-c(\mathbb E e^{vW}-1)
 =a\Delta v^{j+1}/j!+O(v^{j+2}).
$$
Multiply again by $e^{-mv}$ and read the derivatives of orders $j$ and $j+1$. This gives
$$
 |b-c|m^j\le (b+c)(2R)^j,\qquad
 (j+1)a|\Delta|\le (b+c)(2R)^{j+1}+|b-c|m^{j+1}.
$$
Here $(b+c)/a=1/m+1/n\le2/R$ and $(b+c)m/a=1+m/n\le9/4$. For the stated constant use the sharper common radius $5R/4$ in **both** inequalities. Then
$$
 (j+1)|\Delta|\le (5R/4)^j(5/2+9/4)\le 5(2R)^j.
$$
Each possible next cumulant is in the same coset of the integers. Its diameter gives the corresponding factor in (1). Multiply along successive prefixes of exact cumulants. This proves the claim.

## 2. A product bound with variable means

Suppose the allowed ratios for a fixed child count $a$ lie in an interval of length $L$, all at least $M\ge R$. Even when only $c_1\bmod1$ is known, the number of exact means is at most
$$
 D=1+\lfloor L/2+R^2/(8M)\rfloor. \tag{2}
$$
This follows immediately from the mean formula. In particular, if $L\le1$ and $M>R^2/4$, one mean is possible.

Use many such children as factors with a **known** list of pairwise coprime child counts $a_i$. A product through normalized order $k$ determines the fractional parts of every individual cumulant through order $k$. Indeed the logarithmic derivatives add, and $a_i^j c_j(U_i)$ is an integer by the moment-cumulant recurrence. Multiplication by $(\prod_i a_i)^j$, followed by reduction modulo $a_i^j$, recovers this integer modulo $a_i^j$. A shift in the product changes only the first cumulant by an integer.

Consequently a product class has at most
$$
 \prod_i D_i B_k(R_i) \tag{3}
$$
preimages in **exact child truncations** through order $k$. When $b_i\le x_i$ and $M_i^{k+1}>2x_i(2R_i)^{k+1}$, the same bound holds for tuples of padded parent truncations through order $k+1$. To see this, take two children with the same exact list through $k$. The preceding centered-moment argument at $j=k+1$ gives $|b-c|m^{k+1}\le2x_i(2R_i)^{k+1}$. Thus $b=c$ and the lift identity determines the padded parent truncation through order $k+1$. Changes between $u$ and $v$ preserve the order since $u=1-e^{-v}$ has nonzero linear term.

For an unknown partition of the product count into $r$ coprime factors, one may first pay at most $r^{\omega(\prod_i a_i)}$ choices, assigning each prime power intact. This extra cost is separate from (3).

## 3. Scope

The count in (3) concerns truncations, so it does not bound the number of unrestricted histories realizing one such truncation. On the other hand, on inputs chosen one per normalized order-$(k+1)$ class, the count applies directly to the tuple of representatives and shifts. The recovered exact padded jet determines the original normalized class, and the child count determines the shift for its chosen representative.

Naively bounding each $c_j$ using child degrees of order $M$ would charge $O(k^2\log M)$ in the logarithm. For narrow parents (1)–(2) replace this by just $\log M+O(k^2\log(2R))$ when the ratios lie in $[M,2M]$. The remaining $\log M$ is important. Restricting all ratios to a unit interval would itself lose reciprocal weight in the lift construction. At a scale $M$ comparable to $x^{1/(k+1)}$ this cost can accumulate harmonically over consecutive orders. Thus this estimate alone does not remove the iterated-logarithm loss.

## 4. Recovering the integer part from a divisor

Here is a different bound for the first cumulant. It is useful when each parent has only two distinct exponents or when the interior sum below takes few values. Assume the padded parent exponents are positive integers and write $j,j+d$ for their actual minimum and maximum, where $1\le d\le R$. Write $p_l$ for the multiplicity at $j+l$ and define
$$
 E_*=\sum_{l=0}^d p_l l(d-l),\qquad S_2=\sum_{l=0}^d p_l(j+l)^2.
$$
This $E_*$ measures the contribution of the interior exponents. It is unchanged by padding.

The linear sum $D'$ of the child satisfies $2D'=S_2+3a$. Indeed each padded exponent $z^u$ contributes the exponents $2,\ldots,u+1$. Thus the child record supplies $r=2D'\bmod a=S_2\bmod a$. Moreover
$$
 j<S_2/a<j+d
$$
by weighting each exponent proportionally to its value and using both positive endpoints. Write $S_2=a(j+i)+r$, $0\le i<d$. Summing the identity
$$
 (j+l)^2+j(j+d)+l(d-l)=(2j+d)(j+l)
$$
gives the factorization
$$
 \boxed{(j+d)(a-bj)=ai+r+E_*>0}. \tag{4}
$$
In particular, once $d,i,E_*$ are given, the endpoint $j+d$ is a divisor of a known positive integer. Every candidate endpoint determines $j$, then $b$ by (4), and the exact child mean $(j+i+r/a+3)/2$.

Suppose for each $d$ the set of possible $E_*$ has size at most $J$. The first-cumulant ambiguity in (2) can be replaced by the **smaller** of that bound and
$$
 J\frac{\lfloor R\rfloor(\lfloor R\rfloor+1)}2
 \max_{1\le v\le aR}\tau(v).
 \tag{5}
$$
Indeed $a-bj=\sum_l p_l l$, and $(j+d)l\le d(j+l)$ gives $(j+d)(a-bj)\le da$. Sum the divisor bound over the $d$ possible indices and the allowed widths. If width zero is admitted as well, a monomial gives $a=bj$, so one can add $\tau(a)$.

For **two-point supports** $E_*=0$. Once the endpoints and $b$ are known the multiplicity at $j+d$ is $(a-bj)/d$, so (5) with $J=1$ bounds the number of distinct padded polynomials using just the child count and linear residue. If $R=a^{o(1)}$ this is $a^{o(1)}$. The same conclusion about the number of means holds if there are at most $a^{o(1)}$ interior terms counted with multiplicity, since then $E_*=a^{o(1)}$ or zero.

### Even an affine function of the unknown mass suffices

Fix the child count and residue. Suppose that for each $d$ the interior sum satisfies one of at most $J$ relations
$$
 Q E_* = A b + C, \qquad Q\ge1,
$$
with integral parameters of size $a^{O(1)}$. The list of relations must be given independently of the unknown $j,b$. Thus one may also allow a term proportional to the known $a$ on the right. If $R,J=a^{o(1)}$, there are still at most $a^{o(1)}$ possible exact means. For example the interior terms may have multiplicities given by fixed rational proportions of the mass up to bounded errors. Their aggregate rounding error in $E_*$ then costs $O(R^3+1)$ possibilities when the proportions have a bounded common denominator.

Indeed put $u=Qa$, $v=Qa(d-i)-Qr-C$, $f(j)=Qj(j+d)+A$. By (4),
$$
 b f(j)=uj+v.
$$
At most one positive index $j$ has $f(j)=0$. Otherwise use the identity
$$
 K:=Qv^2-Qduv+Au^2
   =u^2 f(j)-Q(uj+v)(u(j+d)-v).
$$
If $K\ne0$, then $f(j)$ is a signed divisor of $K$. Strict increase of $f$ on positive indices gives at most $2\tau(|K|)$ choices. If $K=0$, cancel $f(j)$ to get $u^2=Qb(u(j+d)-v)$. The last factor is a positive divisor of $u^2$ and again determines $j$. The divisor arguments are all at most polynomial in $a$, and $j,i,r$ determine the mean. Summing over $d,i$ and the given relations proves the assertion. Unlike counting the exact values of $E_*$, this allows $E_*$ to vary through many values as $b$ changes.

For general large products the possible interior sums need not be few by any estimate proved here. Formula (5) therefore gives a sufficient statistic for controlling the remaining ambiguity, without establishing an improvement of the all-depth recursion.

## 5. Verification

Run `python3 ledger.py` in this directory. The [checks](ledger.py) use exact rational cumulants, including pairs constructed using finite differences at orders two through seven, and check the endpoint factorization and both cases of the affine divisor argument. See the [recorded output](ledger.txt). The polynomials in these tests are formal inputs and need not all come from words.

[Ledger.lean](Ledger.lean) proves (4), its divisibility and positivity, recovery of the mass and uniqueness of the two-point multiset for fixed endpoint data. The [Lean guide](lean.md) specifies the scope.
