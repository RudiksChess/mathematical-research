# Products of starting words in the rectangle construction

This addendum strengthens [the rectangle theorem](rectangle.md). Write $L=\log\log X$. For each fixed integer $r\ge2$, the same conclusion and length bound hold with deletion estimate
$$
 |\{1,\ldots,\lfloor X\rfloor\}\setminus S_X|
 \ll_r X\exp\big(-\gamma_r L(\log L)^r\big)
$$
for some $\gamma_r>0$. We give the pair argument first.

## Pairs

Put $B=\lfloor L\rfloor$. Use as indices the coprime odd pairs $9\le u<v\le\sqrt B$, with $b=uv$. On disjoint alphabets place $W_u$ above $W_v$, concatenate and append a fresh maximum. By the separated cut identity, both series of the new starting word are products of the two original series. Write $b,D,E$ for its first three coefficients and $K=E-D(D+b)/(2b)$ as before. Thus
$$
 D=vD_u+uD_v,\qquad E=vE_u+uE_v+D_uD_v.
$$
In particular $4D\equiv u+v\pmod b$ and $\gcd(D,b)=1$, so the reduced denominator of $K$ is exactly $b$.

The quantity $K/b=E/b-(D/b)^2/2-D/(2b)$ is additive under multiplication of series. Substitution of the original coefficients gives $96K_j/j=j^2+2-3/j^2$. Thus
$$
 96K/b=(u^2+v^2)(1-3/b^2)+4 .
$$
For fixed $b$ this determines $u^2+v^2$ and hence $u+v$, recovering the index. Different $b$ are distinguished by the reduced denominator. All offsets are therefore distinct.

The total index weight $\sum 1/\varphi(4b)$ is $\gg (\log B)^2$. Indeed the harmonic mass $A$ of odd integers through $\sqrt B$ is $\asymp\log B$. The ordered pairs with a common odd prime have mass at most $A^2\sum_{p\ge3}p^{-2}<A^2/2$ by dividing both factors by that prime. Removing entries below nine costs $O(A)$, and ordering the remaining coprime pairs divides their mass by two. Finally $1/\varphi(4b)\ge1/(4uv)$.

The rectangle proof now applies with $J=L(\log L)^2$. Equations (2)–(3) there use the new $D,E,K$ and $F(x)=x^2/(2b)+3x/2+K$. In the length formula for $Q$, replace $d$ by the new starting length $|W_u|+|W_v|+1$. These parameters have polynomial size in $B$, so the uniform estimates persist. The parity difference $F(x+2b)-F(x)=2x+5b$ is unchanged. There are at most $B$ indices. Distinct offsets stay distinct modulo every prime in either range by the same polynomial numerator bound. Thus the reciprocal mass for any missed subset of at least half the weight is $\gg J$ and still $O(L^2)$. The order of inclusion-exclusion and the union bound in the rectangle proof remain valid.

## Any fixed number of factors

Fix $r\ge2$. Now take pairwise coprime odd integers $u_i$ in the ranges
$$
 B^{3^{-i}}\le u_i\le B^{(6/5)3^{-i}},\qquad 1\le i\le r .
$$
For large $X$ these are all at least nine. The product $b=\prod_i u_i$ and the number of tuples are both at most $B^{3/5}$. Join the $r$ starting words by the same operation. Modulo $u_i$, one has $4D\equiv b/u_i$, so the denominator argument is unchanged. Now
$$
 96K/b-2r=\sum_i(u_i^2-3/u_i^2).
$$
The sum determines $u_1$ by rounding its square root to the nearest integer. Indeed the contribution of all smaller squares is $O_r(B^{(4/5)3^{-1}})=o(u_1)$, and the reciprocal terms are bounded. Subtract the recovered summand and repeat, since $\sum_{j>i}u_j^2=O_r(B^{(4/5)3^{-i}})=o(u_i)$ at each stage. This proves injectivity for fixed $b$ and hence for all tuples.

To check the weight, take the fixed product $A$ of all primes through $100r^2$ and restrict each $u_i$ to $1\bmod A$. In a range $[Y,Z]$ above, the harmonic mass is $\log(Z/Y)/A+O_A(1)\gg_r\log B$. For any prime $p>100r^2$, the mass of its multiples in that class is at most
$$
 \frac1p\big(\log(Z/Y)/A+O_A(1)\big),
$$
by writing $u_i=pw$, summing over $w\equiv p^{-1}\bmod A$ in $[Y/p,Z/p]$, and truncating below one if necessary. The relative mass is at most $3/p$ uniformly for large $B$. Hence the excluded proportion from any common prime is at most $9\binom r2\sum_{n>100r^2}n^{-2}<1/2$. The retained weight is $\gg_r(\log B)^r$. As before, all coefficient sizes are polynomial in $B$ for fixed $r$. Take $J=L(\log L)^r$, which is $o(\sqrt{\log X})$ and $o(L^2)$. The same sieve proves the assertion.

Run `python3 pairs.py` beside `rectangle.py` with the same supporting files. The checks are finite arithmetic and inverse-count tests of the construction.
