# A smaller exceptional set by matching the local divisibility conditions

**Rudik Rompich · Round seventeen · proposed proof for review**

This strengthens the [prime-pool second moment](prime-typical.md). Two changes allow pool exponents all the way up to one. We use rough auxiliary integers, so a short inclusion-exclusion gives equidistribution on the shared primes. We also subtract a function of the row index that accounts for its prime divisors. Simply subtracting a constant leaves a variance contribution even in a model with independent uniform unit residues.

## 1. Statement

Let $t=\log X$, $R(X)=t^2/\log t$, $D=\sqrt{t\log t}$. Fix $0<\theta<\delta\le1$. At $y=t^{1/\theta}$ suppose there are $N=y^{1-o(1)}$ primes in $(y,2y]$ with at least $y^{\delta-o(1)}$ eligible offsets each, as in [the inventory definition](prime-transfer.md). For any fixed $c<\theta/4$, $c>0$, outside
$$
 O\big(X\exp(-bD)\big) \tag{1}
$$
integers $m\in(X,2X]$ the set $\mathcal B_m\subseteq\mathcal J_m$ contains at least $\exp(cR(X))$ distinct values each at least that large, for some fixed $b>0$. This holds on every sequence of scales with the given pool.

In particular let $\beta_-=\liminf\log(1+W(y))/\log y$. The [power argument](power.md) gives $\beta_->0$. The [prime transfer](prime-transfer.md) supplies these pools for every $\delta<\beta_-/(4+3\beta_-)$ at all large scales. Thus any
$$
 0<c<\frac{\beta_-}{16+12\beta_-}
$$
works in (1). In particular the **same** $c$ works for every power of $\log X$ in the older exceptional-set bound. To cover $1\le m\le X$ with $R(X)$ on the right, use a little slack in $c$, discard $m<X\exp(-D)$ and sum dyadic estimates, decreasing $b$. Uniformly on the retained intervals the ratio of scales $R$ tends to one. The prime number theorem gives relative density one on primes.

The [planar refinement](prime-colors.md) raises the admissible coefficient to every $0<c<\beta_-/12$ by supplying the same pool hypothesis up to $\delta<\beta_-/3$. It has its own proof of the pool estimate.

For the [prime-pool exponent $\gamma$](../round14/quarter.md) on subsequences, this also gives the coefficient $c<\gamma/4$ on a corresponding sequence of intervals, even if $\gamma>2/3$. Together with the inverse upper bound there, $\gamma=1$ is equivalent to simultaneous attainment of the limiting quarter on a relative-density-one subset of primes along some sequence of dyadic intervals. Indeed for the forward direction take a diagonal sequence with $c\uparrow1/4$, and for the converse even $X^{1-o(1)}$ such primes imply $\gamma=1$. We do not establish $\gamma=1$.

## 2. Events and auxiliary counts

Choose $0<\lambda<1/2$ and $0<\epsilon<\min(\lambda,1/2-\lambda)$ such that $\theta\lambda(1-\lambda-\epsilon)>c$. Take $r=\lfloor\lambda t/\log y\rfloor$, and after decreasing $\delta$ a little while keeping it above $\theta$, retain $H=\lfloor y^\delta\rfloor$ offsets at each prime. The letter $H$ here denotes the number of choices. For each $r$-subset $I$ of the pool and assignment of offsets write
$$
 A_I=\prod_{a\in I}a,\qquad D_I=\sum_{a\in I}(A_I/a)D_a ,
$$
where $D_a$ is the actual linear coefficient of a chosen representative. Then $D_I$ is a unit modulo $A_I$. We have $A_I=X^{\lambda+o(1)}$ uniformly.

Put $Z=X^\epsilon$, $T=e^D$. Take **all** integers $q\in(Z,2Z]$ free of prime factors at most $T$. All are odd and coprime to all $A_I$ for large $X$. For every such $q$ the [standard construction](../round8/construction.md) has count $q$, binary sum $d_q=(q^2+6q+1)/4$, a unit modulo $q$, and positive tortoise count $q$. Our event at $(I,q)$ is the union over assignments of
$$
 m\equiv q D_I + A_I d_q\pmod{q A_I}. \tag{2}
$$
The $H^r$ classes are distinct by CRT.

Write $V=\sum_q1/q$ over these auxiliary integers and sample them with weights $1/(qV)$. We use
$$
 V\gg t^{-1},\qquad
 \Pr(q\equiv u\bmod g)=\frac{1+O(e^{-b_1D})}{\varphi(g)}
 \quad ((u,g)=1) \tag{3}
$$
for every divisor $g$ of a pool product with $g\le Z^{1/2}$, including $g=1$, and some $b_1>0$.

To see this take any subinterval of $(Z,2Z]$ of length $L$. Sieve the progression by primes up to $T$ outside $g$. Each squarefree divisor $d$ in inclusion-exclusion contributes $L/(gd)+O(1)$. Use both Bonferroni truncations at adjacent integers near $\epsilon t/(10D)$. The sum of reciprocal primes through $T$ is $O(\log t)$, and the product $P_T=\prod_{p\le T}(1-1/p)$ is $\gg1/\log T$ by [the elementary product bound](rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff). The factorial tail at order $l\sim\epsilon t/(10D)$ is at most $(O(\log t)/l)^l\le e^{-b_2D}$ for some $b_2>0$. The rounding error is at most $O(T^{l+2})=O(Z^{1/4})$. Hence the count is
$$
 \frac{L}{\varphi(g)}P_T + O\left(\frac Zg e^{-b_3D}\right)
$$
uniformly. Partial summation gives (3), absorbing polynomial factors in $t$ by reducing the exponent.

## 3. The second moment to subtract

Give $m$ the uniform distribution on integers in $(X,2X]$. Let $F(m)$ count successful pairs $(I,q)$ and put
$$
 S=\sum_I H^r/A_I,\qquad \mu=SV,\qquad
 w_I=\frac{H^r/A_I}{S},\qquad
 G(m)=\sum_I w_I\,\frac{A_I}{\varphi(A_I)}\,\mathbf1_{(m,A_I)=1}.
$$
The coefficients $w_I$ are probabilities. For $I,J$ independently sampled with these weights put $g=(A_I,A_J)$, $j=|I\cap J|$. The reference second moment is
$$
 \mathcal M=\mathbb E_{I,J}\frac{g}{\varphi(g)} .
$$
It is bounded since $r/y=o(1)$. In the exact CRT model both $\mathbb E G^2$ and $\mathbb E(FG)/\mu$ equal $\mathcal M$. Indeed a shared prime has both unit tests imposed only once. A fixed class of (2) is already a unit there, and all primes of $J$ outside $I$ are independent of that class. The finite interval changes either expectation by $O(X^{-\eta})$ for some $\eta>0$, since all joint periods are at most $X^{2(\lambda+\epsilon)+o(1)}$. More explicitly the count of any periodic event on the interval differs from its density times the interval size by at most the number of favorable classes in a period, giving this relative error for each event before summing. This also applies to the nonnegative terms of the second moment of $F$.

We prove
$$
 \mathbb E F^2/\mu^2\le\mathcal M+O(e^{-b_4D}). \tag{4}
$$
In the CRT calculation choose $I,J,q,q'$ independently with the weights above, and choose both assignments independently and uniformly. Write $h=(q,q')$. The ratio of the joint density to the product density for these individual classes is $gh$ if compatible, zero otherwise. For fixed $I,J,q,q'$ a necessary condition is $h\mid A_I-A_J$, since $4d_q\equiv4d_{q'}\equiv1\bmod h$. Also the fraction of compatible assignments is at most $H^{-j}$ by matching the two choices on each shared prime.

### Large shared product

For $g>Z^{1/2}$ ignore the condition on $h$. Its expectation is $O(t^3)$ since
$$
 \mathbb E h\le\sum_{d\le 2Z}d\,\Pr(d\mid q)^2
 \ll V^{-2}\sum_{d\le 2Z}1/d.
$$
Here counting multiples gives $\Pr(d\mid q)\ll 1/(dV)$. For fixed $I$, a specified $i$-subset of $I$ belongs to $J$ with probability at most $(2r/(N-r))^i$, by replacing one element at a time in the weighted sets as in [the earlier overlap estimate](prime-typical.md#2-controlling-the-total-overlap). Thus, with $j_0=\lceil\log Z/(2\log(2y))\rceil\gg_\epsilon r$,
$$
 \mathbb E\left[\frac{g}{H^j}\mathbf1_{g>Z^{1/2}}\right]
 \le\sum_{i\ge j_0}\binom ri
 \left(\frac{4yr}{(N-r)H}\right)^i
 \le X^{-\eta'}
$$
for some $\eta'>0$. Indeed each base after bounding the binomial coefficient is at most $t^{1-\delta/\theta+o(1)}$ and $j_0\gg t/\log t$. An empty tail is harmless. This also covers identical pairs of products if their common product is large.

### Small shared product

For $g\le Z^{1/2}$ and $h=1$, fix $q$ and both assignments. Compatibility requires $q'$ in one unit class modulo $g$ by (2). Dropping $h=1$ **after** replacing the density factor by $g$ gives the upper bound $(1+O(e^{-b_1D}))g/\varphi(g)$ by (3).

For $h>1$, we may and do choose $\epsilon<\lambda$, so $g\le Z^{1/2}$ implies $I\ne J$. Write $M=|A_I-A_J|>0$. Sum over all divisors $d>1$ of $M$ with $d\le 2Z$ and least prime factor above $T$. It suffices to count $d\mid q,q'$ with the compatibility condition modulo $g$ and weight $gd$, since $d=h$ is included. Conditional on $q$ and the assignments, the probability for $q'$ is $O((1/(gd)+1/Z)/V)$ by CRT, as $(g,d)=1$. Including the cost of $d\mid q$ gives a bound
$$
 \ll V^{-2}\sum_d (1/d+g/Z)
 \ll V^{-2}\big(O(t/T)+Z^{-1/2}X^{o(1)}\big).
$$
For the reciprocal sum use $\prod_{p\mid M,\ p>T}(1-1/p)^{-1}-1\ll t/T$ since $M\le X$. For the number of divisors use the elementary $X^{o(1)}$ bound, obtained by bounding $\nu+1\le p^{\varepsilon'\nu}$ for all sufficiently large primes at each fixed $\varepsilon'>0$, then paying powers of $\log X$ for the finitely many others. This finishes (4).

## 4. Lower tail and completion

We have $\mathbb E(F/\mu-G)^2\ll e^{-b_5D}$. The probability that $m$ is divisible by at least $l=\lceil D\rceil$ distinct pool primes is at most
$$
 2\binom Nl y^{-l}\le 2(2e/l)^l
$$
by counting multiples directly. Otherwise the probability that a random $I$ avoids all these divisors is at least $(1-2r/(N-l-r))^l=\exp(-o(D))$, using the same replacement estimate successively in the reduced pools, since $l+r=o(N)$. Thus $G(m)\ge\exp(-o(D))$ outside a negligible set. Applying the second moment to $F=0$ proves (1) for the existence of a successful pair.

Finally hold the auxiliary word fixed in (2). Use the [prime multiset argument](../round10/analytic.md#from-the-tests-to-a-prime-row) on the $r$ other factors with scale $X/(10r q A_I)$. The initial binary ratio is $O(q+r y)$, negligible since $\lambda+2\epsilon<1$. The wraps increase it by twice the sum of the chosen wrap parameters, leaving a legal integral final padding by (2). The positive tortoise counts on each small factor and its truncated prefix are $X^{o(1)}$ by their polynomial-in-$t$ lengths and the [balance bound](../round8/upper.md). Thus after dividing out the fixed auxiliary count each product identifies its multiset of assigned large primes, as the remaining cofactors are smaller than each such prime. The minimum log size and log cardinality are at least $(\theta\lambda(1-\lambda-\epsilon)-o(1))R(X)$, as claimed.
