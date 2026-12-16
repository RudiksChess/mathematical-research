# From cumulative prime offsets to a power saving

**Rudik Rompich · proof draft for review**

Let $H,T$ count preimages under hare and tortoise on words with multiplicities at most two. Write $D(V)=\sum_{BC=V}H(B)H(C)$, including the two end cuts. Let $S_a$ for a prime $a$ consist of nonzero $D(V)\bmod a$ for $V=Yv$, where $v$ is a fresh maximum, $Y$ is nonempty, $H(Y)T(Y)>0$ and $H(V)=a$. The [spare-root length bound](../round8/upper.md) gives $|V|<2a$. Define
$$
 U(y)=\sum_{a\le y,\ a\ {\rm prime}}\frac{|S_a|}a,\quad
 \rho=\liminf_{y\to\infty}\frac{\log(1+U(y))}{\log y},\qquad
 R(X)=\frac{\log^2 X}{\log\log X}.
$$
All logarithms in this note are natural. A row $\mathcal J_m$ lists distinct tortoise counts of double-occurrence targets with hare count $m$. Say a row succeeds at $c,X$ if it has at least $\exp(cR(X))$ entries, each at least that large.

**Proposed transfer.** For every fixed $0<c<\rho/4$ there exists $\kappa>0$ such that all but $O_c(X^{1-\kappa})$ integers in $(X,2X]$ succeed at $c,X$. In particular failure has relative density zero among primes. The same statement works on a sequence of intervals using a limsup in place of a liminf. The power saving and the cutoff may depend on the slack in the coefficient.

Two changes to [Round 18](../round18/rows.md) matter here. We allow the small primes to come from a lower dyadic interval whose location can vary with $X$. We use prime auxiliaries with the [uniform progression estimate](../../../formalizations/prime-quarter/full/Complete.lean) to improve the exceptional set in [Round 17](../round17/exceptions.md). The argument uses no regularity hypothesis on the sets $S_a$.

## 1. Finding a usable interval

Fix $4c<\theta<\delta<\rho$. Set $t=\log X$, $y=t^{1/\theta}$. Partition primes through $y$ dyadically, then sort each interval into dyadic bins by positive $|S_a|$. Since $U(y)\ge y^{\delta'}$ for some $\delta'>\delta$ eventually, there are $N$ primes in one interval $(z,2z]$ with $H_0$ selected residues each such that
$$
 NH_0/z\ge y^\delta,\qquad z\gg y^\delta,\qquad N\ge y^\delta/2.
$$
Indeed there are $O(\log^2 y)$ bins and $H_0\le2z$, $N\le2z$. Under the limsup assumption take $X=\exp(y^\theta)$ along the good cutoffs. In particular $\log z\asymp\log t$ even if $z$ is much smaller than $y$.

Choose $0<\lambda<1/2$, $0<\epsilon<\min(\lambda,1/2-\lambda)$ with $\theta\lambda(1-\lambda-\epsilon)>c$. Put $r=\lfloor\lambda t/\log z\rfloor$, $Z=X^\epsilon$. For each $r$-subset $I$ use
$$
 A_I=\prod_{a\in I}a=X^{\lambda+o(1)},\qquad
 D_I=\sum_{a\in I}(A_I/a)D(V_a)
$$
where we choose one word per selected residue. For primes $Z<q\le2Z$ put $d_q=(q^2+6q+1)/4$. The event at $(I,q)$ is
$$
 m\equiv qD_I+A_I d_q\pmod{q A_I}
 \tag{1}
$$
for some assignment. All $H_0^r$ classes are distinct and reduced by CRT.

## 2. Distribution of the auxiliary

Sample $q$ with weights $1/(qV)$, $V=\sum_{Z<q\le2Z,\ q\ {\rm prime}}1/q\asymp1/t$. For $1\le g\le Z^{1/4}$ and every unit $u\bmod g$,
$$
 \Pr(q\equiv u\bmod g)=\frac{1+O(Z^{-1/5})}{\varphi(g)}. \tag{2}
$$
Indeed [the estimate used in the leading theorem](../../../formalizations/prime-quarter/PrimeSupply.lean) gives $\psi(v;g,u)=v/\varphi(g)+O(\sqrt v\log^4(gv))$ uniformly. Removing higher powers costs $O(\sqrt v\log^2 v)$ by summing over exponents. Partial summation against $1/(v\log v)$ on $[Z,2Z]$ gives the integral of this weight divided by $\varphi(g)$ with absolute error $O(Z^{-1/2}\log^3 Z)$. The same calculation for $g=1$ normalizes it. This uses the [pinned analytic dependencies](../../../formalizations/prime-quarter/full/RESULTS.md) of the earlier formal proof. The applications here are on paper.

## 3. A second moment with a power saving

Use uniform $m$ in the interval. Write $F(m)$ for the number of successful $(I,q)$, $S=\sum_I H_0^r/A_I$, $\mu=SV$, $w_I=H_0^r/(A_I S)$ and
$$
 G(m)=\sum_I w_I\,\frac{A_I}{\varphi(A_I)}\mathbf1_{(m,A_I)=1}.
$$
Compute expectations first as densities on full periods. Each nonnegative term in the moments below changes by a relative $O(X^{-\eta})$ on the finite interval for some $\eta>0$, since all joint periods are at most $X^{2(\lambda+\epsilon)+o(1)}$. This follows by bounding the remainder by one period of favorable integers, also for a zero density event.

For independent $I,J$ with weights $w$, write $g=(A_I,A_J)$, $j=|I\cap J|$. By CRT both $\mathbb E G^2$ and $\mathbb E FG/\mu$ in the period calculation equal $\mathbb E_{I,J}g/\varphi(g)=1+o(1)$, since (1) is reduced and $r/z=o(1)$. The **same** quantity is retained in both terms. For $\mathbb E F^2/\mu^2$, sample $I,J$ as above, the two auxiliaries independently and the two assignments uniformly. The density ratio is $g(q,q')$ on compatible pairs, zero otherwise.

* If $g\le Z^{1/4}$ and $q\ne q'$, fix $q$ and both assignments. Matching on $g$ requires one unit class of $q'$ since $D_J$ is a unit there. After dropping the inequality on $q'$ with weight $g$, (2) gives at most $(1+O(Z^{-1/5}))g/\varphi(g)$.
* In the same range $q=q'$ requires $q\mid A_I-A_J$ since $4d_q\equiv1\bmod q$. Here $I\ne J$ since $\lambda>\epsilon$, so the difference is nonzero with $O_\epsilon(1)$ prime divisors above $Z$. The total from this diagonal at fixed $I,J$ is at most $O_\epsilon(g\,t^2/Z)$, by summing $gq/(qV)^2$ over those primes.
* For $g>Z^{1/4}$, fixing $I,J,q,q'$ and one assignment leaves at most a fraction $H_0^{-j}$ of matching assignments. Also $\mathbb E(q,q')\le1+1/V$. A prescribed $i$-subset lies in $J$ with probability at most $(2r/(N-r))^i$ by swapping one required prime for an unused one, changing its weight by at most a factor two, and iterating conditionally. Thus this entire range costs at most
$$
 O(t)\sum_{i\ge\lceil\log Z/(4\log(2z))\rceil}^{r}
 \binom ri\left(\frac{4zr}{(N-r)H_0}\right)^i .
$$
The lower limit is $\gg_{\lambda,\epsilon}r$. Including the binomial coefficient the base is $O_{\lambda,\epsilon}(r y^{-\delta})\le t^{1-\delta/\theta+o(1)}$. Since $r\asymp t/\log t$, this is a power saving in $X$.

It follows for some $\eta'>0$ that $\mathbb E(F/\mu-G)^2\ll X^{-\eta'}$. Every $m\le2X$ has at most $l=O(t/\log t)$ distinct pool factors. The same conditional replacement estimate gives
$$
 G(m)\ge (1-2r/(N-l-r))^l=\exp(-o(t))
$$
uniformly, since $N\gg t^{\delta/\theta}$. Hence $F=0$ for at most $O(X^{1-\kappa})$ integers, for instance with $\kappa=\eta'/2$ after shrinking $\eta'$ if necessary.

## 4. Completion and converse

Take one hit. Hold the [auxiliary word](../round8/construction.md) with counts $q,q$ and binary sum $d_q$ fixed. Use the [independent wrap construction](../round10/analytic.md#from-the-tests-to-a-prime-row) at $Q=X/(10r q A_I)$. The initial binary ratio is $O(q+rz)$ by the [length and coefficient bounds](../round9/transfer.md), negligible beside $X/(qA_I)$ since $\lambda+2\epsilon<1$. Each small word and its prefix have tortoise count $X^{o(1)}$ by the balance bound and length $O(z)$. For each multiset of $r$ primes in $[Q,2Q]$, assign them in sorted order and make each small tortoise factor divisible by its assigned prime using fewer wraps than that prime. The residual factors are smaller than $Q$. Equation (1) leaves an integer padding of at least two. Dividing out $q$ recovers the prime multiset from the resulting value by retaining its factors at least $Q$. Binary completion puts these values in the actual double-occurrence row.

Both log size and log cardinality are at least $r\log Q-O(r\log\log Q+r\log r)$, hence at least $(\theta\lambda(1-\lambda-\epsilon)-o(1))R(X)$ since $z\le y$. This proves the transfer.

Conversely, if even one of height or width reaches every fixed $c<1/4$ on $X^{1-o(1)}$ primes in every sufficiently large dyadic interval (for each such $c$), the [inverse argument at a specified scale](../round10/abundance.md#necessity-at-a-specified-scale) gives $\rho=1$. To apply it choose tolerances tending to zero by a diagonal sequence of thresholds. It gives $U(t^{1+\tau})\ge t^{1-o(1)}$ for every fixed $\tau>0$ and all large $t$. Let $\tau$ decrease to zero after taking the liminf. Relative density one among primes through $X$ implies the dyadic hypothesis by the prime number theorem. Together with the leading upper bound, this proves the claimed equivalence for typical primes. It does not infer $\rho=1$ from success on an isolated sequence of intervals.
