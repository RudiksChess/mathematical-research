# Coprime cut polynomials with side factors

Proposed proof for review. The [restricted path proof](sieve.md) and this argument arose in parallel. Here we allow joins with many additional factors, which can themselves vanish modulo small primes. We also give an elementary final step so this proof can be read independently of prime-distribution estimates.

**Theorem.** For all sufficiently large $y$ there are $\gg y^{7/5}$ distinct hare cut polynomials from words with multiplicities at most two, $H\le y$, $T>0$, **$\gcd(H,D)=1$**, and a unique final maximum after a nonempty hare- and tortoise-positive prefix. Here $D$ is the binary hare cut sum. The final words have length below $2H$. In the smaller family of [the census](../round10/testable.md) with no side factors the same argument gives $\gg y^{57/50}$ coprime paths.

This strengthens the count in [the polynomial construction](../round10/polynomials.md) by retaining coprimality, at the expense of the logarithmic length bound. It does not count distinct pairs $(H,D\bmod H)$ or give a positive proportion of all paths. The coprime paths in the second claim belong to the family in the collision conjecture.

## 1. A random walk on polynomials

Use $z=1/(1-u)$ and write the hare cut series as $P(z)$. Then $H=P(1)$, $D=P'(1)$. Put
$$
 L(f)=z^2(f(z)-f(1))/(z-1),\qquad K=z-1+z^{-1},\qquad B_j=L(z^j).
$$
Use the starting polynomial $P_0=L(B_4)$. For $1\le i\le n$ take independent steps of the form
$$
 M_i=z^{s_i}K^{d_i}R_i,\qquad P_i=L(M_i P_{i-1}),\qquad
 R_i=\prod_{2\le j\le24,\ j\ne6} B_j^{m_{ij}} .
$$
The allowed indices are $0\le m_{ij}\le4$, $0\le s_i\le96$ and $d_i=0$ with $s_i\ne1$ or $d_i=1$ with $s_i\ge1$. These give actual words, all polynomials $P_i$ are monic with nonnegative coefficients, and distinct histories give distinct polynomials by [the decoding proof](../round10/polynomials.md). Monicity also follows immediately by taking highest degrees. In the restricted version take $R_i=1$ always. The base $L(B_4)$ then means the initial ordinary operation on $z^4$ and a further ordinary operation with shift zero.

At $z_0=20/19$, put
$$
 w=(20z_0+d z_0^2/20)z_0^s R(z_0).
$$
The evaluation inequality gives $P_i(z_0)\le w_i P_{i-1}(z_0)$. All degrees are $O(n)$ and all coefficient sums are $\exp(O(n))$. For a prime $p$ define
$$
 e_p=\operatorname{ord}_{z=1}(R\bmod p)
     =\sum_j m_j(p^{\nu_p(j)}-1).
$$
Indeed $B_j=z^2(z^j-1)/(z-1)$ and in characteristic $p$ the numerator factor $z^j-1$ vanishes to order $p^{\nu_p(j)}$.

For the larger family choose each step with probability $w^{-7/5}(9/10)^{e_2}/Z$ with $Z$ the normalizing sum. The [rational certificate](survival.py) verifies
$$
 Z>0.95,\qquad 0.91<\mathbb E e_2<0.94,\qquad
 \max_{p\ {\rm odd}}\mathbb E e_p<0.81 .
$$
Thus $Z>(9/10)^{\mathbb E e_2}$, already using exponent $0.9$ on the right. This small bias against powers of two is useful because each lift can consume only one vanishing coefficient. In the restricted version use $w^{-57/50}/Z$ with $Z>1.02$ and $e_p=0$.

In both versions, writing $\sigma$ for the corresponding exponent and $\mathcal H$ for the entropy of one step in natural units, we have
$$
 \mathcal H=\sigma\mathbb E\log w+\log Z-\mathbb E e_2\log(9/10)
 >\sigma\mathbb E\log w . \tag{1}
$$
Given the full sequence of $R_i,d_i$, the shifts remain independent. Each has point masses bounded by some fixed $\rho<1$ and assigns a fixed positive minimum probability to both 2 and 3. In particular, for any interval of $h$ shifts the largest point mass of their integer sum is $O(h^{-1/2})$. To see this, extract from each distribution the same positive mixture weight on a fair choice between 2 and 3. Except with exponentially small probability a positive fraction of those coins are used. Condition on the remaining choices and apply the central binomial coefficient bound.

## 2. Deterministic drift between nonzero evaluations

Put $B=\lceil(\log n)^2\rceil$. With probability $1-o(1)$ the side factors satisfy
$$
 \sum_{i\in I}(1-e_{i,p})\ge |I|/25
 \quad\text{for every interval }I\text{ of length at least }B
 \text{ and every prime }p. \tag{2}
$$
This follows by a bounded-variable exponential tail estimate and a union bound over the at most $n^2$ intervals and the primes up to 24. For example, for small fixed $t>0$, boundedness and the mean bound give $\mathbb E\exp(t(e_{i,p}-.96))<1$ by Taylor expansion, which gives the estimate by Markov. Condition on any such side factors and any modes from now through Section 4.

For a fixed prime let $v_i$ be the vanishing order of $P_i$ at 1 modulo $p$. It is finite by monicity. Call $i$ an active step when $h_i=(M_iP_{i-1})(1)\ne0$ modulo $p$. This is known before $s_i$ is drawn. At every inactive step,
$$
 v_i=v_{i-1}+e_{i,p}-1. \tag{3}
$$
In particular the location of the next active step after any observed history is deterministic until the next shift at an active step. At an active step the new order may be large. We bound the probability of such events uniformly over **all** primes.

## 3. A rational function forced by a large order

Write $a=(z-1)/z^2$. Fix an observed prefix through $l$, and let $t>l$. In $\mathbb F_p(z)$ we have
$$
 P_l=\sum_{i=l+1}^t \frac{h_i a^{i-l-1}}{M_{l+1}\cdots M_i}
     +\frac{a^{t-l} P_t}{M_{l+1}\cdots M_t}. \tag{4}
$$
All the $M_i$ are polynomials with degrees bounded by an absolute constant $D_0$ (take $D_0=2000$). Choose an integer $C_0=100(D_0+5)$. For a large threshold $k$ let $J=\lfloor k/C_0\rfloor$. Allow any $t-l\le 2J$ with $v_t\ge k$. The last term has order at least $k-2JD_0>0.9k$. The sum in (4) is rational with numerator and denominator degrees at most $2J(D_0+3)$ by using a common denominator. Consequently that sum is unique for a fixed $P_l,p,k$, even when the terminal time and shifts vary. Cross multiplication of two candidates gives a polynomial of degree below $0.1k$ vanishing to order above $0.9k$.

There are two useful consequences.

* **Forced sums.** If there is an active step, the rational sum is nonzero. Its leading degree at infinity is
$$
 -(i-l-1)-\sum_{j=l+1}^{i}(s_j+d_j+\deg R_j)
$$
for the *first* active step $i$. All later nonzero terms have strictly smaller degrees. Thus when $i$ is known, the ordinary integer sum of the shifts up to and including $i$ is forced. This works even in small characteristic. Given all those shifts, subtract the term and repeat at the next active step. In particular the conditional probability of a qualifying continuation with at least $B$ active steps in a fixed window is at most $\rho^B$. Expose shifts sequentially. At each of the first $B$ active steps at most one value for that shift is compatible with the forced rational function, and the stopping indices are known before drawing the shift.
* **Candidate primes.** For windows of length at most $J$ ending at an active $t$, all possible primes come from one nonzero integer determined before exposing the window. To see this, use the common polynomial
$$
 Q=z^{(96+2)J}\prod_{i=l+1}^{\min(n,l+J)}
            (z^2-z+1)^{d_i} R_i.
$$
It clears all denominators in the sum in (4), giving a polynomial of degree at most $(2D_0+110)J<k/2$. The remainder after multiplication vanishes to order at least $k$. Thus every candidate prime divides
$$
 [x^{\lfloor k/2\rfloor}]\, Q(1+x)P_l(1+x).
$$
The polynomial here has strictly positive coefficients from degree zero to its degree over the integers. This uses $z^2-z+1=1+x+x^2$ and the nonnegative coefficients of $P_l,R_i$. If its degree were smaller than $\lfloor k/2\rfloor$, the cleared identity would hold exactly modulo $p$. That is impossible since $P_l$ is monic of positive degree and the sum in (4) has degree at infinity at most zero. Otherwise the indicated coefficient is positive and at most $\exp(O(n))$ for $k\le n$. There are $O(n)$ candidate primes.

## 4. Excluding chains of large orders

Here are details of the stopping-time argument. Put $k_0=\lceil n^{1/4}\rceil$ and use 40 successive reductions
$$
 J_j=\lfloor k_j/C_0\rfloor,\qquad
 H_j=\lfloor J_j/(2B)\rfloor,\qquad k_{j+1}=\lfloor H_j/25\rfloor
 \quad(0\le j<40).
$$
Every threshold and window length used is $n^{1/4-o(1)}$ as $n\to\infty$. These bounds are asymptotic with very large onset.

For each threshold $k_j$, $0\le j<40$, consider an active $t$ with $v_t\ge k_j$. Look at the last $J_j$ steps ending at $t$, or all steps to date if fewer. Over all choices of $t,j$ and candidate primes the probability of any such window with at least $B$ active steps is $O(n^2\rho^B)=o(1)$ by Section 3, conditioning on the corresponding prefix in each summand. A window starting at the beginning with fewer than $J_j$ steps cannot qualify for large $n$. Indeed $\deg P_t\le\deg P_0+(D_0+1)t<k_j$ there.

Otherwise there is a run of at least $H_j$ inactive steps immediately before some active step $g$ of the window. This follows by partitioning into the at most $B$ runs ending just before the active steps, including any initial fragment. Let $i<g$ be the preceding active step in the whole path. Such an $i$ exists because (2)–(3) forbid $H_j$ initial inactive steps starting with bounded $v_0$. Again by (2)–(3),
$$
 v_i\ge (g-i-1)/25\ge k_{j+1}.
$$
Moreover $t$ is one of the first $B$ active steps after $i$, and $t-g\le J_j$. Thus a high active step at level zero produces a backwards chain through level 40, unless the exceptional many-active-step event occurred.

We now count those chains **forwards**. Choose the earliest index at level 40 and its prime. For each index the candidate list from Section 3 at threshold $k_{40}$ is measurable before that index and has size $O(n)$. Condition through the index and retain only qualifying primes. In each of the 40 links from $i$ to $t$ specify the rank of $t$ among the next active steps, at most $B$ choices. The next active index $g$ is determined given the history at $i$, by (3). If the run is too short or $g$ does not exist, this link is impossible.

Otherwise expose through $l=g-H_j-1$. The putative end $t$ lies within $2J_j$ steps of $l$, and $g$ is the first active step after $l$. By Section 3 a single value is forced for $\sum_{r=l+1}^g s_r$ even though the location of $t$ may depend on subsequent random choices. The conditional chance is $O(H_j^{-1/2})$. For a specified rank the new endpoint $t$ is a stopping time. Conditioning there and iterating multiplies the bounds. The entire probability is therefore at most
$$
 O(n^2) B^{40}\prod_{j=0}^{39} O(H_j^{-1/2})
 =n^{2-40/8+o(1)}=o(1).
$$
Consequently with probability $1-o(1)$ there is no active step of order at least $k_0$ for any prime. During a following inactive run the order can increase by at most $D_0 B$ by (2). In particular $\max_p v_n\le 2k_0$ with probability tending to one.

## 5. Restoring coprimality by elementary sieving

Write $G=H+Du+Eu^2+\cdots$ at the current word. Use an ordinary step with shift $s\ge2$, so $H'=D+sH$ and
$$
 2HD'=(H')^2+3HH'+N,\qquad N=2HE-D(D+H)>0.
$$
Here $N$ is $H^2$ times the variance of the exponent in the nonmonomial polynomial $P$, using its normalized coefficients. At a prime with positive current order, the order drops by exactly one. At a prime of order zero, to preclude new order at least two it suffices for every $p\mid 2N$ with $p\nmid H$ to avoid the one shift class $D+sH\equiv0\bmod p$.

Take $2k_0$ such steps. We explain the uniform size bound for the shifts. Put $m=\lceil(\log n)^2\rceil$, $X=\lceil\exp((\log n)^4)\rceil$. At each step the current polynomial has degree at most $O(n)+2k_0(X+1)$ if earlier shifts were at most $X$. The count increases at most by the preceding degree plus $X$ as a multiplicative factor, by $D/H\le\deg P$. Thus $\log H=O(n)$ throughout, with additional cost $O(k_0(\log n)^4)=o(n)$, and $\log(2N)=O(n)$.

There are $O(n)$ forbidden primes. First impose the restrictions for primes through $n^3$. Their surviving density in a full period is at least $\exp(-O(\log n))$, since the sum of their reciprocals is at most the harmonic sum through $n^3$. Count shifts in $[2,X]$ by inclusion-exclusion through the largest odd order at most $m$, a lower bound by Bonferroni. The tail in the density is bounded by $\sum_{j\ge m}(1+3\log n)^j/j!=n^{-\omega(1)}$ and the CRT rounding error is $\exp(O(m\log n))=X^{o(1)}$. For clarity, a stronger elementary density bound here is $\gg1/\log n$. Indeed for $\delta=1/\log(n^3)$, the log ratio of $\prod_{p\le n^3}(1-1/p)^{-1}$ to its counterpart at $1+\delta$ is $O(\delta\sum_{p\le n^3}\log p/p)=O(1)$ by the elementary Chebyshev bound and partial summation. The counterpart is at most $\zeta(1+\delta)\le1+1/\delta$. The larger forbidden primes remove $O(n(X/n^3+1))$ shifts, leaving a valid choice. Alternatively, the same argument can sieve through $n^3$ using the [fundamental lemma](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf).

After these steps every order is at most one, exactly the desired coprimality. Each shift can be chosen deterministically, and all final steps have empty side products and ordinary mode. The decoding argument permits arbitrary such shifts. Equal outputs imply equal original length-$n$ histories by reversing the prescribed number of steps.

## 6. Size of the surviving family

Let $\ell=\mathbb E\log w$. For any sufficiently small fixed $\epsilon>0$, with probability $1-o(1)$ the original $n$ steps have $\sum\log w_i\le n(\ell+\epsilon)$ and probability per history at most $\exp(-n(\mathcal H-\epsilon))$ by the law of large numbers. Intersect with the high-probability events above. There are at least $\tfrac12\exp(n(\mathcal H-\epsilon))$ histories in the intersection, and each final count is at most $\exp(n(\ell+2\epsilon))$ by Section 5 and the evaluation bound. Choose $n=\lfloor\log y/(\ell+2\epsilon)\rfloor$. By (1), $(\mathcal H-\epsilon)/(\ell+2\epsilon)>\sigma$ for sufficiently small $\epsilon$. This proves both claims. The final ordinary lift provides the positive truncated word and the [spare-root length bound](../round8/upper.md).

The argument does not prove a lower bound on the proportion of coprime paths in the original counting measure. Its use is to remove coprimality as a separate hypothesis from the collision problem. For the restricted census, any $C(y)=o(y^{57/50})$ now suffices, since merging duplicate surviving records costs at most $C(y)$. For the larger family the analogous threshold is $o(y^{7/5})$ on the constructed subfamily.
