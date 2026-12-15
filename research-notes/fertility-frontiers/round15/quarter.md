# More prime rows above a fixed height

**Rudik Rompich · proof draft for review**

Use natural logarithms. Let $n(x)=\log^* x$ count the logarithms needed to reach at most one, and put
$$
 R(x)=\frac{(\log x)^2}{\log\log x},\qquad
 \rho(c)=\frac{1-\sqrt{1-4c}}2,\qquad
 L_A(x)=\exp\!\big(A(1+\log\log(n(x)+3))^2\big).
$$
Let $\mathcal B_p$ be the set of positive tortoise counts on words with multiplicities at most two, positive hare count and binary hare cut sum $p$. By [completion](../round8/construction.md) it lies in the double-occurrence row $\mathcal J_p$. Write $M(p)=\max\mathcal J_p$.

**Prime frequency theorem.** Fix
$$
 A>\frac1{2\log 2},\qquad 0<c<35/144 .
$$
There is a constant $\kappa=\kappa_{c,A}>0$ such that for all sufficiently large $X$, at least
$$
 X^{1-\rho(c)+\kappa/L_A(X)} \tag{1}
$$
primes $p\in(X,2X]$ each have at least
$$
 \exp\!\left(\left(c+\frac{\kappa}{L_A(X)}\right) R(p)\right) \tag{2}
$$
distinct values in $\mathcal B_p$, each at least as large as (2). This improves the gain in the [earlier prime frequency bound](../round12/frequency.md) and increases the required coefficient at the same time.

The arithmetic input for the stated loss is [the subpower inventory estimate](subpower.md). Independently, [the linear estimate](linear.md) gives the same assertions with $L_A(X)$ replaced throughout by $n(X)$, using classical analytic bounds. For either loss, using the smooth-modulus part of [Chen, Gupta and Li, Theorem 1.2, v2](https://arxiv.org/pdf/2507.08296v2#page=3) in the final modulus argument extends the range to every fixed $0<c<221/900$. The argument does not include either endpoint of the corresponding range, or the coefficient $1/4$.

## 1. Keeping track of the loss

Write $L$ for either function above. Denote by $V(y)$ the reciprocal mass of distinct unit records $(b,D_H\bmod b)$ at counts $2\le b\le y$ realized on words of multiplicities at most two, length at most $2b$, with identical hare and tortoise cut series. Each record contributes $1/b$. The input used below is
$$
 \log V(y)\gg\frac{\log y}{L(y)} \qquad(y\text{ sufficiently large}). \tag{3}
$$
The common-series restriction matters here. The [initial products](products.md#3-promoting-the-product), separated joins, tight padding and ordinary lifts preserve this property. The final projection selects actual lifts, with length less than twice their count by the [spare-root estimate](../round8/upper.md#1-local-computations). Thus the supplied lower bounds apply to $V$, even if stated for the larger unrestricted inventory. No estimate for a count of histories in place of distinct records would suffice.

Put $t=\log X$, $l=\log t$, $m=\log l$ and $h=m^{-1/2}$. Both $L$ are increasing in the weak sense, unbounded, and satisfy
$$
 h=o(1/L(X)),\qquad m/l=o(1/L(X)).
$$
Indeed $n(X)=3+n(m)=O(1+\log m)$ and $L_A(X)=n(X)^{o(1)}$.

Use the [quantitative two-lift estimate](../round12/frequency.md#1-a-quantitative-supply-of-small-prime-labels) with
$$
 Y=y^{5/2}V(y),\qquad z=Y^{12/5}y^{1/2},\qquad
 E_y=\exp(\log y/\log\log y).
$$
For all large $y$ this gives at least $z E_y^{-O(1)}$ primes $a\in(z,2z]$, each with at least $V(y)E_y^{-O(1)}$ distinct unit residues $S_a$ supplied by words $W_a=U_a v_a$ with a unique fresh maximum $v_a$ above a nonempty positive prefix. The ordinary operations used in the [two-lift proof](../round11/prime-transfer.md#a-stronger-transfer-by-two-successive-lifts) preserve common series for the prefix and the whole word. In particular $H(W_a)=T(W_a)=a$, $1\le T(U_a)=H(U_a)\le a$, and $D_H(W_a)=O(a^2)$ by the [successive coefficient bound](../round9/transfer.md#sufficiency). The quantitative loss here is essential. An unspecified $y^{o(1)}$ divisor loss would not by itself give (1).

Choose the least integer $y\ge2$ with $z\ge t^{1+h}$. Since $1/2\le V(y)\le y$ and its increment per integer is at most one, successive $z$ have bounded ratios. The lower bound $1/2$ uses the word $12$ with hare count two and binary sum five. Hence $\log z=(1+h)l+O(1)$ and $\log y\asymp l$. We have $y<X$, $L(y)\le L(X)$ and $\log E_y=O(l/m)$. By (3) there is a prime pool $\mathcal P$ as above with
$$
 |\mathcal P|\ge t\exp(hl/2),\qquad
 \min_{a\in\mathcal P}\log|S_a|\ge c_1 l/L(X) \tag{4}
$$
for a fixed $c_1>0$.

## 2. One modulus, many reduced classes

Write $\rho=\rho(c)$. Let $a_0=12/5$ classically, or $30/13$ using the cited smooth-modulus estimate. The two upper endpoints for $c$ are precisely $(1/a_0)(1-1/a_0)$, so $\rho<1/a_0$. Set
$$
 \lambda=\rho+\delta/L(X),\qquad
 r=\left\lfloor\frac{\lambda t}{\log z}\right\rfloor
$$
with $\delta>0$ fixed below. Every product $P$ of $r$ distinct primes from the pool satisfies $\log P=\lambda t+O(t/l)$, and $r\ge \rho t/(2l)$ for large $X$.

The [selected product proof](../round12/frequency.md#3-the-selected-product) provides such a $P$ with $\gg X/(P\log X)$ primes in $(X,2X]$ in **every** reduced class. We check the uniformity needed for the new $\lambda$.

* Fix $\lambda_0$ strictly between $\rho$ and $1/a_0$. Eventually $P\le X^{\lambda_0}$. Choose fixed $\nu>0$ sufficiently small for the [shrinking-strip estimate](../round12/frequency.md#2-a-uniform-estimate-near-real-part-one), with $\nu<1/100$, $a_0(\lambda_0+\nu)<1$ and $\lambda_0+\nu<1/2$. All primes dividing $P$ are below $2z<X^\nu$, as needed for the optional smooth-modulus bound.
* Sampling uniformly without replacement, the chance to include any specified set of $j$ prime factors is at most $(r/|\mathcal P|)^j\le e^{-jhl/2}$. A conductor above $X^\nu$ dividing $P$ needs at least $\nu t/(2l)$ factors. These are exactly the bounds used for the exceptional-conductor deletions with thresholds $hl/(100t)$ and $\nu h/100$ in the earlier proof. The [log-free estimate, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) there bounds primitive zeros at distance at most $w$ from one through height and conductor $X$ by $O(X^{9w})$. The two deletion costs are at most constant multiples of $\exp((9/100-1/2)hl)$ and $\exp((9/100-1/4)\nu ht)$, both tending to zero.
* The remaining explicit-formula estimates use the same $h$, fixed $\lambda_0,\nu$, and fixed positive margin $1-a_0(\lambda_0+\nu)$. They are independent of the arithmetic mass and of $\lambda-\rho$. No zero-density exponent is invoked at a moving endpoint without that margin.

For this $P$ choose one offset $D_a\bmod a$ from each $S_a$ with $a\mid P$. The CRT class
$$
 p\equiv\sum_{a\mid P,\ a\ {\rm prime}}(P/a)D_a\pmod P
$$
is reduced, and all choices give different classes. By (4) there are at least $\exp(c_2 t/L(X))$ classes, $c_2=\rho c_1/2$. Choose $\delta=c_2/4$. The disjoint prime sets together have log size at least
$$
 (1-\rho)t+(c_2-\delta)t/L(X)-O(t/l+\log t).
$$
This gives (1) with any $0<\kappa<c_2-\delta$, for sufficiently large $X$.

## 3. Spending part of the gain on the row itself

For each counted prime use the [large-prime wrap construction](../round10/analytic.md#from-the-tests-to-a-prime-row) with $Q=X/(10Pr)$. Its size conditions hold since $D_a,T(W_a),T(U_a)\ll z^2$ and $Q=X^{1-\lambda+o(1)}$. In particular the initial binary ratio $\sum D_a/a=O(rz)$ is negligible compared with $X/P$. The CRT condition supplies the integral final padding. A sorted multiset of $r$ primes from $[Q,2Q]$ is recovered from the large prime divisors of the resulting tortoise value, which is at least $Q^r$. Thus both the log number of distinct values in $\mathcal B_p$ and their minimum log size are at least
$$
 r\log Q-O(r\log\log Q+r\log(2r))
 \ \ge\ R(p)\left(\frac{\lambda(1-\lambda)}{1+h}-O_c(1/l)\right).
$$
Since $\rho(1-\rho)=c$ and $h=o(1/L(X))$, the coefficient on the right equals
$$
 c+\frac{(1-2\rho)\delta+o(1)}{L(X)}.
$$
Taking $0<\kappa<\min(c_2-\delta,(1-2\rho)\delta)$ proves both claims with the same constant.

Finally, the [single-level upper bound](../round12/frequency.md) gives at most $X^{1-\rho+O_c(m/l)}$ primes at coefficient $c$ from the original formula. This is negligible compared with (1), even though (2) requires more height. The gain tends to zero, so this comparison leaves the limiting quarter and positive power growth of the inventory unresolved.
