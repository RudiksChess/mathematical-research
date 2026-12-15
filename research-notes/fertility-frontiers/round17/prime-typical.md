# A prime inventory gives an explicit typical coefficient

**Rudik Rompich · Proof draft for review**

Write $R(p)=\log^2p/\log\log p$ and
$$
 \beta_-=\liminf_{y\to\infty}\frac{\log(1+W(y))}{\log y},
 \qquad \gamma_0=\frac{\beta_-}{4+3\beta_-}.
$$
Use [the inventory definition and almost-every-prime transfer](prime-transfer.md). The implications below use $\beta_->0$, the target of [the fixed-power argument](power.md). They also apply to a lower bound for the common-series subinventory. The conclusions do not require an explicit numerical value for the exponent.

**Theorem.** For every fixed $c<\gamma_0/4$ with $c>0$, almost all primes $p$ have at least $\exp(c R(p))$ distinct elements of $\mathcal B_p$ each at least as large. This is an explicit coefficient $c<\beta_-/(16+12\beta_-)$ in terms of the inventory exponent. Here $\mathcal B_p$ is the binary-cut subset of the double-occurrence row $\mathcal J_p$ as in [the product argument](prime-products.md). No estimate for primes in arithmetic progressions is required.

The [rough auxiliary argument](exceptions.md) and [planar transfer](prime-colors.md) improve the exceptional set and raise the coefficient to every $c<\beta_-/12$. Below we give the simpler prime-only argument.

## 1. A small auxiliary prime

Put $t=\log X$. Choose fixed
$$
 0<\theta<\delta<\gamma_0,\qquad
 0<\lambda<1/2,\qquad 0<\epsilon<1/2-\lambda .
$$
For $y=t^{1/\theta}$ choose all primes in $(y,2y]$ with at least $H=\lfloor y^\delta\rfloor$ eligible offsets, keeping exactly $H$ choices per prime. The pool size $N\gg y/\log y$ follows from the transfer. Set $r=\lfloor\lambda t/\log y\rfloor$. For each $r$-element set $I$ in this pool, put $A_I=\prod_{a\in I}a$, $D_I=\sum_{a\in I}(A_I/a)D_a$ for each of the $H^r$ choices of offsets, using actual binary sums.

Take all auxiliary primes $q\in(Z,2Z]$, $Z=X^\epsilon$, with the [standard seed](../round8/construction.md) of count $q$ and binary sum $d_q=(q^2+6q+1)/4$. For each pair $(I,q)$ use the union of its $H^r$ classes
$$
 u\equiv qD_I+A_I d_q\pmod{qA_I}. \tag{1}
$$
They are distinct by reduction modulo each factor of $A_I$. The distinguishing role of $q$ is to vary the multiplier of every local offset. We extend the [earlier second moment](../round12/typical.md#4-the-outer-second-moment-with-multiplicities) to allow $q$ to be much smaller than $A_I$.

## 2. Controlling the total overlap

Let $F$ count the successful pairs for a uniform integer in $(X,2X]$, and put
$$
 S=\sum_I H^r/A_I,\qquad V=\sum_q1/q\asymp1/t,\qquad \mu=SV .
$$
The first moment is $\mu+O(\mu X^{-\eta})$ for some $\eta>0$ since $qA_I=X^{\lambda+\epsilon+o(1)}$. The second moment costs at most $O(\mu^2 X^{-\eta})$ in rounding errors, since at most $\mu X^{\lambda+\epsilon+o(1)}$ individual classes are used. Decrease $\eta$ as necessary.

For the CRT main terms sample $I,J$ independently with weights proportional to $1/A_I$ and $q,q'$ independently with weights proportional to $1/q$. Write $j=|I\cap J|$ and $g=(A_I,A_J)$. The normalized joint density for two successful pairs, divided by the product of their separate densities, is at most
$$
 \frac{g}{H^j}\times
 \begin{cases} q,&q=q',\\1,&q\ne q'.\end{cases} \tag{2}
$$
Indeed on each shared small prime there are at most $H$ compatible offset pairs. On a shared auxiliary prime we only use the trivial bound.

For this sampling
$$
 \Pr(j>0)\ll r^2/N,\qquad
 \mathbb E[g/H^j]\le \exp(O(r^2\log y/H))=X^{o(1)}. \tag{3}
$$
To see this, fixing $I$, a specified $s$-element subset of $I$ lies in $J$ with probability at most $(2r/(N-r))^s$. Conditional on containing the first $i$ elements, compare sets containing the next with sets omitting it by replacing this next element in all $N-r$ possible ways. Each new set occurs at most $r$ times and the weight changes by a factor at most two. Multiply the bounds. The union bound gives the first assertion. Expand $(2y/H)^j$ using the binomial theorem to bound the second expectation by $(1+4yr/((N-r)H))^r$. Here $r^2\log y/H=o(t)$ since $\delta>\theta$.

The terms with $q=q'$ cost $O(1/V)$ times the second expectation in (3) if measured by (2) alone. To save the needed power we use the congruence modulo $q$ **before** summing. It requires $q\mid A_I-A_J$ since $d_q$ is a unit. When $I\ne J$, only $O_\epsilon(1)$ primes of size $Z$ divide this nonzero integer, so the cost is at most
$$
 O_\epsilon((ZV^2)^{-1})\,\mathbb E[g/H^j]=X^{-\epsilon+o(1)} .
$$
When $I=J$ and $q=q'$ the entire contribution is the diagonal $1/\mu$. This is exponentially small because
$$
 \log S=(\lambda(\delta-\theta)+o(1))t
$$
by the same binomial estimate as in [the product argument](prime-products.md#2-products-and-prime-counts).

For $q\ne q'$ the contribution with $g=1$ is at most one. For $g>1$, fix $q$ and the two full choices of offsets. Compatibility specifies a single class for $q'$ modulo $g$, since $D_J$ is a unit there. There are at most $Z/g+1$ integers in that class in the auxiliary interval. For $1<g\le Z$ their reciprocal sampling probability is $O(1/(gV))$. Multiplying by the CRT factor $g$ and averaging all offset choices costs $O(t r^2/N)=o(t^{-1})$, since $\theta<\gamma_0\le1/7$.

For $g>Z$ retain (2) alone and bound its **tail**. We must have $j\ge j_0=\lceil\log Z/\log(2y)\rceil\asymp_\epsilon r$. The subset estimate of (3) gives
$$
 \mathbb E\!\left[\frac g{H^j}1_{g>Z}\right]
 \le \sum_{i\ge j_0}\binom ri
 \left(\frac{4yr}{(N-r)H}\right)^i
 \le \sum_{i\ge j_0}\left(\frac{C_\epsilon r\log y}{H}\right)^i
 \le X^{-\eta'}
$$
for some $\eta'>0$ since $H=t^{\delta/\theta+o(1)}$. This uses no independence between offset compatibility and the class of the auxiliary prime.

Together the estimates give $\operatorname{Var}F=o(\mu^2/t)$. Thus $o(X/t)$ integers in the interval miss all events, which includes at most $o(X/t)$ primes.

## 3. The coefficient

For a successful prime $p$ keep the auxiliary seed fixed and vary the $r$ other factors using the [large-prime multiset](../round10/analytic.md#from-the-tests-to-a-prime-row) at scale $Q=X/(10r q A_I)$. Divide the fixed auxiliary tortoise factor out before recovering the multiset. The initial binary ratio is $O(q+r y)$, negligible against $X/(q A_I)$ since $\lambda+2\epsilon<1$. The necessary final tight padding is integral by (1). The other local tortoise quantities are $X^{o(1)}$ by the [size bounds](../round10/abundance.md#sufficiency). We obtain log cardinality and minimum log size at least
$$
 r\log Q-O(r\log\log Q+r\log(2r))
 \ge (\theta\lambda(1-\lambda-\epsilon)-o(1))R(p).
$$
Taking fixed parameters $\theta<\delta$ sufficiently close to $\gamma_0$, $\lambda$ sufficiently close to $1/2$ and then $\epsilon$ sufficiently small proves the theorem on every large dyadic interval and hence in relative density.

## 4. Implications and limits for the quarter

For fixed $0<c<35/144$, put $\rho=(1-\sqrt{1-4c})/2$. With the smooth-modulus estimate of [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3), one may instead use $0<c<221/900$. At either admissible $c$, every
$$
 0<\kappa<\rho\gamma_0
$$
gives at least $X^{1-\rho+\kappa}$ primes of log cardinality and minimum log size at least $cR(p)$ in $(X,2X]$, for all sufficiently large $X$. Indeed take $\delta$ just below $\gamma_0$, $\lambda$ just above $\rho$ and $\theta$ just below one, with $\theta\lambda(1-\lambda)>c$ and $1-\lambda(\theta-\delta)>1-\rho+\kappa$ in [the product theorem](prime-products.md). The strict height inequality gives a fixed simultaneous gain over $c$.

The second-moment argument also gives a separate consequence for the [near-quarter frequency exponent](../round14/quarter.md). If pools of $y^{1-o(1)}$ primes have at least $y^{\delta-o(1)}$ offsets apiece, then the selected-product argument with all products and the overlap bound gives at least $X^{1-\lambda(\theta-\delta)_+-o(1)}$ hits at coefficient $\theta\lambda(1-\lambda)-o(1)$ throughout the analytic range. The preceding density-one theorem allows $\lambda$ arbitrarily close to $1/2$ at the cost of $\theta<\gamma_0$. These deductions do not show positive frequency exponent at the quarter, nor attainment of the quarter along a sparse sequence. In particular $\gamma_0\le1/7$ even at $\beta_-=1$, whereas the [size-only criterion](../round14/quarter.md) needs a pool exponent at least $2/3$ for its equality conclusion.
