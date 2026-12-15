# A family of at least order $y^{7/5}$ distinct cut series

**Proposed theorem.** For every sufficiently large $y$ there are $\gg y^{7/5}$ distinct hare cut series of words of multiplicity at most two with $H\le y$, $T>0$, length $O(\log y)$ and a unique terminal maximum after a nonempty hare- and tortoise-positive prefix. This counts *different series*, even after identifying words with identical cut series.

Our goal in [the growth criterion](residues.md) requires many distinct unit pairs $(H,D\bmod H)$. This theorem provides a supply before projection onto those two coefficients. The proof decodes the full polynomial using roots of unity. It does not show that the projection retains a positive power of excess.

## The family

Write $G(u)=P(z)$ with $z=1/(1-u)$ and $b=P(1)$. Use the operations
$$
 L(f)=z^2\frac{f(z)-f(1)}{z-1},\qquad
 K=z-1+z^{-1},\qquad B_k=L(z^k)=z^2+\cdots+z^{k+1}.
$$
Start at $P_0=L(B_4)$. A step chooses
$$
 d\in\{0,1\},\quad 0\le s\le96,\quad s\ne1\ (d=0),\quad s\ge1\ (d=1),
 \qquad R=\prod_{\substack{2\le k\le24\\ k\ne6}} B_k^{m_k},
 \quad 0\le m_k\le4.
$$
Replace $P$ by
$$
 Q=L(K^d z^s RP). \tag{1}
$$

These are actual word operations. By [separated joins and fresh lifts](../round8/construction.md), $B_k$ comes from a tight word followed by a new maximum, $R$ is incorporated by joins, and $d=0$ uses tight padding if $s>0$ followed by a fresh lift. For $d=1$, use the word for $RP$ and a tight word with polynomial $z^{s+1}$ as two blocks on strictly descending alphabets, then append two copies of a new maximum. By [row $(2,2)$ of the local table](../round8/upper.md), writing $f=z^s RP$, this gives
$$
 zS_1(f)+uz^2 f=L(f)+z(z-1) f=L(Kf).
$$
Here $S_1$ acts in the $u$ variable. The tortoise count is positive since deleting the final repeated maximum leaves the separated join, and appending the second copy preserves its count. The base also uses a fresh maximum. All steps respect the multiplicity cap.

On a monomial $z^j$ in $f$, $L(Kz^j)$ gives $z^2+\cdots+z^j+z^{j+2}$ for $j\ge2$. Thus in either mode the output has nonnegative coefficients with lowest degree two and positive coefficients at degrees two and three. In the double mode $s\ge1$ ensures $j\ge3$. Put $g(P)=P'(1)/P(1)$, the average exponent. For $Q$ in (1),
$$
 Q(1)=f'(1)=g(f)f(1),\qquad
 g(Q)\ge(g(f)+3)/2 .
$$
Indeed the $j$ ordinary terms contributed by $z^j$ have mean $(j+3)/2$, the double mode only increases this, and weighting by $j$ increases the mean of $j$ by nonnegative variance. Since $g(B_4)=7/2$, all $g(P)>3$ and each step increases the count by a factor greater than three.

## No unit-circle zero

For every generated $P$ and $|\zeta|=1$ we have
$$
 P(\zeta)\ne0,\qquad |K(\zeta)P(\zeta)|<P(1)\quad(\zeta\ne1).
 \tag{2}
$$
At $\zeta=1$ only nonvanishing is asserted. For $\zeta\ne1$ the two consecutive positive coefficients give $|P(\zeta)|<P(1)$. Write $h=|\zeta-1|$, so $K(\zeta)=1-h^2$.

To start, $|B_4(\zeta)|<4$ implies $P_0(\zeta)\ne0$. For any step, the input $F=K^d f$ to $L$ satisfies $|F(\zeta)|<f(1)$ by (2) for the previous polynomial and $|R(\zeta)|\le R(1)$. Hence $Q(\zeta)\ne0$. To prove the strict bound for either this step or the base, if $h\le\sqrt2$ use $|K|\le1$ and the consecutive coefficients. Otherwise use
$$
 \frac{|K(\zeta)Q(\zeta)|}{Q(1)}
 \le \frac{2(h^2-1)}{h\,g(f)}\le\frac3{g(f)}<1,
$$
using $f=B_4$ for the base. This proves (2).

## Reading a step backwards

From $Q$ alone recover the entire input
$$
 F=[z^2]Q+(z-1)Q/z^2.
$$
Indeed $F(0)=0$. For each $k$ from 24 down to 2 skipping 6, read the multiplicity of a primitive $k$th root as a zero of $F$ after removing the previously recovered factors $B_j^{m_j}$. It equals $m_k$. The factor $P$ has no such zero by (2), the smaller indices cannot contribute, and $K$ has zeros only at the primitive sixth roots. After removing $R$, those sixth roots now give $d$. Divide by $K^d$. The order at zero is then $s+2$, giving $s$ and finally $P$. Stop exactly at $P_0$, since the counts strictly increase. Thus different finite step lists always give different series. Substituting $z=1/(1-u)$ is injective on polynomials.

## Counting

Evaluate at $u_0=1/20$, $z_0=20/19$. Write $P_*=P(z_0)$. By the positive evaluation of the subtracted constant in $S_1$, each step satisfies
$$
 Q_*\le w P_*,\qquad
 w=(z_0/u_0+d u_0 z_0^2)z_0^s \prod_k B_k(z_0)^{m_k}.
$$
These finitely many weights are all greater than one. For $\sigma=7/5$,
$$
 \sum_{\rm steps} w^{-\sigma}
 =\left(\sum_{d,s}((z_0/u_0+d u_0 z_0^2)z_0^s)^{-\sigma}\right)
 \prod_k\sum_{j=0}^4 B_k(z_0)^{-j\sigma} > 1.07.
 \tag{3}
$$
The [integer certificate](polynomials.py) rounds each power down on a rational grid and checks the inequality by fifth powers.

Let $w_{\max}$ be the largest step weight and $Y=y/P_{0*}$. Give each step probability $w^{-\sigma}/\sum w^{-\sigma}$, independently. Stop when the running product first exceeds $Y/w_{\max}$. Every stopped list has product at most $Y$, so $P(1)\le P_*\le y$. Each list has probability at most $(Y/w_{\max})^{-\sigma}$ by (3), and together they have probability one. This gives $\gg y^\sigma$ distinct polynomials. Each step adds bounded length and there are $O(\log y)$ steps.

To require a final unique maximum, run the construction with $y$ replaced by $y u_0/z_0$ and append one ordinary step with $s=0$, $R=1$. Its weight fits the budget and injectivity is preserved. The final spare root gives length below twice the count by [the local estimates](../round8/upper.md#1-local-computations), as required by the residue criterion. This proves the theorem.

## What projection must retain

One concrete sufficient bound would be to retain $\gg y^{7/5-\eta}$ of the constructed series with $\gcd(H,D)=1$ and largest multiplicity of any one pair $(H,D\bmod H)$ at most $y^\kappa$, where $\eta+\kappa<2/5$. Then $W(y)\gg y^{2/5-\eta-\kappa}$ by division by $y$, removing the iterated logarithm via [the growth criterion](residues.md). An average collision bound would also suffice. If $N$ unit series give multiplicities $n_i$ and $\sum_i n_i^2\le N^2/y^{1+\delta}$ for fixed $\delta>0$, Cauchy gives at least $y^{1+\delta}$ distinct records.

These bounds are open. The code uses both final-maximum types, so the [restriction on doubled maxima](entropy.md) does not force a contradiction. The theorem supplies no prime-count condition on $H$.


### An explicit collision

Take all side products empty. From the common base $P_0$, the two lists of $(d,s)$ in chronological order
$$
 ((1,1),(1,1),(1,2),(0,8)),\qquad ((1,1),(0,14),(0,14))
$$
give different polynomials by the decoding argument. Their $(H,D)$ are respectively $(27677,232757)$ and $(27677,398819)$. Both give residue $11341$ modulo $27677$, coprime to the count. Thus even restricting to units and a final unique maximum does not give injectivity. The [test](polynomials.py) checks this example. It also reverses 2,304 two-step histories with side factors and enumerates 4,096 short histories without side factors followed by a fixed fresh lift. The [results](polynomials.txt) illustrate why observing no collisions in one finite family would be inconclusive.
