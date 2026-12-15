# More coprime cut polynomials from roots inside the disk

This proposed extension of the [side-factor proof](survival.md) gives, for all large $y$, at least
$$
 \gg y^{61/40}
$$
**distinct hare cut polynomials** $P$ with $H=P(1)\le y$, $\gcd(H,D_H)=1$, $T>0$ and degree $y^{o(1)}$. The words have multiplicities at most two and a unique terminal maximum after a nonempty hare- and tortoise-positive prefix. By the [two-lift transfer](sieve.md#8-a-prime-count-after-two-more-lifts), the number of such polynomials with **prime** $H\in(X,2X]$ (without the degree bound) is at least $X^{39/32-o(1)}$ by classical estimates, or $X^{49/40-o(1)}$ with the all-modulus estimate in the CGL preprint.

These are counts before projecting to $(H,D_H\bmod H)$. No estimate on the multiplicities of that projection is assumed or obtained.

## 1. A second set of factors

Use $z=(1-u)^{-1}$, $K=z-1+z^{-1}$, $L(f)=z^2(f(z)-f(1))/(z-1)$. Combine the two kinds
$$
 B_j=L(z^j)=z^2+\cdots+z^{j+1},\qquad
 J_j=L(Kz^j)=z^2(1+z+\cdots+z^{j-2}+z^j).
$$
For $B_j$ use $2\le j\le96$ except $j=6$. For $J_j$ use $3\le j\le96$, including six. Form an arbitrary product $R$ of these factors with each multiplicity between zero and six.

Both kinds are admissible. For $B_j$ append a new maximum to a tight word of polynomial $z^j$. For $J_j$, take two tight words with polynomials $z^2$ and $z^{j-1}$ on strictly descending alphabets and append two copies of a fresh maximum. Both tight exponents are at least two. The [two-block formula](../round10/polynomials.md) gives $L(Kz^j)$ since the product of the two polynomials divided by $z$ is $z^j$. For tortoise the first new maximum completes the separated join and repeating the maximum preserves the positive count.

Start at $P_0=L(B_4)$. At each step take $P\mapsto Q=L(F)$ with
$$
 F=z^s K^d RP,\qquad 0\le s\le128,\qquad
 d=0,\ s\ne1\quad\text{or}\quad d=1,\ s\ge1 .
$$
In the ordinary mode, join the side factors on separated alphabets, allow tight padding, then append a new maximum. In the doubled mode, use $RP$ and a tight word with polynomial $z^{s+1}$ as the two blocks in the same two-block construction as before. Thus all words remain legal. Polynomials at the ends of steps are monic with nonnegative integer coefficients, lowest degree two and positive coefficients at degrees two and three.

## 2. Decoding by two locations of roots

At each state,
$$
 P(z)\ne0\quad(0<|z|\le1),\qquad
 |K(\zeta)P(\zeta)|<P(1)\quad(|\zeta|=1,\ \zeta\ne1). \tag{1}
$$
Here is the full induction. Put $g(f)=f'(1)/f(1)$ and $f=z^s RP$, or $f=B_4$ in the base step. For each monomial $z^a$ in $f$, the ordinary lift contributes $a$ monomials of mean exponent $(a+3)/2$ and the doubled lift only increases this mean. Averaging with weights proportional to $a$ times the coefficient and using nonnegative variance gives
$$
 Q(1)=g(f)f(1),\qquad g(Q)\ge(g(f)+3)/2 .
$$
Since $g(B_4)>3$ and $g(f)\ge g(P)$, this maintains $g(f)>3$. Assume (1) at the previous state. Then $|F(\zeta)|<F(1)$ on the unit circle except at one. For $d=0$ use the consecutive positive coefficients of $P$, for $d=1$ use (1), and in either case $|R(\zeta)|\le R(1)$. In the base step use $F=B_4$ directly. The polynomial $F$ is nonconstant, so the maximum modulus principle gives strict inequality throughout the open disk. Consequently $Q$ has no nonzero root in the closed disk, using $Q(1)>0$ at one. To maintain the second bound of (1), let $a=|\zeta-1|$. For $0<a\le\sqrt2$ use $|K(\zeta)|=|1-a^2|\le1$ and the consecutive coefficients of $Q$. Otherwise
$$
 \frac{|K(\zeta)Q(\zeta)|}{Q(1)}
 \le \frac{2(a^2-1)}{a\,g(f)}\le\frac3{g(f)}<1.
$$
This proves (1).

Each $J_j/z^2$ has a nonzero root in the open unit disk. Indeed the polynomial is monic with constant coefficient one. If all roots were outside the open disk, the product of their moduli would force every one onto the unit circle. Its real coefficients would then imply invariance of the root multiset under reciprocation and hence a reciprocal polynomial. But the coefficient of $z$ is one and that of $z^{j-1}$ is zero. Moreover different $J_j$ have disjoint sets of nonzero roots inside the disk: any common such root $w$ would satisfy $K(w)w^i=K(w)w^j=1$, forcing $|w|=1$ for $i\ne j$.

From $Q$ recover $F=[z^2]Q+(z-1)Q/z^2$ using $F(0)=0$. At any chosen interior nonzero root of $J_j$, the order of $F$ divided by the order of $J_j$ gives its precise multiplicity. Neither $P$, $z^sK^d$, nor any $B_i$ has a zero there. Strip all $J_j$ before examining unit-circle roots, since for example $J_6$ shares a primitive fourth root with $B_4$. Now read the $B_j$ in decreasing order by their primitive roots of unity exactly as in the [original decoding proof](../round10/polynomials.md). Index six is omitted for these factors only. After stripping them, the primitive sixth roots read $d$, and after dividing by $K^d$ the order at zero reads $s+2$. This determines $P$ and proves unique decoding, also with arbitrarily large ordinary restoration shifts. The counts strictly increase, so reversal stops at the known base.

## 3. Checking the probability distribution

Use $u_0=1/30$, $z_0=30/29$, $\sigma=61/40$ and write
$$
 w=(30z_0+d z_0^2/30) z_0^s R(z_0),\quad
 e_p=\operatorname{ord}_{z=1}(R\bmod p),\quad
 \Pr(s,d,R)=\frac{w^{-\sigma}(81/100)^{e_2}(96/100)^{e_3}}{Z}.
$$
The step evaluation at $z_0$ grows by at most the factor $w$ by the lift formula. For a factor indexed by $(j,b)$, with $b=0$ for $B_j$ and $b=1$ for $J_j$, its contribution to $e_p$ is the first $i\ge0$ at which
$$
 \binom j{i+1}+b\binom{j-1}{i-1}\not\equiv0\pmod p \tag{2}
$$
using zero outside the binomial range. To see this put $x=z-1$ and remove the unit $z^2$. The remaining polynomial is $((1+x)^j-1)/x+b x(1+x)^{j-1}$. This calculation works in all characteristics and in particular handles higher order cancellation modulo two. Only primes dividing $j$ can contribute. Multiplicities add even when factors have common roots modulo $p$.

The [rational certificate](bonus.py) gives
$$
 Z>0.796,\qquad 0.93<\mathbb E e_2<0.94,\qquad
 0.90<\mathbb E e_3<0.91,\qquad
 \max_{p\ge5}\mathbb E e_p<0.65.
$$
It brackets each positive $x^{-61/40}$ by consecutive multiples of $10^{-10}$ using integer powers. For a single factor $A$ with tilt $t$ given by (2), set $q=t A(z_0)^{-\sigma}$. The multiplicity contributes $\sum_{m=0}^6 q^m$ to the product for $Z$, and its mean is $\sum m q^m /\sum q^m$. Upper and lower estimates use opposite endpoints in the denominator and numerator. The remaining factor in $Z$ is the sum over $(s,d)$ alone. The [output](bonus.txt) gives the individual mean bounds and checks (2) by repeated modular division for all 4,512 factor-prime combinations. The decoding tests are diagnostics.

Let $\mathcal H$ be the entropy of one step. Because $0.796^{100}>0.81^{93}0.96^{90}$,
$$
 \mathcal H-\sigma\mathbb E\log w
 =\log Z-\mathbb E e_2\log(0.81)-\mathbb E e_3\log(0.96)>0.
$$
This is precisely the entropy inequality needed in the side-factor proof.

## 4. Applying the survival argument

Here are the details needed to transfer [Sections 2–6 of that proof](survival.md#2-deterministic-drift-between-nonzero-evaluations). The degree of the entire multiplier $M=z^s K^d R$ is at most $D_0=120000$ by summing the maximum degrees. It is a monic polynomial since $s\ge d$, and $M(1)$ is a product of integers at most 96. Thus $e_p=0$ for $p>96$. For the other finitely many primes the mean is below $0.94$, so the very same bounded-variable argument gives drift at least $1/25$ on all intervals of length at least $\lceil(\log n)^2\rceil$ with probability $1-o(1)$. Given all side factors and modes, the independent conditional shifts have fixed positive masses at two and three, and hence uniform concentration bounds as required.

In the rational reversal use $C_0=100(D_0+5)$ and replace the exponent $(96+2)J$ of $z$ in the common denominator by $(128+2)J$. Its degree is bounded by $(2D_0+150)J<k/2$, and its Taylor coefficients in the variable $z-1$ are positive through its degree, since both types of side factors have nonnegative coefficients in $z$. The valuation recurrence, leading degree at infinity and candidate-prime count are unchanged. Consequently the same 40-link argument gives all terminal orders at most $2\lceil n^{1/4}\rceil$ with probability $1-o(1)$. Ordinary restoration uses no side factors and preserves unique decoding by Section 2. Its additional log cost is $o(n)$ and its additional degree is $\exp(o(n))$. Finally the entropy inequality gives $\gg y^{61/40}$ completed histories by exactly the law-of-large-numbers argument there, with $n\asymp\log y$. Thus the degrees are $y^{o(1)}$. The last ordinary lift ensures the required positive truncated word, and the spare-root bound gives length less than $2H$.

At $\sigma=61/40$, the two prime exponents follow from $1+(5/12)(\sigma-1)=39/32$ and $1+(3/7)(\sigma-1)=49/40$. These lower bounds concern the number of **polynomials**, not the number of different primes.
