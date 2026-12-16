# Which estimates from the literature apply to prime placement?

**Rudik Rompich · literature and proof note**

Use the [thinner variant](../thin.md) with $a=0.161$, $H=X^a$, label exponent $\alpha=0.00372$ and per-prime cap $O(H^\rho)$ with $\rho=0.03775$. Primes in position $i$ lie in $(3^iH,2\cdot3^iH]$ and their labels are distinct nonzero derivative residues. Only the sizes, cap and injectivity of these labels enter Sections 1–3. Write $F(n)$ for the number of tuples hitting the integer $n$ and $M=\sum_u1/b_u\asymp H^{5\alpha}$.

For this five-factor family the [projection proof](README.md) reduces the task to a lower bound for $F$ on many primes. As a sufficient condition it asks for
$$
 \|F-M\|_X^2=o(M^2/\log X),\qquad
 \|f\|_X^2=X^{-1}\sum_{X<n\le2X}|f(n)|^2. \tag{1}
$$
We remove some Fourier terms from (1) using [Montgomery and Vaughan, The large sieve, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=1). This leaves a specific estimate on the remaining terms. The classification here counts primes in a reduced denominator. It differs from the classification by the number of primes changed between two tuples in [the original test](../five.md).

The [subsequent estimates](../high/spectral.md) improve the numerator cutoffs in this note and lead to a [signed sum over nearby fractions](../high/pairs.md).

## 1. Exact separation of the phases

Write $e(x)=\exp(2\pi i x)$. For each nonempty subset $J$ of the five positions, take the active primes $h_i$ at $i\in J$ and let $q=\prod_{i\in J} h_i$. The other positions give $r$ with $qr=b$. Define
$$
 L_h=\#\{\text{labels at }h\},\qquad L_q=\prod_{h\mid q,\ h\ {\rm prime}}L_h,\qquad M_J=\sum_q L_q/q\asymp H^{|J|\alpha}
$$
and similarly for $r$, with the empty product and empty-pool mass equal to one. Then $M=M_J M_{J^c}$. Each product identifies its prime choices.

Use finite Fourier inversion on $1_{b\mid n-D}$ for each tuple and reduce each nonzero frequency to $t/q$ with $(t,q)=1$, $0<|t|\le q/2$. Since $D=\sum_i (b/h_i)d_i$, the passive primes give integral phases. Thus
$$
 F(n)-M=\sum_{J\ne\emptyset} G_J(n),\qquad
 G_J(n)=\sum_q\sum_t c(q,t)e(tn/q),
$$
$$
 c(q,t)=\frac1q\sum_r \frac{L_r}{r}
 \prod_{h\mid q,\ h\ {\rm prime}}
 \left(\sum_{d\ {\rm label\ at}\ h}e(-trd/h)\right). \tag{2}
$$
This is a factorization before taking absolute values. The phase at each active prime involves its own local labels and the same multiplier $tr$.

## 2. All denominators with at most three primes

At fixed $q,r$ the product in (2) is the Fourier transform of $L_q$ distinct residues modulo $q$. Indeed, $r$ and $q/h$ are units modulo $h$ for each active prime $h$. By Parseval the squared norm summed over all $t\bmod q$ is $qL_q$. Restriction to reduced numerators only decreases it. The triangle inequality in the Euclidean norm over $t$ gives
$$
 \sum_t |c(q,t)|^2\le M_{J^c}^2 L_q/q.
$$
For $j=|J|$, put $Q=H^j$. All reduced fractions here are distinct with circular spacing $\gg Q^{-2}$. The dual form of the large sieve gives
$$
 \|G_J\|_X^2\ll (1+Q^2/X)M_{J^c}^2 M_J.
$$
For $j\le3$, $Q^2\le X^{0.966}$, so this is $O(M^2 H^{-j\alpha})$. This estimate works for any subset of these reduced fractions and does not require the per-prime cap.

## 3. Small numerators for the other two sizes

At fixed $t$ with $0<|t|\le K=o(Q)$, the circular spacing between distinct $t/q$ is $\gg |t|/Q^2$ since $q\asymp Q$. By the cap,
$$
 \sum_q |c(q,t)|^2\le M_{J^c}^2\sum_q (L_q/q)^2
 \ll M^2 H^{-j(1+\alpha-\rho)}.
$$
Apply the large sieve at each $t$, then Cauchy–Schwarz over $t$. The portion $G_{J,\le K}$ has
$$
 \frac{\|G_{J,\le K}\|_X^2}{M^2}
 \ll H^{-j(1+\alpha-\rho)}
 \left(K^2+\frac{K Q^2}{X}\log(2K)\right).
$$
At $j=4$ use $K=X^{0.30}$ and at $j=5$ use $K=X^{0.16}$. The exponent savings before logarithms are $0.02208468$ and $0.00760585$, respectively. The [exact checks](sieve.py) also verify the grouping identity by Ramanujan sums on small data.

**Remaining sufficient test.** Let $G_{\rm high}$ consist of the five four-prime sums with $|t|>X^{0.30}$ and the one five-prime sum with $|t|>X^{0.16}$. The removed terms have combined squared norm $O(M^2 X^{-0.00059})$ by the finite triangle inequality. Therefore (1) is equivalent to
$$
 \|G_{\rm high}\|_X^2=o(M^2/\log X).
$$
It would also suffice to prove that $G_{\rm high}(n)<-M/3$ on only $o(X/\log X)$ integers, since the discarded terms exceed $M/6$ in absolute value on only $o(X/\log X)$ integers. The high sum is real by pairing opposite frequencies. Neither requirement is established. A purely spacing-based bound for the full five-prime sum pays $Q^2/X=X^{0.61}$, much larger than the $H^{-5\alpha}$ gain from Parseval. The next test is cancellation across nearby fractions $t/q,t'/q'$ using the product phases in (2), especially their correlations at $|tq'-t'q|\ll qq'/X$. Dropping these phases destroys the benefit of the local labels.

## 4. Prime-distribution results and the gap

* [Maynard, Primes in arithmetic progressions to large moduli III, Corollary 1.4](https://arxiv.org/pdf/2006.08250#page=4) gives an all-residue lower bound outside an exceptional set, for moduli up to $X^{1/2+\delta}$ with a divisor in a stated range, for sufficiently small $\delta$. We need $X^{0.805}$. An exception estimate counted by moduli must also accommodate uneven numbers of labels.
* [Pascadi, On the exponents of distribution of primes and smooth numbers](https://arxiv.org/pdf/2505.00653#page=2) reaches $5/8$ for primes with triply well-factorable weights and a fixed residue. In our application $D\bmod b$ varies with the five labels and their complementary products. The size range alone already rules out direct substitution.
* [Leung, Moments of primes in progressions to a large modulus, Theorem 1.1](https://arxiv.org/pdf/2402.07941#page=2) gives a model for a high-moment approach under a uniform prime-tuple conjecture. For moment order $2k$ its lower range requires $\varphi(q)\ge X^{1-2\delta/(2k+3)}$. At exponent $0.805$ even order eight would require $\delta\ge1.0725$ at the level of powers. This does not supply the needed bound.
* [Fiorilli and Miller, Hypothesis 2.10](https://arxiv.org/pdf/1111.3896#page=11) record Montgomery's conjectured bound of size $X^\epsilon\sqrt{X/q}$ for the individual progression error. If true it would make a first-moment count of prime hits straightforward at our modulus scale. For prime powers of exponent $l\ge2$ each unit class has at most $l^5$ roots modulo $q$ by CRT and our five distinct prime factors, and $q>\sqrt{2X}$. Their total logarithmic weight is at most polylogarithmic. This **conjectural** route would still need to prevent those prime hits from concentrating on a few rows.

To quantify the high-moment obstacle, suppose an averaged $2k$-th moment bound of size
$$
 \sum_{q\asymp X^\beta}\sum_{d\bmod q}^{*}
 \left|\theta(2X;q,d)-\theta(X;q,d)-X/\varphi(q)\right|^{2k}
 \le X^{2\beta+k(1-\beta)+o(1)}
$$
were available, where $\theta$ weights primes by $\log p$ and $\beta=0.805$. The number of classes missing at least half their expected weight would then be $O(X^{2\beta-k(1-\beta)+o(1)})$. Our $X^{\beta+\gamma+o(1)}$ tuples specify different classes when the modulus is included. Thus $k(1-\beta)>\beta-\gamma$ would suffice to place primes in almost all selected classes. The first passing even orders are eight for $\alpha=0.05192$ and ten for $\alpha=0.00372$. This is a benchmark, not a theorem. It only controls the first moment over prime rows. The grouped Fourier approach above instead targets the population of rows directly.
