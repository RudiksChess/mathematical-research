# Joint stack-sorting fertility after the sharp quarter

**Literature review and proposed deductions for Rudik Rompich · 19 December 2026**

This is an internal research note prepared with OpenAI Codex. The two deductions below use the project's existing word constructions. They have written arguments and small reproducible checks. Neither has an independent referee report or a Lean proof. The published inputs, deductions here and remaining conjectures have different status.

## Research decision

| Aim | Recommendation | Reason |
|---|---|---|
| A stronger paper soon | Audit the growing-multiplicity transition first | A weighted sieve appears to give matching upper and lower expansions already on rows with at most **two** prime factors for $0<\alpha\le 0.08$. |
| A short self-contained improvement to the other draft | Replace the prime markers in the fixed four-factor family | A localized multiplication table determines its exact order, including the logarithmic factors. |
| The typical quarter | Count distinct arithmetic records at the children of a branching vertex, then count how many can survive to its parent | The current thinned five-pool family has an absolute mass ceiling far below the existing candidate lower bound, even with perfect placement. |
| A separate combinatorial project | Study the intermediate stack capacities defined by Khan | The two maps in our papers are endpoints of the same model. At multiplicity two all larger capacities coincide, so start at multiplicity three. |

**Scope of the search.** I compared the actual local arguments with the original map paper, the [OpenAlex citation neighborhood](https://api.openalex.org/works?filter=cites:W2893279753&select=title,doi&per_page=100) and [Khan's citing works](https://api.openalex.org/works?filter=cites:W7212042800&select=title,doi&per_page=100), arXiv full-text results, journal articles and indexed preprint abstracts. I searched separately for product sets, almost primes in progressions, sum-difference inequalities, and Kloosterman fractions. This is a targeted priority and applicability screen. Index coverage, removed manuscripts, alternate terminology and recent preprints all limit priority conclusions.

## 1. The closest prior work

For an output word $w$, let $H(w),T(w)$ be its numbers of preimages under hare and tortoise. Let $J_k(n)$ be the set of distinct $T(w)$ with $H(w)=n$ and each letter occurring exactly $k$ times. Cardinality is width and the finite maximum is height.

* [Defant and Kravitz, *Stack-sorting for Words*, Question 6.4 in the preprint](https://arxiv.org/pdf/1809.09158#page=21) ask about the two individual images for double-occurrence words. The [journal version](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf) numbers it 5.4. An answer about the two coordinate projections leaves the joint fibers undetermined.
* **Priority matters.** [Zixuan He, indexed abstract](https://api.openalex.org/works/W7241673839) explicitly claims all nonnegative fertilities separately for each map at multiplicity two, with ordered splits at maxima. The [Zenodo version](https://zenodo.org/records/24665846) returned HTTP 410 through its record API during this review. I recovered the indexed abstract, not a verifiable full proof. Keep the attribution and do not position the $k=2$ individual result as new. The abstract alone cannot exclude subsidiary overlap.
* [Chen, Luo and Zhang, *Annals of Combinatorics*](https://link.springer.com/article/10.1007/s00026-025-00791-w) disprove iteration-count conjectures. [Campbell and Rampersad](https://arxiv.org/abs/2604.25811) enumerate subwords up to an equivalence. [Defant's fertility numbers](https://arxiv.org/abs/1809.04421) concern permutations. None of the statements I found there gives a joint prime-row growth estimate.
* [Fayzan Khan, §§1–2](https://arxiv.org/pdf/2609.05681#page=2) interpolates between tortoise $s_1$ and hare $s_\infty$ by limiting consecutive stack repetitions. [He, second indexed abstract](https://api.openalex.org/works/W7241597767) addresses exit rules, one-pass sorting, commutation and sorting times. Check this overlap before pursuing any of those topics. A cleaner extension is the **joint inverse-count triple** $(F_1,F_2,F_3)$ on 3-uniform words. Indeed $s_m=s_\infty$ on words of multiplicity at most $m$ by the push rule. On 2-uniform inputs the intermediate question collapses. On 3-uniform inputs first ask whether the middle fertility is determined by the two endpoints.
* Our own antecedents are the preprints on [individual attainment](https://doi.org/10.5281/zenodo.25224505), [joint double-occurrence words](https://doi.org/10.5281/zenodo.25224601), [row classification](https://doi.org/10.5281/zenodo.25266561) and [sharp prime-row limsups](https://doi.org/10.5281/zenodo.25266600). The last quantifier is a limsup. A lower bound for every prime, an extremum on a restricted dyadic interval and a density-one lower bound are three separate research questions.

## 2. Fixed products in progressions give a sharper every-prime theorem

**Published input.** [Koukoulopoulos, *Localized factorizations of integers*, Theorem 2 and Corollary 1](https://arxiv.org/pdf/0809.1072#page=2) give respectively a squarefree localized lower bound and a matching full multiplication-table upper bound. [Xu and Zhou, Theorems 1.1–1.2](https://arxiv.org/pdf/2201.00104#page=2) treat two progressions with much more freedom in their coefficients. Iterating a two-progression result would require the intermediate product set to be a progression. The higher-dimensional theorem avoids that problem.

### Deduction A. Fixed positive progressions

Fix $d\ge3$ and fixed positive integers $t_i,b_i$. Define
$$
 \mathcal P(L)=\left\{\prod_{i=1}^d(t_i+b_i k_i):0\le k_i\le L,\ k_i\in\mathbb Z\right\},
 \quad h_d=\frac{d-1}{\log d},\qquad
 \delta_d=h_d\log h_d-h_d+1.
$$
There are constants $0<c<C$ depending on these fixed data such that
$$
 |\mathcal P(L)\cap[cL^d,CL^d]|\asymp |\mathcal P(L)|
 \asymp \frac{L^d}{(\log L)^{\delta_d}(\log\log L)^{3/2}}. \tag{A}
$$

**Proof.** Set $Y=\lfloor L/4\rfloor$, $x=Y^d$. In Theorem 2 take $k=d-1$, every $y_i=Y$, comparison parameter $c=1$ and separation parameter $1/2$. The size condition $2^dY^{d-1}\le Y^{d-1/2}$ holds eventually. Since the weight $\varphi(m)/m\le1$, we obtain at least the claimed order of distinct squarefree $m\in(x/2,x]$ with a factorization $m=m_1\cdots m_d$. The first $d-1$ factors are in $(Y,2Y]$, the last in $(Y/2^d,Y]$. Choose one such factorization per integer.

Write $g_i=(t_i,b_i)$, $B_i=b_i/g_i$. Let $r_i=(m_i,\operatorname{rad}(B_i))$ and $u_i=m_i/r_i$, with $\operatorname{rad}(1)=1$. Squarefreeness makes $u_i$ a unit modulo $B_i$. Choose $1\le c_i\le B_i$ with $c_i u_i\equiv t_i/g_i\pmod {B_i}$, taking $c_i=1$ when $B_i=1$. Then
$$
 w_i=g_i c_i u_i\equiv t_i\pmod {b_i},\qquad
 \frac{g_iY}{2^d\operatorname{rad}(B_i)} < w_i\le 2b_iY .
$$
For all sufficiently large $L$, each $w_i$ is in its prescribed progression and comparable to $L$. Furthermore
$$
 W=\prod_i w_i=m\prod_i\frac{g_i c_i}{r_i}.
$$
The multiplier belongs to a fixed finite set of rationals. For any output $W$, each possible multiplier determines at most one input integer $m$. This proves bounded multiplicity even if some $m$ has many factorizations. Corollary 1 applied to the ordinary $d$-fold table of side $\max_i(t_i+b_i L)$ proves the upper bound. $\square$

### Application and limit of the improvement

The [quartic draft](../research-notes/fertility-frontiers/typical-quarter/next/typical.md) certifies a finite cover by three odd labels and adds a parity label. Choose one witness for each label once and for all. Each selected quartet gives $t_i=T(V_i)$, $b_i=2T(Y_i)>0$ and the entire box $0\le k_i\le L=\lfloor n/(32A')\rfloor$. The tight padding absorbs $2\sum k_i$. All constants are uniform by finiteness, and $L\asymp n$. Thus, assuming that word certificate, for all sufficiently large $n$ coprime to $2\cdot145568097675$, including every sufficiently large prime,
$$
 |J_2(n)\cap[c n^4,C n^4]|
 \gg \frac{n^4}{(\log n)^{0.506550749\ldots}(\log\log n)^{3/2}}. \tag{B}
$$
The exponent denotes the exact $\delta_4$ above. This improves the draft's $(\log n)^3$ denominator. A finite union of these boxes cannot beat the order in (A). The full row has no such upper bound from this argument. In particular this does not change its guaranteed polynomial degree.

**What to do next.** Search for a fourth pairwise coprime odd donor in the covering certificate. For a candidate period $M$ and each unit $r\bmod M$, require some four pairwise coprime $a_i\mid M$, $A=\prod a_i$, with $r\bmod a_i\in(A/a_i)S_{a_i}$ for all four. Apply the test to $r=n/2\bmod M$ before adding parity. A certificate would deliver degree five with $\delta_5=0.7773368366\ldots$ by the same proof after shrinking the box. Independent success of two smaller covers would not settle the cross-multipliers. No four-odd-label cover is claimed here. For a growing number of factors the constants in (A) are uncontrolled. Retain the growing-product argument in the transition paper.

## 3. Matching the growing-multiplicity transition with fewer prime factors

**Why the distinction matters.** In the [transition draft](../research-notes/fertility-frontiers/typical-quarter/next/transition.md) write $t=\log X$, $L=\log t$, $k=\lfloor\alpha t/L\rfloor$, $0<\alpha<1$, and $\lambda=(1+\alpha)/2$. Its upper bound works for any fixed bound $B$ on $\Omega(n)$, the number of prime factors with multiplicity. Its lower construction works for **every** integer $X<n<2X$ in one reduced class $C\bmod Q$ with $Q=X^{\lambda+o(1)}$, $Q\le X^\lambda$. Only the last sieve step requires $B\ge\lfloor4/(1-\alpha)\rfloor$.

[Li, Zhang and Cai](https://arxiv.org/pdf/2103.13360#page=2) and [Wu, Theorem 1.1](https://www.dml.cz/bitstream/handle/10338.dmlcz/152456/CzechMathJ_74-2024-2_13.pdf#page=3) give least-almost-prime results. Wu's exponent 1.825 by itself says nothing about the number in our specified interval. [Mikawa's Theorem 1](https://projecteuclid.org/journals/tsukuba-journal-of-mathematics/volume-13/issue-2/Almost-primes-in-arithmetic-progressions-and-short-intervals/10.21099/tkbjm/1496161162.pdf#page=1) allows exceptional residue classes. Our one class could be exceptional.

**Reuse the machinery.** The useful inputs are Iwaniec's linear sieve with a factorable remainder and his bilinear estimate, stated together in [Wu, Lemmas 2.1, 2.2 and 4.1](https://www.dml.cz/bitstream/handle/10338.dmlcz/152456/CzechMathJ_74-2024-2_13.pdf#page=4). See also [Lichtman, Definition 2.1 and Theorem 2.10](https://arxiv.org/pdf/2109.02851#page=8). The project already used a related argument in [Round 18](../research-notes/fertility-frontiers/round18/quarter.md) at modulus $X^{1/2+o(1)}$. Its numerical parameters and its assumption about excluded primes do not carry over unchanged. Here the modulus may include powers and **many small primes**. Keep them out of the sieve product.

### Deduction B. A sufficient budget for the transition

Define
$$
 R=\frac1{1-\lambda}=\frac2{1-\alpha},\quad
 G(b)=\frac{\log(4/b)+(b-1)\log((4-4/b)/3)}{\log3},\quad G(1)=\frac{\log4}{\log3}.
$$
For fixed integral $B$, the proposed sufficient condition is
$$
 \boxed{B>R-1+G(b_0)},\qquad
 b_0=\begin{cases}
 7/4-R/4 & 0<\alpha<1/3,\\
 1 & 1/3\le\alpha<1.
 \end{cases} \tag{C}
$$
The simpler option $b_0=1$ works over the whole range, and uses only a one-dimensional sieve with elementary remainder estimates. All inequalities are strict. The table gives sufficient budgets, with no optimality assertion. The last column is rounded.

| $\alpha$ | Draft $B$ | Elementary remainder | Using the bilinear estimate when useful | Right side of (C) |
|---:|---:|---:|---:|---:|
| 0.05 | 4 | 3 | **2** | 1.89594 |
| 0.08 | 4 | 3 | **2** | 1.98715 |
| 0.20 | 5 | 3 | 3 | 2.43738 |
| 0.25 | 5 | 3 | 3 | 2.68293 |
| 0.30 | 5 | 4 | **3** | 2.98695 |
| 0.50 | 8 | 5 | 5 | 4.26186 |
| 0.75 | 16 | 9 | 9 | 8.26186 |

Hence the same candidate two-term maximum of **each** logarithmic statistic, $\log(1+|J_k(n)|)$ and $\log(1+\max J_k(n))$, over those rows is
$$
 \frac{(1-\alpha)^2t^2}{4L}
 +\frac{(1-\alpha^2)(1-\log\lambda)t^2}{4L^2}
 +O_{\alpha,B}(t^2/L^3).
$$
This conclusion imports the combinatorial and optimization parts of the transition draft. The argument here concerns just the new arithmetic step.

### Proof of the arithmetic step

Let $H=X/Q$, $\mathcal A=\{X<n\le2X:n\equiv C\bmod Q\}$, and $V(z)=\prod_{p<z,\ p\nmid Q}(1-1/p)$. The endpoint costs at most one integer. We seek $\gg H/\log X$ elements with $\Omega(n)\le B$. Use sieve density $1/p$ for $p\nmid Q$ and zero otherwise. Mertens' product theorem gives the required upper bound on $V(w)/V(z)$ because deletions only decrease that ratio. Also $V(z)\gg1/\log z$. In the transition construction all primes dividing $Q$ are $O(\log X)$, so for fixed positive powers $z',z$ of $X$ the ratio is asymptotic to $\log z/\log z'$. Even for general $Q=X^{\lambda+o(1)}$, omitted primes above $X^\eta$ have negligible reciprocal sum for fixed $\eta>0$.

**Choice of levels.** In the bilinear range use a sufficiently small fixed $\epsilon>0$ and take
$$
 M=X^{1-3\epsilon}/Q,\qquad N=X^{1/2-4\epsilon}/Q^{3/4},\qquad
 D=MN,\quad y=M/2,\quad z=D^{1/4}.
$$
Then $X^{2/5}<Q<X^{2/3-6\epsilon}$ with slack, and $N$ grows by a power. The bilinear estimate in Wu, Lemma 4.1, applies at both endpoints by subtracting their remainders. For the interval remainder
$$
 r(d)=\#\{n\in\mathcal A:d\mid n\}-H/d,\quad (d,Q)=1,
$$
this bounds a bilinear sum of $r(mn)$ over $m\le M,n\le N$ with separately 1-bounded coefficients on the units by $O(X^{1-\epsilon}/\varphi(Q))=o(H/\log X)$. Shrinking $\epsilon$ in the input estimate if necessary absorbs endpoint cutoffs. Its saving is a fixed power. As $\epsilon\downarrow0$, the limiting ratios $\log D/\log y$ and $\log(2X)/\log y$ tend to $b_0$ and $R$. In particular
$$
 \frac{3/2-7\lambda/4}{1-\lambda}=\frac74-\frac R4.
$$

For the elementary option use $D=H/(\log X)^4$, $y=D^{1/b}$ with $b>1$ fixed sufficiently close to one, $z=D^{1/4}$. Here $r(d)=O(1)$ by CRT. One can use [Suzuki, Theorem 14.8](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=98) with the ordinary bounded linear sieve weights. Both ratios again approach the specified limits as $b\downarrow1$. In both versions keep the chosen parameters fixed while taking $X\to\infty$. Write $b_X=\log D/\log y$ and $b_*=\lim b_X>1$ before passing to the limiting choices.

**Weights.** Let $S$ count elements of $\mathcal A$ free of primes below $z$ and $S_p$ the same count restricted to multiples of $p$. The lower sieve gives
$$
 S\ge H V(z)\big(f(4)-o(1)-O(\eta)\big),\qquad
 f(4)=\tfrac12 e^{\gamma_E}\log 3.
$$
Here $\eta>0$ is the separate small error parameter of the linear sieve and $\gamma_E$ is Euler's constant. On each survivor give weight
$$
 W(n)=\tau-\sum_{\substack{z\le p<y\\p\mid n}}\left(1-\frac{\log p}{\log y}\right).
$$
Discard survivors with $p^2\mid n$ for a prime in this sum. Their count is $O(H/z+y)=o(H/\log X)$ by CRT and the deliberate cutoff $y<H$ by a power. The loss in the lower bound for the weighted sum is at most $\tau$ times this count. For all remaining survivors the penalty is at least $\Omega(n)-\log(2X)/\log y$, since contributions beyond $y$ would be nonpositive even with repetitions. Thus if $\tau<B+1-\log(2X)/\log y$, positive weight forces $\Omega(n)\le B$. This argument requires no claim about large square divisors.

**Upper sieve on prime blocks.** Partition $[z,y)$ into dyadic blocks $[P,P')$ with $P'\le2P$, clipping the last block at $y$. Aggregate the sequences of multiples of the primes in one block with weights $1-\log p/\log y$. Use common upper level $D'=D/P'$ and sieve only to $z'=\min(z,\sqrt{D'})$. If the cutoff shrinks we count a superset, in the correct direction. The sieve parameter lies between 2 and 3. The product ratio and $F(s)=2e^{\gamma_E}/s$ give, uniformly for $p$ in that block, an upper main factor relative to $V(z)$ of
$$
 \frac{2e^{\gamma_E}}{4-\log p/\log z}+O_{b_*}(\eta)+o(1).
$$
Indeed $\log(D/P')$ differs from $\log(D/p)$ by $O(1)$, and $D/y$ grows by a fixed power. Shrinking $z'$ avoids applying a sieve statement outside its stated range.

For the bilinear error use the factorization $(M/P')N$ of the block level. Absorb the outer prime $p$ into the first variable of the remainder. The coefficient at $u=pm$ is bounded by the number of distinct prime divisors of $u$ at least $z$, hence $O(\log M/\log z)=O_\alpha(1)$. The second coefficient is common to the entire block because the sieve is applied to the aggregate sequence. One can take the sieve's small parameter fixed so the number of convolutions is bounded independently of $X$. The choice $y=M/2$ keeps $M/P'\ge 2$ throughout. There are $O(\log X)$ blocks and the power saving absorbs these. For the elementary option summing the absolute errors costs $O(D+D\sum_{z\le p<y}1/p+y)$, which is negligible.

By partial summation over primes, the total weighted penalty divided by $HV(z)$ is at most
$$
 I(b_*)+O_{b_*}(\eta)+o(1),\quad
 I(b)=2e^{\gamma_E}\int_1^{4/b}\frac{1-bv/4}{v(4-v)}\,dv
      =f(4)G(b).
$$
The last identity follows by writing the integrand without $2e^{\gamma_E}$ as $(1/v+(1-b)/(4-v))/4$. The endpoint limit at $b=1$ is finite. By (C), choose $\tau$ strictly between $G(b_0)$ and $B+1-R$, then choose the level parameters and $\eta$ sufficiently small to preserve both strict margins. The total weight is $\gg H V(z)$ and each positive weight is at most $\tau$. This proves the count. Finally $G'(b)=\log((4-4/b)/3)/\log3<0$ in the range used, so the endpoint check at $\alpha=0.08$ covers every smaller positive $\alpha$. $\square$

**What this still leaves open.** At $B=2$ these integers are primes or products of two primes, counted with multiplicity. No positive proportion of primes follows. The result does not prove typical prime growth. A clean referee test is to read the bilinear argument against Wu's two lemmas while independently replaying the elementary option. The latter survives even if the stronger input is removed.

## 4. Why the five-prime calculation should change priority

The [transfer](../research-notes/fertility-frontiers/typical-quarter/transfer.md) targets
$$
 U(y)=\sum_{p\le y}\frac{|S_p|}{p}=y^{1-o(1)},
$$
where $p$ is prime and $S_p$ contains the nonzero three-piece cut counts $E(Y)\bmod p$ for positive prefixes with two-piece count $D(Y)=p$. Its proposed implication is a typical lower coefficient arbitrarily close to $\rho/4$ when the reciprocal mass exponent is $\rho$. The [current internal proposal](../research-notes/fertility-frontiers/typical-quarter/large/review.md) is an exponent $0.05193$ leading to $0.01298$. This is a draft benchmark with inherited dependencies. The [large-prefix note](../research-notes/fertility-frontiers/typical-quarter/large/README.md) proposes an obstruction up to $H(Y)\le p^{4/5}$ and a separate branching obstruction. Neither obstruction alone proves that the remaining witnesses are abundant.

### An absolute ceiling before doing Fourier analysis

For each tuple $u$ suppose the prime must lie in one class modulo $q_u\le X$ and the tuple supplies at most $L_u$ offsets per prime. For primes in $(X,2X]$ the mass generated by these tuples is at most
$$
 \frac1X\sum_u L_u(X/q_u+1)\le2\sum_u L_u/q_u. \tag{D}
$$
This just counts integers before filtering out composites and collisions. In the [thinned construction](../research-notes/fertility-frontiers/typical-quarter/large/thin.md), $q_u\asymp X^{0.805}$, there are five pools of size about $(X^{0.161})^{1+0.00372}$, and the [word transformations](../research-notes/fertility-frontiers/typical-quarter/large/high/words.md) supply six outputs. Thus this particular family contributes at most
$$
 O(X^{5(0.161)(0.00372)})=O(X^{0.0029946}).
$$
This is already below $0.05193$ in the exponent. Even the original unthinned exponent $0.0417956$ recorded in the same note lies below that benchmark. The value of proving placement here is as a test of a method beyond the $4/5$ threshold. It cannot, by itself, furnish the conjectured mass. This comparison concerns the contribution from these specified labels and shifts. A construction adding many new labels, new offsets per tuple or additional lifts requires a fresh count.

### A more useful test for a replacement family

Take the [normalized order-two records](../research-notes/fertility-frontiers/typical-quarter/audit/inputs.md). Write the weak cut series as $h+du+eu^2+\cdots$ and put
$$
 K=2he-d^2-hd.
$$
Multiplication by $(1-u)^{-s}$ sends $(h,d,e)$ to $(h,d+sh,e+sd+\binom{s+1}{2}h)$ and preserves $K$. Under a series product $K/h^2$ adds. At a hit $p=d+sh$ with $0<h<p$, the offset is $K/(2h)\bmod p$ for odd $p$. Also $(d,h)=1$. This gives a cheap way to reject families with too little diversity.

For a block $h\asymp X^\beta$, $h\le X$, let $N_h$ count distinct values of $K$ among eligible records. For each fixed $(h,K)$ every possible $d\bmod h$ satisfies $d^2\equiv-K\bmod h$. There are at most $2^{\omega(h)+1}=X^{o(1)}$ unit roots, where $\omega$ counts distinct primes. There are at most two per odd prime power by factoring the difference of two squares, and at most four for powers of two. CRT multiplies these bounds. For each root and prime there is only one offset from that key. Thus (D) gives
$$
 U_{\rm block}(2X)-U_{\rm block}(X)
 \le X^{o(1)}\sum_{h\asymp X^\beta} N_h/h.
$$
Here the left side denotes the mass provided in this interval by the chosen block. A family meant to carry $X^{1-o(1)}$ mass here needs **at least $X^{1+\beta-o(1)}$ different pairs $(h,K)$**. The same test with $1$ replaced by $0.05193$ screens a proposed improvement to the internal benchmark. A single poor dyadic interval does not refute the cumulative conjecture.

**First experiment.** Generate feasible child pairs, join and lift, then deduplicate by $(h,K)$ before any costly prime search. Retain all attainable unit roots and their minimum shifts for the subsequent placement step. For each logarithmic block track raw words, distinct $(h,K)$, distinct $(h,d\bmod h,K)$, actual prime hits and distinct $(p,E\bmod p)$. Record where the loss occurs. A fast increase in feasible trees alone is weak evidence given the [explicit high-multiplicity constructions](../research-notes/fertility-frontiers/typical-quarter/next/branches.md).

**Second test.** For a subfamily that clears the count, let $m_{p,a}$ count its records producing offset $a\ne0$ at $p$ and write $T=\sum m_{p,a}$, $E_2=\sum m_{p,a}^2$ over one dyadic prime interval. Cauchy gives mass at least $T^2/(2XE_2)$. To reach exponent $\theta$ it suffices to have $T^2/E_2\ge X^{1+\theta-o(1)}$. Compute this ratio as well as the raw hit count. A large first moment together with a poor ratio points to clustering. Using several multiplicity bins can keep a few high-multiplicity offsets from spoiling the test.

## 5. Which analytic results actually fit?

| Literature | Exact use or obstacle |
|---|---|
| [Iwaniec's Jacobsthal bound, stated by Hagedorn, (0.1)](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=1) | For a lift $q=d+sh$ and a product $P$ of forbidden primes coprime to $h$, the excluded shifts are a single translate of the nonunits modulo $P$ by CRT. Thus $O(1+\log^2 P)$ consecutive choices suffice for **one** admissible shift. Primes dividing $h$ are harmless when $(h,d)=1$. In the [two-root construction](../research-notes/fertility-frontiers/typical-quarter/large/five.md) this can replace the existence-only polylogarithmic shift sieve. It supplies neither a count of many shifts nor two simultaneous exclusions per prime. |
| [Pascadi, Theorem 1.3](https://arxiv.org/pdf/2505.00653#page=2) and [Li, Theorem 1.1](https://arxiv.org/pdf/2611.29075#page=2) | Pascadi's $5/8$ for primes uses triply well-factorable weights and a fixed residue. Li's multilinear results also fix the residue. In our five pools, the residue at a prime $h\mid q$ contains $(q/h)d_h$ and varies with the other factors. Neither theorem supplies primes in the single growing class of the transition, even when the modulus exponent is numerically below a quoted level. |
| [Bettin–Chandee](https://arxiv.org/abs/1502.00769), [Wright](https://arxiv.org/abs/2604.25177) and [Pascadi, Theorems 1.1–1.2](https://arxiv.org/pdf/2611.34917#page=2) | These are relevant to inverse phases. The near-pair test below has two directions of inversion in its coefficients. A separate factorization and a range check are needed before applying a trilinear bound. |
| [Katz–Tao, §§2–3](https://arxiv.org/pdf/math/0102135#page=3), [Green–Ruzsa](https://arxiv.org/abs/1712.02108), [Tao, §1](https://arxiv.org/pdf/2511.15135#page=2) | The relevant finite problem is the six observed slopes $0,\ldots,5$ with target $\infty$. Bounds obtained by choosing a different slope family do not automatically apply. The reduction below gives a reusable test. |
| [Farnamfar, recent preprint](https://arxiv.org/pdf/2611.19594#page=2) | Its principal three-direction exponent concerns $C(\{0,1,\infty\};-1)$. Our inner fiber needs $v-2u$ from $u,v,u+v$, hence a different cross-ratio. The six values in the orbit of $-1$ under permutations reduce to $\{-1,2,1/2\}$, excluding $-2$. The conditional-copy method is a lead. Substituting the record exponent is invalid. |

### A quantitative check on the Fourier approach

In the [signed near-pair test](../research-notes/fertility-frontiers/typical-quarter/large/high/pairs.md), consider coprime $q,q'\asymp X^\xi$. For close fractions write $k=tq'-t'q$ up to a multiple of $qq'$ with $0<|k|<qq'/X$. Then
$$
 t\equiv k\overline{q'}\pmod q,\qquad t'\equiv-k\bar q\pmod {q'} .
$$
The [coefficients](../research-notes/fertility-frontiers/typical-quarter/large/high/spectral.md) include products of local Fourier sums $U_h(-tr)$. The inverse of the opposite denominator now enters every active factor. Treating these as separate bounded coefficients in $q$ and $q'$ would drop their dependence on the other variable.

Even if this were separated with a phase of frequency just $k$, Pascadi's Theorem 1.2 assumes $A\ll N^{1/14}$ with $N\asymp X^\xi$. The four-factor case allows $|k|$ up to order $X^{0.288}$ versus $X^{0.046}$ in that theorem. With five factors the comparison is $X^{0.610}$ versus $X^{0.0575}$. This rules out the direct substitution. Theorem 1.1 has a longer range for one frequency, with a separate cost of summing over frequencies. For one shared prime the reduced determinant and shared local factors require a separate analysis.

A worthwhile pilot would isolate a single separable phase and calculate its coefficient norms **after** summing over labels. Proceed only if the final savings beat the losses relative to the required signed bound $o(M^2/\log X)$. Success on the pilot alone does not settle the estimate.

### Transferring a genuine six-slope inequality

Suppose over the rationals $|\pi_\infty(E)|\le(\max_{0\le i\le5}|\pi_i(E)|)^\sigma$ for arbitrary finite $E$, where $\pi_i(x,d)=x+id$, $\pi_\infty=d$. Lift each selected modular pair to representatives in $[0,p)$. A modular image at slope $i$ lifts to at most $i+1$ integers per value. Distinct directions stay distinct. Therefore $|D|\le(6m)^\sigma$ if each modular image has size at most $m$. Conversely, any such modular estimate uniform over arbitrarily large primes implies the rational estimate up to its constant by clearing denominators and avoiding the finitely many primes causing a collision. To remove a constant over the rationals, encode Cartesian powers of the integer examples in a sufficiently large base with no digit collisions and take roots. A rational theorem with $\sigma<143/82$ would improve the [six-slope draft](../research-notes/fertility-frontiers/typical-quarter/large/high/projection.md) in exponent. The existing four-slope Lean inequality has a different status.

There is also a hard ceiling for this route alone. Choose $B>11$ and for $\epsilon_i\in\{0,1\}$ put $d=\sum_{i=0}^5\epsilon_i B^i$ and $x=-\sum_{i=0}^5 i\epsilon_i B^i$. There are 64 directions and each observed projection forgets at least one bit, so its size is at most 32. Repeating in disjoint blocks of six digits and reducing at sufficiently large primes shows $\sigma\ge6/5$. Thus no uniform six-slope argument using only these cardinalities can guarantee an offset exponent exceeding $5/6$ of the direction exponent. Additional arithmetic structure would be needed for a lossless transfer.

## 6. One independent project already has a proof candidate

The [intermediate-capacity note](capacity-fibers.md) gives two explicit 3-uniform outputs with triples $(F_1,F_2,F_3)=(1,3,18)$ and $(1,7,18)$, followed by an amplification proof. It yields arbitrarily many distinct middle counts at a common endpoint pair within each family. The proof uses just the forward definition, a finite table and a positive cut recurrence. It could be audited independently of all analytic estimates above. The open direction is a power lower bound in the common hare count.

## Recommended order of work

1. **First paper.** Have the progression step of Section 3 checked with both choices of level. Keep the elementary result irrespective of the stronger one. Audit the upper transition separately. This is the best opportunity to strengthen a main theorem while keeping its proof modular.
2. **Short combinatorics paper.** Independently derive the seed records of the capacity proposition and search asymmetric joins for many more distinct middle values. Recheck the two He manuscripts if full copies become available.
3. **Every-prime result.** Insert (A) in the quartic draft after the word construction. Seek another independent factor if a higher degree is the aim.
4. **Long project.** Make (D), the $(h,K)$ count and the multiplicity ratio the admission tests for any new family. Keep the existing analytic family as a benchmark. The typical quarter and the prime-only growing-multiplicity lower bound remain open.

**Reproduction.** From the literature directory run `python3 -B check_frontiers.py`. The [script](check_frontiers.py) bounds logarithms by rational series for the displayed budgets, tests the progression conversion with non-coprime starts and steps, reconstructs the word tables, compares the join recurrence with a forward example and checks chains through eight leaves. Finite calculations cannot establish the asymptotic lemmas or priority.
