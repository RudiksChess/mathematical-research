# A superlinear supply of coprime restricted paths

This is a proposed proof for review. Write $U(y)$ for the number of [restricted histories](../round10/testable.md) with $H\le y$ and $\gcd(H,D_H)=1$. There are no side factors. I obtain
$$
 U(y)\ge y^{287/250-o(1)}. \tag{1}
$$
The counted paths start at $B_2$, end with an ordinary step, and have a nonempty hare- and tortoise-positive prefix before their final fresh maximum. Their **full cut polynomials** are distinct. This does not control collisions after projection to the two integers $(H,D_H\bmod H)$ and does not impose primality on $H$.

## 1. Paths and orders modulo primes

Use the [polynomial construction](../round10/polynomials.md). Write $z=(1-u)^{-1}$, $K=z-1+z^{-1}$ and $\Phi=zK=z^2-z+1$. Start at $P_0=z^2+z^3$. A letter $(s,d)$ uses $d=0$ and $s=0$ or $s\ge2$, or $d=1$ and $s\ge1$. With $H_i=P_i(1)$ put
$$
 P_{i+1}=z^2\frac{z^{s_i}K^{d_i}P_i-H_i}{z-1}. \tag{2}
$$
The polynomial has nonnegative integer coefficients, is monic and has lowest degree two. Indeed the two modes send a monomial $z^a$ after padding to $z^2+\cdots+z^{a+1}$ or $z^2+\cdots+z^a+z^{a+2}$. The binary sum is $D_i=P_i'(1)$.

Full polynomial decoding here needs only a sixth-root test. From $P_{i+1}$ recover $F=[z^2]P_{i+1}+(z-1)P_{i+1}/z^2$. Then $\operatorname{ord}_0 F=s_i-d_i+2$ and $\deg F=s_i+d_i+\deg P_i$. To distinguish the modes, recover $s_i-d_i$ first. After that shift is removed, the input is $\Phi^{d_i}P_i$. All $P_i$ have a nonzero value at a primitive sixth root $\zeta$: this holds for $P_0$, and $|P_i(\zeta)|<H_i$ since the coefficients at degrees two and three are positive. Since $K(\zeta)=0$, (2) propagates nonvanishing. Thus one reads $d_i$ and then $P_i$ uniquely. Counts increase strictly so the initial polynomial identifies the end of reversal.

Until Section 4 restrict the alphabet to $s\le96$, and draw letters independently with any fixed full-support probabilities. All degrees are at most $3+98n$ through time $n$ and $\log H_i=O(n)$ there, by evaluation at any fixed small positive $u$ as in Section 5. For a prime $p$ define
$$
 e_i(p)=\operatorname{ord}_{z=1}(P_i\bmod p).
$$
This order is finite by monicity, and $e_i\ge2$ is equivalent to $p\mid H_i,D_i$. If $e_i>0$, (2) implies $e_{i+1}=e_i-1$ exactly. Call $i$ a **gate** for $p$ when $e_i=0$. At a gate $i$ the next gate is $i+1+e_{i+1}$, known as soon as letter $i$ has been exposed. Call $e_{i+1}$ the jump at this gate. We prove
$$
 \Pr\big(\max_{0\le i\le n,\ p\ \mathrm{prime}}e_i(p)\ge\lceil n^{1/4}\rceil\big)=o(1). \tag{3}
$$

## 2. What a large terminal order forces

Work over $\mathbb F_p$, fixing a prefix through state $P_b$. Write $J=\lfloor k/200\rfloor$ for a large target $k$. If $1\le m\le J$ and $e_{b+m}\ge k$, reverse (2) for $m$ letters. Modulo $(z-1)^k$ one obtains
$$
 P_b\equiv R(z)=
 \sum_{h=0}^{m-1} H_{b+h}
 \frac{(z-1)^h}{z^{2h}}
 \prod_{i=b}^{b+h}z^{-s_i}K^{-d_i}. \tag{4}
$$
All denominators here are invertible at one. The omitted final term has order at least $k+m$. A common denominator for all these sums is $B=z^{98J}\Phi^J$ of degree $100J$. Each summand is bounded at infinity, so $BR$ is a polynomial of degree at most $100J$. Since $100J<k$, (4) determines $R$ uniquely as a rational function, **even if the future length $m$ is unspecified**. Indeed two numerators would have difference divisible by $(z-1)^k$.

There are only $O(n)$ possible primes for this event, determined before the suffix is drawn. Each must divide the integer
$$
 [(z-1)^{100J+1}]\,B P_b, \tag{5}
$$
where the coefficient means Taylor expansion at one. This coefficient is strictly positive: with $v=z-1$, $B=(1+v)^{98J}(1+v+v^2)^J$ has all coefficients positive and $P_b(1+v)$ is positive through its degree. It is bounded by $B(2)P_b(2)\le \exp(O(n))$ when $J\le n$. This gives the claim by counting distinct prime divisors.

For an admissible continuation, expose letters in order and at each step replace $R$ by
$$
 z^2(z^{s_i}K^{d_i}R-H_i)/(z-1).
$$
This is precisely the remaining sum in (4) with indices restarted. Write $\operatorname{ord}_\infty$ for denominator degree minus numerator degree after cancellation. If the first gate among the remaining letters occurs $a$ positions later, the order at infinity of the remaining sum is exactly
$$
 a+\sum_{i=0}^a (s_{b'+i}+d_{b'+i}), \tag{6}
$$
where $b'$ is the current state index. Indeed among nonzero terms in (4) their orders are strictly increasing. Thus at a gate the value of the next $s+d$ is forced by the current remaining sum. If it is zero as a rational function, no gate can remain.

Let $\rho=\max_v\Pr(s+d=v)<1$. For a given prime and prefix, an admissible continuation of prescribed length containing at least $l$ gates has probability at most $\rho^l$. At each successive gate the current state and rational function are known before drawing its letter. Failure to encounter the gate within the allowed length also precludes success. Conditioning successively gives the bound without any sum over possible gate positions.

A second consequence applies when the next gate is exactly $h$ positions away and must be included in the suffix. By (6), a sum of $h+1$ independent copies of $s+d$ is forced to have one value. The probability is $O(h^{-1/2})$, uniformly over the unspecified terminal length $m\le J$. For the elementary concentration bound, choose two distinct atoms of positive mass. Represent the law as a mixture containing a fixed positive proportion of a fair coin on these two atoms. The number of coin draws is at least a constant times $h$ except with probability $O(1/h)$ by Chebyshev. Condition on their positions and on all other draws and apply the central binomial coefficient bound.

## 3. Iterating the two bounds

Put $l=\lceil(\log n)^2\rceil$, $k_0=\lceil n^{1/4}\rceil$ and, for $0\le i<40$,
$$
 J_i=\lfloor k_i/200\rfloor,\qquad k_{i+1}=\lfloor J_i/(2l)\rfloor.
$$
All $k_i$ are at least $n^{1/5}$ for sufficiently large $n$, since the number of iterations is fixed.

Consider any gate $t<n$ with jump at least $k_i$. It has $t+1\ge J_i$ by the degree bound, and the last $J_i$ letters ending at $t$ include this gate. For each fixed $i,t$, condition on the prefix at $b=t+1-J_i$. By (5) there are $O(n)$ candidate primes for the jump. For each the probability of the jump with at least $l$ gates in this suffix is $\le\rho^l$. Summing over $i,t$ and these primes costs $O(n^2\rho^l)=o(1)$. This removes the many-gate case for every level.

In the other case put $h=k_{i+1}$. Fewer than $l$ gates in $J_i$ letters ending at a gate force a run of at least $h$ consecutive nongates. Each such run follows a gate of jump at least $h$, possibly before the start of the suffix. The initial order is at most one and cannot account for the run. Choose the **last** gate $u<t$ with jump at least $h$. Its next gate $v=u+1+e_{u+1}$ lies in this suffix, since at least one such jump ends there. There are fewer than $l$ gates from $v$ through $t$, and each gap between successive ones is at most $h$ by the choice of $u$. Thus
$$
 v\le t,\qquad t+1-(v-h)\le h+(l-1)h+1\le J_i. \tag{7}
$$
In particular $t$ is among the next $l$ gates after $u$.

Conversely, given the history through letter $u$ and the prime $p$, the probability that **any** such successor $t$ exists is $O(h^{-1/2})$. The time $v$ is known, $v-h\ge u+1$, and the $h$ letters from $v-h$ to $v-1$ are at nongates. If $v\ge n$ no successor exists. Otherwise expose the prefix to $v-h$, then use (4) with target $k_i$ and the window in (7). The first gate is $v$. Formula (6) forces the sum of the $h+1$ independent letters through $v$ in the sense above. The bound therefore holds conditionally on the history through $u$. This argument makes no conditioning on future failures of the many-gate case.

A jump of size $k_0$ or greater outside the discarded event now produces a chain of 41 gates for one prime in chronological order, with jumps at least $k_{40},k_{39},\ldots,k_0$ and consecutive members related as in (7). At the first gate there are at most $n$ choices of time and, after drawing that letter, $O(n)$ choices of prime dividing the new positive count. At every subsequent level the conditional expected number of admissible successors is $O(l h^{-1/2})$, since there are at most $l$ of them and the preceding probability estimate applies. Whether a specified pair is admissible is known through its second letter, so iterating conditional expectations counts the chains. Equivalently sum over fixed choices of the rank of each successor among the next $l$ gates and condition at those stopping times. The expected number is
$$
 O(n^2)\big(O(l n^{-1/10})\big)^{40}=o(1).
$$
All positive orders decrease until a new gate, so this proves (3).

## 4. Restoration lemma

Let $P$ be a monic polynomial with nonnegative integer coefficients and at least two nonzero terms, $\deg P=O(n)$, $\log P(1)=O(n)$. Suppose all orders at one modulo primes are at most $k=\lceil n^{1/4}\rceil$. There is a suffix of exactly $k$ ordinary letters, each with $s\ge2$, giving $\gcd(H_{\rm end},D_{\rm end})=1$ and
$$
 H_{\rm end}\le P(1)\exp(O(k\log^2 n)).
$$
All shifts can be taken at most $2\lceil\exp(1000\log^2 n)\rceil$. With the classical fundamental lemma of sieve theory they can instead be bounded by $2n^C$ for an absolute integer $C$, with overhead $\exp(O(k\log n))$. This version in particular preserves polynomial word length for input words of length $O(n)$.

**The determinant.** At any current polynomial write
$$
 P((1-u)^{-1})=H+Du+Eu^2+\cdots,\qquad N=2HE-D(D+H).
$$
If $P=\sum c_j z^j$, then $N=\sum_{i<j}c_i c_j(i-j)^2>0$. Nonmonomiality persists under the allowed shifts. A fresh ordinary letter of shift $s$ gives
$$
 H'=D+sH,\quad D'=H'+E+sD+\binom{s+1}2H,
 \qquad 2HD'=(H')^2+3HH'+N.
$$
Thus it suffices to avoid the one class $s\equiv-D/H\pmod p$ at each prime $p\mid N$ with $p\nmid H$. Indeed this prevents new orders at least two at every gate, including in characteristic two. All existing positive orders drop by one, regardless of the shift. After $k$ steps all orders are at most one.

**Size during restoration.** Let $M=\lceil\exp(1000\log^2 n)\rceil$ or $n^C$ as appropriate and use shifts in $[M,2M]$. At $u=1/M$ the initial evaluation is at most $P(1)(1-1/M)^{-O(n)}=O(P(1))$. By (2) each ordinary step increases this evaluation by a factor at most $Mz^{1+2M}=O(M)$. As each evaluation dominates its count, this proves the claimed overhead throughout. The degrees stay $O(n+kM)$, so $N\le H^2(\deg P)^2$ at the current state gives $\log N=O(n)$ uniformly. There are $O(n)$ primes to avoid.

**Elementary choice of the shift.** Put $Z=n^4$ and first impose the conditions for primes at most $Z$. Let $\mathcal P$ be this subset of primes and take $j$ the smallest odd integer at least $200\log n$. By CRT the count meeting any specified subset of the forbidden congruences equals $(M+1)$ times the product of the corresponding reciprocals, with error at most one. Bonferroni through order $j$ lower bounds the number avoiding them all by
$$
 (M+1)\left(\prod_{p\in\mathcal P}(1-1/p)
 -\frac{(\sum_{p\in\mathcal P}1/p)^{j+1}}{(j+1)!}\right)
 - (j+1)Z^j .
$$
The product is $\gg Z^{-1/2}=n^{-2}$ by including two and every odd integer from three through $Z$, since their reciprocal sum is at most $\tfrac12\log Z+O(1)$ and their reciprocal squares sum to $O(1)$. The factorial error is $o(n^{-2})$ by $\sum_{p\le Z}1/p\le4\log n$ and $m!\ge(m/e)^m$. For the exponential choice of $M$, $(j+1)Z^j=o(M/n^2)$. Larger prime conditions remove only $O(n(M/Z+1))=o(M/n^2)$ choices. This proves existence by elementary means.

**Polynomial shifts.** Alternatively apply the [fundamental lemma, conditions C1–C2](https://websites.umich.edu/lagarias/675notes/Estimate5-2015.pdf) at $Z=n^4$ and a fixed integer parameter $v$ large enough to give relative error less than $1/2$. CRT gives weight one on the selected primes and absolute remainder at most one per squarefree divisor. One may translate the interval by CRT so that all forbidden classes are zero. Mertens' theorem gives C2 uniformly for these subsets with dimension one. The product is $\gg1/\log n$ and the summed remainder is $O(Z^v)$. Taking $C>4v+2$ makes this negligible, as are the larger prime conditions. This proves the alternative bound.

## 5. Counting the survivors

Use $u_0=1/16$, $z_0=16/15$ and the evaluation bound
$$
 P_{i+1}(z_0)\le w(s_i,d_i) P_i(z_0),\quad
 w(s,d)=(z_0/u_0+d u_0 z_0^2)z_0^s .
$$
It follows immediately from (2) and $K=1+u^2 z$. All weights exceed two. For $\sigma=287/250$ the [integer certificate](sieve.py) verifies
$$
 \sum_{s\le96,\ d\ \mathrm{allowed}}w(s,d)^{-\sigma}>1.0008.
$$
Use the summands normalized to sum to one as the letter probabilities. Set $n=\lceil 2\log y\rceil$, $Y=y\exp(-\sqrt n)$, and stop at the first weight product exceeding $Y/(w_{\max}P_0(z_0))$. This occurs by step $n$, and every stopped prefix has $H\le Y$. Realize the walk as the first part of a length-$n$ experiment. By (3) the stopped prefixes eligible for Section 4 have total probability $1-o(1)$. Each prefix has probability at most $O(Y^{-\sigma})$. Append one deterministic restoration suffix per eligible prefix. The elementary overhead $\exp(O(n^{1/4}\log^2 n))$ fits within $\exp(\sqrt n)$, so every resulting history is counted by $U(y)$. Distinct stopped prefixes are incomparable under extension. Thus the completed histories and, by decoding, their polynomials remain distinct. This proves (1).

## 6. What is still missing

Let $C(y)$ count all unordered pairs of distinct coprime restricted histories with equal $(H,D_H\bmod H)$. Any bound $C(y)\le y^{1+\delta}$ eventually with $\delta<37/125$ would already give a fixed power of growth of the [reciprocal mass](../round10/residues.md). Indeed use just the $N=y^{287/250-o(1)}$ histories constructed above, thinning if needed. Their number of distinct records is at least $N^2/(N+2C(y))$ by Cauchy. Dividing by $y$ leaves a positive power since $2(287/250)-2=37/125$. This is a weaker collision hypothesis than the proposed linear one.

Even (1) alone does not imply an improvement in the prime-row limsup. The [prime distribution criteria](../round10/analytic.md) need information about attainable offsets for individual prime counts. The restoration lemma only removes common divisors. In particular it does not turn the path count into a count of prime labels or distinct residues.

## 7. Checks

Run `python3 sieve.py` in this directory. The [output](sieve.txt) includes a certified lower bound for the finite weight sum. For weight $w=A/B$, the program verifies $m^{250}A^{287}\le 10^{2000}B^{287}$ before contributing $m/10^8$. This is the only computation used for (1). The remaining tests check order descent and restoration on 1,024 short histories, and the rational reconstruction on a path with order 1,023 modulo two. In that example two ordinary shifts of 62 give $z^{66}$ and then $z^2(z-1)^{127}$ modulo two. Continuing with zero shifts makes the jump sizes grow. This shows why the uniform probability estimate in (3) cannot be replaced by an assertion that every bounded-letter path has small orders.

## 8. A prime count after two more lifts

Here is a transfer to cut polynomials with **prime** counts. Fix $\sigma>1$ and suppose that for every large $y$ there are at least $y^{\sigma-o(1)}$ distinct cut polynomials from eligible words with the following properties.

* The polynomials have nonnegative integer coefficients, lowest degree two, positive variance, $H\le y$ and $\gcd(H,D)=1$.
* They have degree $y^{o(1)}$ uniformly, with $T>0$ and multiplicity at most two.

For every large $X$ the number of distinct cut polynomials obtainable with **prime** $p=H\in(X,2X]$, $p\nmid D$, and a fresh final maximum above a nonempty hare- and tortoise-positive prefix is at least
$$
 X^{1+(5/12)(\sigma-1)-o(1)}. \tag{8}
$$
This uses classical analytic estimates. The [side-factor family](survival.md) therefore gives exponent $7/6$ and the restricted family above gives $1+37/600$. Indeed their degrees before restoration are $O(\log y)$ and the total increase from their restoration steps is $y^{o(1)}$ in either proof. Neither application needs a separate assumption on the size of higher derivatives.

### Choice of moduli

Fix $0<\lambda<5/12$ and $0<\tau<1/10$, and set $y=X^{\lambda/(1+\tau)}$, $S=y^\tau=X^\gamma$. For each input choose a first ordinary shift $s\in[S,2S]$, giving
$$
 q=H'=D+sH\le y^{1+\tau+o(1)}=X^{\lambda+o(1)},\qquad
 D'=D_H(P').
$$
Here $D/H\le\deg P=y^{o(1)}$. For primes $r\le Z=\lceil\log X\rceil^4$ or $r\mid N=2HE-D(D+H)$, require $r\nmid q$. A prime dividing $H$ imposes no condition since $(H,D)=1$. Every other prime excludes one class. The Bonferroni argument of Section 4 with $n=\lceil\log X\rceil$ leaves $\gg S/(\log X)^2$ choices. In fact $\log N=O(\log X)$ and its large prime divisors remove only $O((\log X)(S/Z+1))$ shifts. Thus $q$ is free of prime factors at most $Z$ and $(q,D')=1$ by the determinant identity.

We require a lower estimate on primes in the class $D'\bmod q$ simultaneously for the retained shifts. The argument below allows us to discard $o(S/(\log X)^2)$ additional shifts per input. It uses the [smoothed explicit formula in round 9](../round9/analytic.md#checking-the-analytic-input-and-closing-a-uniformity-issue) but the moduli here need be neither squarefree nor smooth.

Choose a fixed small height exponent $\nu>0$ with $\nu<1/100$ and $\lambda+\nu<5/12$. Write $w=1-\Re\rho$ for a nontrivial zero. The [log-free estimate of Klurman, Mangerel and Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) counts $O((Q^2T)^{3w})$ primitive zeros through conductor $Q$ and height $T$ in the region $1-\Re\rho\le w$, $0\le w\le1/2$. For $d>1$ dividing $q$, necessarily $(d,H)=1$, so there are at most $S/d+2$ shifts with $d\mid q$.

* Take $\eta=\log\log X/(10\log X)$. Discard shifts for which some $1<d\le X^\nu$ dividing $q$ has a primitive zero through height $X^\nu$ with $w\le\eta$. Even with $Q=T=X$ there are $O((\log X)^{9/10})$ such zeros. Each relevant conductor exceeds $Z$, so the loss is $o(S/(\log X)^2)$.
* For $X^\nu<d\mid q$ similarly discard shifts at any fixed threshold $0<9\xi<\min(\nu,\gamma)$. At most $O(X^{9\xi}(S X^{-\nu}+2))$ shifts are lost, again negligible.

### Primes for the selected moduli

For the remaining shifts, apply the explicit formula with a fixed nonnegative smooth weight supported in $(1,2)$ of positive integral. Divide contributions by $X$ after summing over characters. The principal term is the integral plus $o(1)$ by the prime number theorem. The prime powers above exponent one, change to primitive characters, heights above $X^\nu$, and zeros on or to the left of the critical line contribute $o(1)$ by the estimates in round 9 since $\lambda+\nu<1/2$. Small conductors have $w>\eta$; on bins $[\eta+j/\log X,\eta+(j+1)/\log X]$ the same log-free estimate with $Q=T=X^\nu$ bounds the error by
$$
 O(\exp(-(1-9\nu)(\eta\log X+j))).
$$
Their total tends to zero. For the other conductors all relevant zeros have $w\ge\xi$. The classical [bounds (1.4) and (1.5) recorded on page 2 of Chen, Gupta and Li](https://arxiv.org/pdf/2507.08296v2#page=2) together give a cumulative count over all characters modulo $q$ of at most
$$
 (q X^\nu)^{(12/5)w+o(1)}
$$
at each fixed $0<w<1/2$. Indeed $\min(3/(1+w),3/(2-3w))\le12/5$. At $w=1/2$ use ordinary zero counting. Since $(12/5)(\lambda+\nu)<1$, partition $[\xi,1/2]$ into finitely many fixed bins $[b,c]$ with $(12/5)(\lambda+\nu)c-b<0$. Summing $X^{-w}$ over each bin costs $o(1)$. Orthogonality now gives $\gg X/(q\log X)$ primes in the target class.

### Distinct completed polynomials

For each such prime $p$ append a second ordinary lift with shift $(p-D')/q$. This is an integer at least two since $D'\le q\deg P'\le X^{\lambda+\gamma+o(1)}$. The determinant at $P'$ is positive and at most
$$
 q^2(\deg P')^2\le X^{2\lambda+2\gamma+o(1)}<X
$$
for the chosen parameters. In particular $p$ cannot divide it, so the output has $p\nmid D_H$ by the same identity. Separated joins and fresh maxima preserve the stated word conditions. Reverse the last two ordinary steps using (2): at each one, the recovered input $F=z^sP$ has lowest degree $s+2$, so both shifts and the original polynomial are determined. There is no collision at the level of full polynomials. In total the count is at least
$$
 y^{\sigma-o(1)}\,S X^{1-\lambda-o(1)}
 =X^{1+\lambda(\sigma-1)/(1+\tau)-o(1)}.
$$
Let the fixed parameters approach $5/12$ and zero, respectively, to get (8). Using instead the **preprint** [CGL v2, Theorem 1.2, all-modulus estimate](https://arxiv.org/pdf/2507.08296v2#page=3), the exponent $12/5$ can be replaced by $7/3$, hence $5/12$ by $3/7$. Neither version ensures enough distinct residue pairs. The count in (8) may concentrate on a sparse subset of the primes or on many polynomials representing the same residue.
