# Review packet for the lower coefficient 0.01265

**Rudik Rompich · internal mathematical review**

For the row of tortoise counts at a fixed hare count $m$, on targets with every letter occurring twice, the [proposed conclusion](../transfer.md) is a lower bound on the logarithm of the number of distinct entries. In an interval $[X,2X]$, outside $O(X^{1-\eta})$ exceptions for some $\eta>0$, the proposed bound is $0.01265(\ln m)^2/\ln\ln m$. The proposed conclusion concerns typical integers. It is weaker than a typical coefficient $1/4$.

I found no counterexample in the following audit. Section 6 proposes a stronger coefficient **0.01298** using a more precise bound on the highest moment and counting the earliest of three shifts first. I give a new choice of growth rates that allows a short inclusion–exclusion argument throughout the construction. This removes the polynomial-length sieve from the list of required inputs. I have not independently verified the external Dirichlet nonvanishing theorem or formalized the typical-row proof. The order of quantifiers and the precise claims imported below matter.

## 1. What must enter the fixed-order descent

Logarithms in the construction are binary unless written $\ln$. The record of $P$ to order $k$ is $X_i=((z\partial_z)^iP)(1)$ for $0\le i\le k$. Equivalently one can use the Taylor coefficients at one over $\mathbb Q$. Write $b=X_0$, $D=X_1$, $N=bX_2-D^2$. A unit means $(b,D)=1$. Normalization allows translation of the exponents by an integer and preserves $b$. In order two the normalized key is $(b,D\bmod b,N)$.

Fix $K=2^{240}$, $\sigma=57/40$ and $\epsilon=10^{-5}$. For each sufficiently large real $L$, the fixed-order argument requires distinct normalized unit records through $K$, with one monic nonnegative polynomial from a realizable word per record. It requires
$$
 \log \#\text{records}\ge (1-\epsilon)L,\qquad
 \log b\le (1/\sigma+\epsilon)L,\qquad
 \log\deg P\le 600 L/K^{3/2}.
$$
All words here have both counts positive, with multiplicities at most two. Only the final transfer requires every multiplicity to equal two. We can thin to log cardinality at most $L$.

Here is an alternative route to these inputs. Set $T=4L/\sigma$, $a=\log T$, and take
$$
 n=\lceil a^{100}\rceil,\quad r=\lfloor T/(4(n+3a))\rfloor,\quad
 M=\lceil T/a^{40}\rceil,\quad Z=T/a^{70},\quad k_0=\lfloor T/a^{20}\rfloor.
$$
The inequalities to watch are $r/Z=O(a^{-30})$, $Z/M\le a^{-30}$, $M/k_0=O(a^{-20})$ and $k_0\log T=o(T)$. In particular $k_0$ eventually exceeds $2K$. No practical threshold follows from this argument.

## 2. A sieve adequate for the new scales

Let $u$ grow, forbid at most one residue at each of $O(u)$ primes, and take an interval of $J\ge 2^{(\log u)^4}/2$ integers. At least $J/(\log u)^C$ survive for a fixed absolute $C$ and sufficiently large $u$.

First use primes $p\le x=u^4$. For $s=1+1/\ln x$, expanding the finite Euler product and comparing with the integral of $t^{-s}$ gives
$$
 \sum_{p\le x}1/p\le e\sum_{p\le x}p^{-s}
 \le e\ln\prod_{p\le x}(1-p^{-s})^{-1}\le e\ln(1+\ln x).
$$
Hence the product of the allowed fractions is at least $(1+\ln x)^{-2e}$. Stop inclusion–exclusion at an odd integer $j\sim(\log u)^2$. This is a lower bound since $\sum_{i=0}^j(-1)^i\binom mi=(-1)^j\binom{m-1}j$ for $m>0$. Applied to the main terms the omitted absolute tail is bounded by $\sum_{i>j}(e\ln(1+\ln x))^i/i!$, smaller than every fixed negative power of $\log u$. Each intersection costs at most one rounding error by CRT. Their sum is at most $(1+x)^{j+1}=2^{O((\log u)^3)}$. Larger primes remove at most $O(u(J/x+1))$ integers by a union bound. This proves the claim.

For ordinary shifts $P\mapsto Q=z^2(z^sP-b)/(z-1)$ the identities
$$
 q=Q(1)=sb+D,\qquad 2bQ'(1)=q^2+3bq+N
$$
follow by expanding at one. We use the sieve at primes dividing $2N$ outside $b$, excluding $q\equiv0$. At primes dividing $b$ the order of vanishing at one drops by one modulo that prime. At every other prime the new order is at most one. A single lift from a unit thus stays a unit, and bounded initial orders can be reduced to one by repeated lifts. Positive variance keeps $N>0$.

## 3. The entropy input and the all-primes issue

Write $\mathcal L(f)=z^2(f-f(1))/(z-1)$, $B_j=\mathcal L(z^j)$ and $A=z-1+z^{-1}$. Begin with $P_0=\mathcal L(B_4)$. Letters act by $P_i=\mathcal L(M_iP_{i-1})$ where
$$
 M_i=z^{s_i}A^{d_i}R_i,\qquad R_i=\prod_{j=2}^{150} B_j^{m_{ij}}.
$$
Take $d_i\in\{0,1\}$, $0\le s_i\le300$, $0\le m_{ij}\le8$, excluding $(d_i,s_i)=(0,1),(1,0)$ and requiring $d_i m_{i2}m_{i3}=0$. The [word operations](../../round10/polynomials.md#the-family) implement these letters by separated joins, fresh maxima and doubled maxima. In the doubled mode the contribution of $z^j$ in $z^{s_i}R_iP_{i-1}$ replaces the final $z^{j+1}$ of $B_j$ by $z^{j+2}$. Here $j\ge3$. Monicity, positivity at degrees two and three, and a mean exponent above three persist, since the mean after each step is at least half the padded mean plus $3/2$. Counts grow by at least a factor two.

To check that the lists are distinct, at $|\zeta|=1$, $\zeta\ne1$, induct on $P(\zeta)\ne0$ and $|A(\zeta)P(\zeta)|<P(1)$. The inductive inequality and consecutive support give $|M(\zeta)P(\zeta)|<M(1)P(1)$, which gives nonvanishing for the next polynomial. With $h=|\zeta-1|$, one has $A(\zeta)=1-h^2$. For $h\le\sqrt2$ use consecutive support. Otherwise the new ratio is bounded by $2(h^2-1)/(h g)\le3/g<1$, with $g$ the padded mean. The same proof starts at $B_4$ as input of the seed lift. Recover $F=MP$ from $Q=\mathcal L(F)$ as $[z^2]Q+(z-1)Q/z^2$. In descending order $j=150,\ldots,2$, the multiplicity at a primitive $j$th root minus the previously recovered contributions from proper multiples of $j$ reads off the signed multiplicities of $B_j$, using $A=zB_6/(B_2B_3)$. A negative entry occurs exactly in doubled mode. The order at zero now gives $s_i$. This also decodes subsequent ordinary lifts with arbitrary large shifts.

Take $u=37/1000$, evaluate at $z=1/(1-u)$, and use $W=zM/u$. Each step increases the evaluation by at most this factor. Write $e_p=\sum_j m_j(p^{\nu_p(j)}-1)$ for the order of $M$ at one in characteristic $p$. Give letters probability proportional to $W^{-\sigma}(885/1000)^{e_2}(992/1000)^{e_3}$. The only imported numerical inequalities here are the [rational bounds](../../round18/analytic.md#2-certificate-for-the-law) proved by [finite arithmetic](../../round18/analytic.py) for this alphabet. They imply
$$
 \max_p \mathbb E e_p<0.99887,\qquad
 \mathcal H-\sigma\ell\ge \log(1.31)/1000>0,\qquad \ell=\mathbb E\log W,
$$
where $\mathcal H$ is the entropy per letter in bits. The sign of the tilts matters in the entropy inequality.

Take $m=\lfloor n/(\ell+\delta)\rfloor$ independent letters for sufficiently small fixed $\delta>0$. By concentration the sum of log weights is at most $m(\ell+\delta/2)$ and each typical list has probability at most $2^{-m(\mathcal H-\delta/2)}$, with probability tending to one. We must also enforce a uniform order bound. Here is a shorter parameter choice for the [stopping argument](../../round11/survival.md), including the dependence on the chosen endpoint.

* Put $B=\lceil(\log m)^2\rceil$, $D_0=10^6$. Degrees of $M_i$ and all $e_p$ are below $D_0$. With probability $1-o(1)$ the sum of $1-e_p$ on every interval of length at least $B$ is at least its length divided by 2000. Bounded independent variables have an exponential lower-tail bound by applying Markov to the exponential with a sufficiently small fixed parameter. Only primes through 150 need checking. Condition on these sides and the modes. The remaining shifts are independent with maximal atom $\rho<1$ and a uniform positive mass at both two and three. The maximal atom of a sum on any $h$ indices is $O(h^{-1/2})$, by extracting a fixed positive mixture of fair choices between two and three, then applying the central binomial bound.
* Fix $p$ and let $v_i$ be the order of $P_i$ at one modulo $p$. Step $i$ is active if $h_i=M_i(1)P_{i-1}(1)$ is nonzero modulo $p$, known before the shift. Otherwise $v_i=v_{i-1}+e_{i,p}-1$. With $c=(z-1)/z^2$, for any $l<t$ in the field of rational functions,
$$
 P_l=\sum_{i=l+1}^t\frac{h_i c^{i-l-1}}{\prod_{j=l+1}^i M_j}
       +\frac{c^{t-l}P_t}{\prod_{j=l+1}^t M_j}.
$$
* For threshold $k$, put $J=\lfloor k/(1000(D_0+5))\rfloor$. If $t-l\le2J$ and $v_t\ge k$, the last fraction has order at least $k-2JD_0$. For all such continuations, including different endpoints, the rational sum is unique given the prefix and $p$. Indeed each candidate has numerator and denominator degrees at most $2J(D_0+3)$ using the full product and $z^{2(t-l)}$ as denominator. The cross difference has degree below $k/10$ but order above $0.9k$. At infinity the term from the first active $g$ has strictly highest degree, equal to $-(g-l-1)-\sum_{i=l+1}^g(s_i+d_i+\deg R_i)$. This forces one **integer** value of the shift sum through $g$. Subtract that first term after exposure and repeat.
* To count windows of length $\le J$ with many active steps one must bound the prime list **before** exposing the shifts. Multiply by $Q=z^{302J}\prod_{i=l+1}^{\min(l+J,m)}(z^2-z+1)^{d_i}R_i$. This clears denominators and makes the rational sum a polynomial of degree below $k/2$, while the remainder now vanishes to order at least $k$. Thus $p$ divides $[x^{\lfloor k/2\rfloor}]Q(1+x)P_l(1+x)$ for large $k$. If the product has degree below this index then the identity would hold with zero remainder, impossible by monicity. Otherwise the coefficient is positive since $z^2-z+1=1+x+x^2$ and the remaining factors have nonnegative coefficients in $z$. It has $O(m)$ bits for the thresholds used here. With at most $O(m)$ primes per window and $O(m)$ terminal windows per threshold, the probability of any success with at least $B$ actives is $O(m^2\rho^B)$ by sequentially forcing their shifts.
* Start $k^{(0)}=\lceil\sqrt m\rceil$. For twelve successive levels take the current $J$ above, $H=\lfloor J/(2B)\rfloor$ and $k^{(j+1)}=\lfloor H/2000\rfloor$. All these quantities are $m^{1/2-o(1)}$. Suppose an active $t$ reaches the current threshold. Its last $J$ steps exist, since otherwise degree alone rules out success. Outside the many-active event, at least $H$ inactive steps precede some active $g$ in this window. An earlier active $i$ immediately preceding that run exists by the initial bounded order and drift. Drift gives $v_i\ge k^{(j+1)}$, and $t$ has rank at most $B$ among the actives after $i$. This gives a backward chain.
* Count those chains forwards, without conditioning on absence of the bad windows. At the earliest proposed index condition through that index. Any prime there divides its positive count, so $O(m^2)$ pairs of indices and primes suffice over all such conditionings. In each forward link specify the rank of $t$ among the next active steps. From the history at $i$, inactivity determines $g$ before drawing any further shifts. Expose through $l=g-H-1\ge i$. Since $t-l\le2J$, the forced sum through $g$ has conditional probability $O(H^{-1/2})$ even though $t$ can vary. The rank-defined endpoint is a stopping time and success is measurable there. Iterating conditional probabilities bounds the chain probability by $m^{2-12/4+o(1)}=o(1)$. The final inactive run can add at most $D_0B$ by drift. Thus all final orders are at most $2\lceil\sqrt m\rceil$ with probability tending to one.

Restore units with $2\lceil\sqrt m\rceil$ further ordinary shifts in $[J_n,2J_n]$ where $J_n=\lceil2^{(\log n)^4}\rceil$. Throughout these extra lifts the degree is $O(m+\sqrt m J_n)$, the increase in log count is $O(\sqrt m(\log n)^4)=o(n)$ and $\log(2N)=O(n)$ by $N\le b^2(\deg P)^2$. Thus Section 2 with $u=n$ applies at every step. Restoring with a deterministic admissible choice preserves distinctness by decoding. Combining the high-probability events and absorbing the fixed entropy slack gives at least $2^{\sigma n}$ distinct units with
$$
 2^{\kappa n}\le b\le2^n,\qquad \deg P\le E=2^{2(\log n)^4}=T^{o(1)}
$$
for some fixed $\kappa>0$. This last degree replaces the polynomial degree assumption in the original [private-prime argument](../../round17/private.md). In particular $nE=o(M)$.

## 4. Recovering factors and projecting to fixed order

Make $r$ independent uniform selections from a fixed set of $\lceil2^{\sigma n}\rceil$ inputs. For each take a uniform admissible ordinary shift in $[M,2M]$. The count $q$ lies between $2^{\kappa n}$ and $2^{n+3a}$, and the lifted polynomial has degree at most $3M$. Section 2 applies since $\log M\sim a\gg(\log n)^4$ with ratio tending to infinity. For all prime powers
$$
 \Pr(p^v\mid q)\ll (\log n)^C(p^{-v}+1/M).
$$
Indeed if $p\mid b$ the event is impossible, and otherwise only one class of shifts is possible. The expected log weight on primes $\le Z$ is $O((\log n)^C((\log Z)^2+nZ/M))=o(n)$, summing the geometric terms over all integers and using $v\log p\le2n$. Conditional on one position, each of its larger primes divides another count with probability $O((\log n)^C r/Z)=o(1)$. The expected log weight on these shared larger primes is also $o(n)$.

By Markov, in at least half of the tuples all but $o(r)$ positions have private log weight at least $\kappa n/2$ above $Z$. Indeed the expected fraction failing is $o(1)$, so twice this expectation suffices as a deterministic failure cap. Fix a successful shift realization for each successful input list and retain a common number $r'=r-o(r)$ of good positions in their original order. Deletion positions and discarded inputs cost at most $r+o(r)(\sigma n+1)=o(T)$ bits. The resulting input lists number at least $2^{\sigma T/4-o(T)}$.

Record at each position its shift and a list of private prime indices in the **product count**, stopping on first reaching $30Mn/k_0$ bits of private weight. This is possible since $M/k_0=o(1)$. There are at most $1+30Mn/(k_0\log Z)$ listed primes per position, even if the last prime is huge. The product count is at most $2^{T/4}$, so each index costs $O(a)$ bits. Thus these instructions cost $O(a+Mn/k_0)=o(n)$ bits per position.

To see why equal product Taylor records through $k_0$ and equal instructions force the same list, let $p$ be a listed prime of product valuation $v$. The specified factor has a simple root at one modulo $p$, with value zero modulo $p^v$. Successive digit corrections lift the root to an integer $x\equiv1\pmod{p^v}$ giving zero modulo $p^{(k_0+1)v}$. Equal Taylor records give the same divisibility in the other product. All its other factors are units at $x$ by privacy. Thus the two polynomials $U_P=(z^sP-b)/(z-1)$ at this position have a common zero modulo $p^{(k_0+1)v}$ after dropping the invertible $z^2$.

If the two inputs $P,\widetilde P$ differ, a common complex root $\xi$ of their $U$ would have degree $d\le E$ by $\widetilde bP(\xi)-b\widetilde P(\xi)=0$ and monicity. Every conjugate has modulus greater than one by consecutive support and $U(1)>0$. Hence the absolute norm of this algebraic integer is at least two, giving $2^s\le b^d\le2^{nE}$, impossible. The nonzero resultant has log size at most $20Mn$ by Hadamard on at most $6M$ rows of norm at most $2^{2n}$. Yet it is an integer polynomial combination of the two $U$ by the Sylvester adjugate. Its log size is therefore at least $(k_0+1)30Mn/k_0$ by simultaneous divisibility over the listed primes. This contradiction proves recovery.

Separated joins realize the products. Discarding the instructions costs $o(T)$ bits, giving at least $2^{L-o(L)}$ exact records through $k_0$. Every modular order at one is at most $r<k_0/2$, and the degrees have logarithm $O(a)$. Thin to log cardinality at most $L$.

Apply the [growing-order projection](../../round17/rootadic.md) with bit budget $T$. Its sieve uses a prime $p\in(T^{20},T^{21}]$, $d=\log p$ and intervals of length comparable to $p^B$ where $B\ge8(T/(dk))^{2/3}$ at $k\le k_0$. In particular $Bd\ge 8d^{1/3}(T/k_0)^{2/3}\gg a^{41/3}$, so Section 2 with $u=T$ applies. The allowed fractions exceed $T^{-3}$ eventually even after deleting multiples of $p$. All other estimates use only $k_0\log T=o(T)$ and the bounds already established. In particular
$$
 \sum_{k>K}^{k_0} \left(T/k^{3/2}+(T/k)^{2/3}a^{1/3}\right)
 \le 2T/\sqrt K+3(T^2k_0a)^{1/3}=2T/\sqrt K+o(T).
$$
The respective loss in log cardinality, increase in log count and final log degree are at most $600T/\sqrt K$, $400T/\sqrt K$ and $200T/K^{3/2}$ up to $o(T)$. This gives Section 1, since $800/\sigma<600$ and $K$ is fixed. In the later [fixed-order sampling](../lower-new.md#sampling-residues-before-choosing-coordinates) the progression parameter has length at least $\ell^U-O(1)$ where $U=\lceil(uL/\log\ell)^{9/10}\rceil$ for fixed $u>0$, $L^{20}<\ell\le L^{21}$. Its logarithm dominates $(\log L)^4$. The progression multiplier is invertible at every forbidden prime by the choice of $\ell$, so Section 2 applies with sieve parameter $L$.

## 5. Referee checklist for the rest of the proof

1. **Growing projection.** In [the arithmetic graph](../../round17/rootadic.md#3-an-arithmetic-graph-inside-a-box) check distinct colors modulo $p$ within a walk. The polynomial comparing two walks uses $2m-1$ consecutive degree increments, which fit since $2m\le|J|$. The endpoint lower bound needs $(7B/8-1)/13>B/16$, equivalent to $B>16$. Orient the graph before the conditional shift draw. For the entropy of a discrepancy use a trial probability $p^{-h}$, avoiding a constant error per level. In counting simultaneous crossings it is the gap of at least $k/4$ between coordinate groups that forces at most $1+8B/k$ slopes. One should check these inequalities for each integer $k$, as the number of steps tends to infinity.
2. **Fixed projection.** Check the [discrete conditional entropy proof](../discrete.md) at each fixed $k$ with strict input exponent below $k(k+1)v_k/4$. The conditional entropy is needed for an actual law with enough admissible shifts for each retained input. A bound on the number of images at just one shift would lose the growth in cardinality. Check [the position lemma](../shifts.md#1-position-before-mass) using $(k-2)v_k>(k-1)v_{k+1}$ before identifying normalized classes. Conditional on each bin of [two](../audit/schedule.md) or [three](../audit/three.md) previous lifts, the selected prime may vary by bin. The bin must be recoverable up to bounded ambiguity from the **centered** shift and the exact output. In the three-lift calculation the loss is $\max(0,2r-s-(k-3)(v_k-r))$ with $s$ an actual chosen exponent. Upper bounding $s$ before subtracting it would be unsafe. Only finitely many orders remain. A uniform error over bins follows by taking a violating sequence of bins if uniformity failed.
3. **Reciprocal mass.** The [finite descent](../audit/three.py) gives log count and log degree below $AL$ with $A=2.793$ eventually. In subtracting count cost from cardinality gain use the same actual sum of exponents on both sides. This leaves $(1-1/\sigma-2\epsilon)L-o(L)>s_0L$, where $s_0=0.298$. Thin the set of normalized order-two keys to reciprocal mass $S\in[2^{s_0 L},2^{s_0 L}+1]$.
4. **Prime counts.** The needed input is [PsiBound](../../../../formalizations/prime-quarter/PrimeSupply.lean), namely a single absolute bound $O(\sqrt x\ln^4(bx))$ on the error in the reduced-class von Mangoldt sum with main term $x/\varphi(b)$. The repository [instantiation](../../../../formalizations/prime-quarter/full/Complete.lean) applies a bridge from Dirichlet nonvanishing. The [build record](../../../../formalizations/prime-quarter/full/RESULTS.md) reports the imported libraries and scope. This review treats that input as a dependency. A single prime per class would be insufficient. For $y=2^{YL}$, $Y=5.885$, the margin $Y/2-A=0.1495$ absorbs the error and higher prime powers uniformly. There are $\gg y/(b\log y)$ primes in $(y,2y]$ congruent to $D$ modulo $b$. The shift $(p-D)/b$ is legal since $D\le 2^{2AL}$. Discarding $p\mid2N$ removes $O(1)$ per key. Each remaining offset equals $N/(2b)\bmod p$ by Section 2.
5. **Duplicate cost.** Distinct keys with a common hit and equal offsets force $p\mid b'N-bN'$. This determinant cannot vanish since $(N,b)=1$ and the hit fixes the residue of $D$ once $b$ agrees. It has $O(L)$ bits. At most $2^{AL}S$ keys give relative duplicate cost $O(L2^{(2A+s_0-Y)L})=o(1)$. The corresponding absolute bound need not tend to zero. Hence the [dyadic offset mass](../transfer.md) exceeds $y^{0.05063}$ eventually since $0.05063<s_0/Y$. This counts witnessed offsets only. It does not imply that any particular modulus is necessary to realize one.
6. **Typical rows.** The [transfer audit](../audit/transfer.md) requires the same uniform prime estimate for an auxiliary prime law. Check the exact cancellation of the overlap factor $g/\varphi(g)$, the diagonal of paired auxiliary primes, and the bound on the incomplete-period error before subtraction. For $\theta=0.05061,\delta=0.05062,\lambda=0.49995,\epsilon'=0.00001$, verify $4(0.01265)<\theta<\delta<0.05063$, $2(\lambda+\epsilon')<1$ and $\theta\lambda(1-\lambda-\epsilon')>0.01265$. These strict margins allow replacing $R(X)$ by $R(m)$ uniformly on $(X,2X]$. The word completion must recover an unordered multiset of auxiliary primes including repetitions.

The checks in [review.py](review.py) are supplementary. From the typical-quarter directory run `python3 -B large/review.py | diff -u large/review.txt -`. The inequalities in Sections 2–4 concern limits and do not follow from finite experiments.

## 6. A stronger third-bin bound

I obtain a candidate dyadic exponent $0.05193$ and typical coefficient $0.01298$ under the same dependencies. Two refinements of the [three-lift argument](../audit/three.md) suffice. The first uses the form of a polynomial after one long ordinary lift. The second counts the **earliest** shift first.

### 6.1. The highest moment in a single fiber

Use the conventions of that argument for fixed $k\ge4$. Let the current centered shift scale be $M$, with the three preceding scales $R,T,H$ in reverse order. In this section $T$ is a shift scale, independent of the bit budget in Sections 1–4. Write $v,r,s,t$ for the respective exponents in bits per $L$, with
$$
 v>r>s>t>0,\qquad (k-2)(v-r)>r.
$$
The logs of the scales equal the exponents times $L$ up to rounding. Put
$$
 E_R=R^{-1}+(T/R)^2,\qquad g=\min\{r,2(r-s)\}.
$$
Thus $E_R\ll 2^{-gL}$. The input of the current step is itself the result of a lift of padded mean $x\in[R,2R)$, with the previous centered exponents $W$ satisfying $\mathbb E W=0$ and $|W|=O(T)$. Let $X_i$ be the moments **after** translating this current input by the negative floor of its mean. Then
$$
 \frac{X_k}{b}=c_k x^k+O_k(R^k E_R),\qquad
 c_k=\int_0^1(u-1/2)^k\,du. \tag{1}
$$
Indeed, before translation the raw moment of order $j\ge1$ divided by mass equals
$$
 x^{-1}\mathbb E\sum_{i=2}^{x+W+1} i^j
 =\frac{x^j}{j+1}+O_j(R^{j-1}+R^{j-2}T^2).
$$
The sum is a polynomial in $x+W$ of degree $j+1$ with leading coefficient $1/(j+1)$. The linear perturbation of its leading term averages to zero and all terms of order at least two obey the stated error since $T=o(R)$. This proves the formula including $j=1$. The translation subtracts $x/2+O(RE_R)$, and the binomial theorem gives (1). In particular the variance $V$ satisfies $V=x^2/12+O(R^2 E_R)$, since subtracting the squared fractional mean from the translated second moment costs at most one.

Take two possible inputs for the same current shift and exact order-$(k-1)$ output. The centered records differ by a multiple of $(1,-S,\ldots,(-S)^k)$, with $M\le S<2M$. The elementary line comparison first gives
$$
 \frac{|b-b'|}{\max(b,b')}\ll_k (R/M)^k,\qquad
 |V-V'|\ll_k R^2(R/M)^{k-2}=o(R).
$$
The variance expansion forces $|x-x'|=O(RE_R)$, so (1) controls the **difference** of the two normalized highest moments by $O_k(R^k E_R)$. To see the improvement for mass without assuming equal mass, write $m_i=X_i/b$ and similarly $m_i'$ for the other input. The line equality is
$$
 (b-b')\big((-S)^k-m_k'\big)=b(m_k-m_k').
$$
The absolute value of the parenthesis is $\gg M^k$ by $R=o(M)$. Substituting the resulting improved mass bound back into every coordinate yields
$$
 |m_i-m_i'|\ll_k E_R R^i(R/M)^{k-i},\qquad 1\le i\le k.
$$
By expanding differences of products and using $M>R$, the difference of third central moments $C=m_3-3m_1m_2+2m_1^3$ is $O_k(E_R R^3(R/M)^{k-3})$. No alignment of the previous histories is needed in this comparison.

### 6.2. Recovering the earliest lift

Define
$$
 \lambda=\max\{0,2r-s-(k-3)(v-r)-g\},\qquad Z=2^{\lambda L}.
$$
Bin by $\lfloor R\ln b\rfloor,\lfloor V/R\rfloor,\lfloor C/(RTZ)\rfloor$. The three indices have bounded ambiguity at fixed current shift and exact output by Section 6.1, since $E_R R^3(R/M)^{k-3}\ll RTZ$.

Fix one representative before the three preceding lifts. Its degree is $o(H)$, and their padded means in chronological order are $h,y,x$ at scales $H,T,R$. The estimates needed from [the polynomial moment calculation](../audit/three.md#2-a-smooth-description-of-three-successive-lifts) are
$$
 b=b_0hyx,\quad V=x^2/12+O_*(T^2),\quad
 C=xy^2/48+O_*(RH^2+T^3).
$$
The errors include first derivatives with respect to the three logarithmic variables. The calculation only uses the first six moments of the fixed representative. It applies unchanged at $k=4$ since that representative has order seven, and the current input supplies moments through four.

Compare two histories in one bin from this representative, and put $a=|\ln(x/x')|$, $d=|\ln(y/y')|$, $e=|\ln(h/h')|$, $D=a+d+e$. The count bin gives $e\le a+d+1/R$. The variance bin gives $a\ll 1/R+(T/R)^2 D$. The third bin gives
$$
 |\ln(x/x')+2\ln(y/y')|\ll Z/T+((H/T)^2+T/R)D.
$$
The last inequality uses $xy^2,x'y'^2\ge RT^2$. Since $2d$ is bounded by its left side plus $a$, absorption gives $D\ll Z/T$.

If $\lambda<s-t$, this gives $|h-h'|\ll HZ/T=o(1)$. The fractional part of $h$ is fixed by the original representative, so the first lift agrees exactly. Now $e=0$, hence $d\le a+1/R$ by the same count bin and $a\ll1/R$ by the variance bin. Consequently $|y-y'|\ll T/R=o(1)$, forcing the same second lift. Finally $|x-x'|=O(1)$ gives boundedly many third lifts. Thus each bin contains at most a constant times the number of order-$(k+3)$ representatives. **There is no factor $Z$ in this bound**, even in the step where $\lambda>0$.

### 6.3. Finite schedule and strict margins

Use the initial schedule of [the input audit](../audit/inputs.md#1-a-shorter-route-with-fixed-constants) through step 201 with $\eta=1+10^{-7}$ instead of $1.001$. Its initial degree margin is unchanged. For $k\ge201$ the main terms have consecutive ratio at least $(k+2)/k>(k-1)/(k-2)$, and the additive terms have ratio $(1+1/k)^{4/3}>(k-1)/(k-2)$ by Bernoulli. Start the remaining caps at
$$
 B_i=(1+3072\cdot2^{-40})/(1-4\eta/(i+1)),\qquad i=200,201,202.
$$
The [tail estimate](../audit/schedule.md#4-a-finite-schedule) gives these caps and the upper bound $4\eta B_{201}/(201\cdot202)+2^{-30}/201$ on $v_{201}$. Use this upper bound only in the first position comparison. For $k=200,\ldots,3$ take
$$
 j_k=\begin{cases}3&4\le k\le197,\\2&\text{otherwise},\end{cases}\qquad
 v_k=\eta\max\left(\frac{k-1}{k-2}v_{k+1},\frac{4B_{k+j_k}}{k(k+1)}\right),\quad B_{k-1}=B_k+v_k.
$$
For $j_k=3$ all three preceding exponents are actual values. The [exact check](review.txt) proves $\lambda<s-t$ at every such step, with $\lambda>0$ only at four. The two-lift proof still applies at the other steps. The strict cardinality margins therefore allow the same fixed-order estimate within each bin, and the same entropy summation across bins, gaining $v_kL-o(L)$ bits per step.

The log count coefficient is at most $1/\sigma+\epsilon+B_2-1+o(1)<2.7218$ eventually. The log degree is also below $2.7218L$. The reciprocal mass exponent still exceeds $1-1/\sigma-2\epsilon-o(1)>0.2982$ in the sense of a lower bound. Use $A=2.7218$, $s_0=0.2982$, $Y=5.742$ in Section 5. Then
$$
 Y-2A-s_0=0.0002,\qquad 0.05193<s_0/Y.
$$
Thus the proposed dyadic exponent is $0.05193$. For the transfer take $\theta=0.051925,\delta=0.051927,\lambda_{\rm tr}=0.499999,\epsilon'=10^{-7}$. Then $2(\lambda_{\rm tr}+\epsilon')<1$ and $\theta\lambda_{\rm tr}(1-\lambda_{\rm tr}-\epsilon')>0.01298$. This is a proposed strengthening subject to the same inherited proof obligations, including the uniform prime estimate.

## Independent check on the upper-bound catalogue

The [prefix upper bound](upper.md) has a separate finite dependency. Its rebate subtraction requires a set of distinct codes closed under taking children. I compared the full multiplicity tables against [a second enumeration](review_catalogue.py), constructing each new list from the complete previous list at half the count cutoff. This is sufficient because the parent count is at least twice the product of its child counts. Each multiset is written in nondecreasing order of child index. The check uses the binomial expansion of $z^n$ and the second-lift formula $zS(KS(P))$ with $K=1+u^2z$.

For each power of two through 512 the multiplicities agree on the entire tuple of bin index, actual count, capped balance, lower count bound in units of $1/32$ and uncapped balance. The final list has 150349 codes and 104988 different tuples. This check covers the catalogue only. The estimates for asymptotic convergence and the proof of code realizability are separate. Run `python3 -B large/review_catalogue.py | diff -u large/review_catalogue.txt -` from the typical-quarter directory.
