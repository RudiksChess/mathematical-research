# A centered product test for the prime quarter

**Rudik Rompich · Round eighteen · proposed theorem with a combinatorial hypothesis**

For each prime $p$ take a nonempty subset $S$ of its [eligible offsets](../round14/quarter.md). Put $n=|S|$. Let $P_r$ be the probability that two independent ordered products of $r$ uniform elements of $S$ agree modulo $p$. Use
$$
 E_r=(p-1)P_r-1=\sum_{\chi\bmod p,\ \chi\ne1}
 \left|n^{-1}\sum_{v\in S}\chi(v)\right|^{2r}. \tag{1}
$$
The equality is character orthogonality. Subtracting the principal term matters. The [earlier test](../round16/energy.md) applied Hölder to all characters together. Here we first fix the conductor, so its participating local characters are all nonprincipal.

**Conditional result.** Fix an integer $r\ge4$. Suppose for arbitrarily large $y$ there are $y^{1-o(1)}$ primes $p\in(y,2y]$ with eligible subsets satisfying uniformly
$$
 E_r\le p^{(45-12r)/65+o(1)}. \tag{2}
$$
Then the [prime-row upper coefficient](../round8/upper.md) $1/4$ is attained along an unbounded sequence, simultaneously for log height and log cardinality. This uses [Chen, Gupta and Li, Theorem 1.2, smooth clause](https://arxiv.org/pdf/2507.08296v2#page=3). With only the classical density estimates replace the exponent in (2) by $(3-r)/5$. The test for any one fixed $r$ suffices. In particular the new targets at four and six are
$$
 E_4\le p^{-3/65+o(1)},\qquad E_6\le p^{-27/65+o(1)}.
$$
This is a statement about **excess over uniform product collisions**. It asks for more precise mixing than an uncentered $p^{-1+o(1)}$ estimate while allowing a smaller support than the earlier sufficient second- and third-product tests.

## 1. Proof and frequency

Follow the [earlier explicit formula and selection](../round10/analytic.md#proof). Fix $7/15<\lambda<1/2$, $\tau>0$, $X=\exp(y^{1/(1+\tau)})$, and $A$ a selected product of $\lfloor\lambda\log X/\log y\rfloor$ distinct primes from this pool. Thus $A=X^{\lambda+o(1)}$. Use the same uniform measure on the CRT classes with components $(A/p)S_p$ at the selected factors, writing $S_p$ here for the chosen subset. Put $h=2r$, $\alpha=1/\lambda$, and $\eta=(45-12r)/65$. For **exact conductor** $d>1$ dividing $A$, the sum of $h$th powers of the absolute Fourier coefficients is
$$
 \prod_{p\mid d}E_r(p)\le d^{\eta+o(1)}.
$$
This uses squarefreeness, unit multipliers and the principal value one on all other factors. It applies even when a factor has zero centered moment.

For height $X^\nu$, every divisor $d$ is $X^\nu$-smooth. At distance $w$ from real part one use
$$
 F(w)=\min\{3w/(2-3w),30w/13,3w/(1+w)\}.
$$
These bounds are [the classical pair and the smooth estimate](https://arxiv.org/pdf/2507.08296v2#page=2). In a fixed bin $[b,c]$ in the remaining strip $[\xi,1/2]$ at most $(d X^\nu)^{F(c)+o(1)}$ characters contribute, with individual error $O(X^{-b}\log X)$ before multiplying by the Fourier coefficient. At the last endpoint one uses ordinary zero counting. Hölder at each conductor, then summation over $A^{o(1)}$ divisors, gives an exponent in base $A$ at most
$$
 \max\left(0,\frac{(h-1)F(c)+\eta}{h}\right)
  +\frac{h-1}h\frac\nu\lambda F(c)-\alpha b+o(1).
$$
The maximum is needed since $\eta<0$.

For $0\le w\le1/2$ the minimum of $2hw-(h-1)F(w)$ is $\eta$. The first branch through $7/30$ is concave after subtraction, the middle branch has slope $(30-4h)/13<0$, and the final branch is increasing after subtraction from $3/10$ onward. The value at $3/10$ is negative and gives the minimum. Classically omit $30w/13$ and use the same check at $1/4$, giving $(3-r)/5$. The maximum term above is therefore at most $2c$. Since $\alpha>2$ and $F(c)\le (12/5)c$, choose $\nu$ sufficiently small before $\xi$, then take a sufficiently fine fixed mesh. Each exponent is negative. The terms outside this strip and prime powers are already controlled by [the conductor deletions and smoothing argument](../round10/analytic.md#proof), which require only the pool size and fixed margins.

The prime mean over the attainable classes thus has positive normalized main term with vanishing relative error. If $|S_p|\ge p^{\delta-o(1)}$ on the chosen pool, this yields $X^{1-\lambda+\lambda\delta-o(1)}$ distinct primes in $(X,2X]$. The [independent wraps](../round16/energy.md#2-weighted-prime-estimate) give at least $\exp((\lambda(1-\lambda)/(1+\tau)-o(1))R(P))$ distinct values each at least as large on each such prime row $P$. Take a diagonal sequence with $\lambda\uparrow1/2$, $\tau\downarrow0$. In the [frequency notation](../round14/quarter.md) this gives $f\ge(1+\delta)/2$ for both statistics.

## 2. What the target forces

Parseval and the power mean inequality give
$$
 E_r\ge ((p-1)/n-1)^r/(p-2)^{r-1}.
$$
Thus (2) requires $n\ge p^{12/65+4/(13r)-o(1)}$. In particular the test at six requires exponent $46/195$. The proposed explicit prime supply in this round remains far below that exponent. A family giving only $p^{o(1)}$ offsets cannot meet (2). An entire multiplicative coset of a proper subgroup also fails, since some nonprincipal character has bias one there.

There is a sharper finite obstruction. Write $r=2k$, $e_j=n^jP_j$ and $\mu=n^{2k}/(p-1)$. Let $C(x)$ count quotients of two ordered $k$-fold products with ratio $x$ and $R(x)$ quotients of two single elements. Then
$$
 E_{2k}=\frac{p-1}{n^{4k}}\sum_x(C(x)-\mu)^2,
 \qquad C(1)=n^k e_k.
$$
Indeed the equation between two quotients becomes equality of two $2k$-fold products upon cross multiplication. For $x\ne1$ and $n\ge k+1$, $C(x)\ge a R(x)$ with $a=k^2(k-1)!(n-2)_{k-1}$, using falling factorials. Choose the two unmatched positions, then $k-1$ distinct common elements other than the unmatched pair, and order them on the other side. Every counted tuple has unique unmatched positions. Since $\sum_{x\ne1}R(x)^2=n^2(e_2-1)$, this gives
$$
 E_{2k}\ge\frac{p-1}{n^{4k}}\left((n^k e_k-\mu)^2+(a-\mu)_+^2 n^2(e_2-1)\right).
$$
At the threshold size $n=p^{12/65+4/(13r)+o(1)}$ for $r=4,6$, $\mu=o(n^{k-1})$. Permutations of distinct entries give $e_j\ge j!-O_j(1/n)$. The lower bounds are therefore $(20-o(1))p/n^4$ and $(360-o(1))p/n^6$, respectively. Constants matter for finite tests even when the exponent criterion absorbs them.

## 3. Finite evidence and its limits

The [enumerator](energy.py) uses [tight words, separated products and both lift modes](../round10/polynomials.md#the-family). It starts with $B_j$ or $L(Kz^j)$ for $j\ge3$ in the latter case, and allows products by $B_i$ in nondecreasing order between lifts. For the doubled initial step one uses two descending tight blocks of parameters two and $j-1$ and a repeated maximum. Later doubled steps use the current polynomial and a tight word of parameter $s+1$ for $s\ge1$. The last recorded step is always ordinary with $s=0$ or $s\ge2$, so its nonempty prefix is positive under both rules. For parent count $H$, raw moments $D,X_2$, and prime $p=D+sH$, the residue is $(HX_2-D^2)/(2H)$ modulo $p$. Remove zero residues and duplicates. The comparison family uses only ordinary steps without side factors. These are lower sets of realized offsets, with no optimality or completeness assumption.

For exact computation choose a primitive root and tabulate discrete logarithms. Pack the coefficients of the corresponding cyclic polynomial in radix $2^{8w}>n^6$. Multiplication by the original polynomial is a sum of shifts followed by folding degrees modulo $p-1$. The coefficient sum is at most $n^6$, so no carry occurs. After $r$ multiplications the sum of squares counts the collisions. Direct residue enumeration independently checks these moments through prime 257. The [stored output](energy.txt) lists interval start $y$, prime count, sum of support sizes, minimum, upper median, maximum, and numbers passing at four and six, first with (2) and then with the classical bounds. All tests set the asymptotic slack to zero.

Across the four disjoint intervals with $1024\le y\le8192$, all **1,728** primes passed each of the four tests for the enlarged family. The ordinary comparison passed 9 and 4 respectively with (2) and zero with the classical thresholds. In $(8192,16384]$ the enlarged support had minimum 65, upper median 120 and maximum 183. An independent enumeration of the offset pairs, including primes from 11 through 31 omitted in the table, gave the same 164,024 distinct pairs for the full family. No inference on the limiting exponents follows from these ranges.

## 4. A barrier for the smaller family

There is an asymptotic reason to use side factors in this approach. Even allowing **both** modes in the [restricted histories](../round14/pressure.md#1-statement), the number of histories of count at most $2y$ is $O(y^{263/229})$ by that upper estimate. Each history supplies at most one pair of count and residue. For any fixed $r\ge4$ a successful pool for (2) would require at least
$$
 y^{1+12/65+4/(13r)-o(1)}
$$
such pairs by Section 2, whereas $263/229<1+12/65$. This rules out using just those histories, even with perfect decoding. It also rules them out for the classical test since its limiting support exponent is $1/5$. It does not exclude prime attainment through another test or another construction. The ordinary comparison in Section 3 is contained in these restricted histories. The larger pool is not subject to that path count.

## 5. An unmatched-factor test for any order

The same idea works for odd orders and shows exactly where a tempting stronger estimate at six would break down. Put $a=\lfloor r/2\rfloor$, $b=r-a$. Let $C(x)$ count ratios $A/B=x$ of products of tuples of lengths $a,b$ respectively, and $L(x)$ count only pairs sharing at least $t$ factors with multiplicity, $1\le t\le a$. The sum of $L$ is at most $\binom at\binom bt t! n^{r-t}$ by marking matched positions. With $\mu=n^r/(p-1)$,
$$
 \frac{n^{2r}E_r}{p-1}=\sum_x(C(x)-\mu)^2
 \ge \sum_x L(x)^2-2\mu\binom at\binom bt t! n^{r-t}.
$$
Indeed at each $x$ the square is at least $(L(x)-\mu)_+^2$. The equality $A/B=C'/D$ is $AD=BC'$. Choose the $r$ entries of $A,D$ distinct. Use all permutations to form $B,C'$ putting $j\ge t$ entries of $A$ in $B$. Exactly $j$ entries of $D$ then occur in $C'$. Each contributes a distinct counted quadruple. Thus
$$
 \sum_x L(x)^2\ge (n)_r a! b!\sum_{j=t}^{a}\binom aj\binom bj .
$$
For $n=p^{\delta_r+o(1)}$ with $\delta_r=12/65+4/(13r)$, the subtraction is $o(n^r)$ if $(r-t)\delta_r<1$. The following are lower constants in $E_r\ge(c_r-o(1))p/n^r$.

| $r$ | $\delta_r$ | $t$ | $c_r$ |
|---:|---:|---:|---:|
| 4 | $17/65$ | 1 | 20 |
| 5 | $16/65$ | 1 | 108 |
| 6 | $46/195$ | 2 | 360 |

For six products, keeping all terms with just one shared factor would suggest 684. But $5(46/195)>1$, so centering can absorb those terms. This argument gives 360, with the extra ratio-sensitive refinement of Section 2. Under an exact bound without exponent slack, $E_r\le p^{(45-12r)/65}$, the corresponding size requirement is $n\ge(c_r-o(1))^{1/r}p^{\delta_r}$. Indeed any sequence violating that lower constant already lies at threshold size by Parseval.

The [finite checks](moments.py) test the exponent arithmetic, count the permutations directly, and verify the last inequality for every subset of at least $r$ units modulo 7, 11 and 13. See [the output](moments.txt).
