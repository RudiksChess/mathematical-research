# It suffices to bound persistent collisions

Here is a reduction for the typical-row problem. The full linear collision conjecture is still open. This argument permits arbitrarily many sporadic collisions in the original census. The input can even be a count of distinct truncations of **any fixed order**.

Write $G=b+Du+Eu^2+\cdots$ and $z=(1-u)^{-1}$. Use words of multiplicity at most two with $2\le H=b\le x$, $T>0$, length at most $2b$ and $\gcd(b,D)=1$. Identify two truncations through degree $k$ if
$$
 G_1\equiv z^t G_2\pmod{u^{k+1}}\qquad(t\in\mathbb Z).
$$
This is an equivalence relation since shifts compose and are invertible. Let $A_k(x)$ count the classes among these words. For $k=1$ this counts the distinct records $(b,D\bmod b)$ of [round ten](../round10/residues.md). For $k=2$ append one invariant
$$
 N=2bE-D(D+b).
$$
Indeed $N$ is shift-invariant and, once the linear terms agree, equality of $N$ forces equality of the quadratic terms.

## 1. One fewer coefficient

**Lemma.** Suppose $k\ge2$ is fixed and a collection of $M=\lfloor x^{1+\delta}\rfloor$ pairwise different order-$k$ classes is given, with $0<\delta\le1$. For fixed $\epsilon>0$ put $Y=x^{2+\delta+\epsilon}$. Then
$$
 A_{k-1}(Y)\ge Y x^{\delta-o(1)}. \tag{1}
$$
All resulting words can be taken to end at a unique fresh maximum. If the inputs belong to the restricted census of [testable.md](../round10/testable.md), the outputs do too.

**Proof.** Retain one representative per class. The [coefficient bound](../round9/transfer.md) gives $D=O(x^2)$, $E=O(x^3)$ and $|N|=O(x^4)$. Also $N\equiv-D^2\bmod b$, so $N$ is coprime to $b$ and nonzero. For each representative choose all integers $a\in(Y/2,Y]$ with
$$
 a\equiv D\bmod b,\qquad (a,2N)=1.
$$
There are at least $(Y/b)x^{-o(1)}$ such choices uniformly. In fact inclusion-exclusion over the primes of $2N$ outside $b$ gives the expected progression count times the product of $1-1/p$ up to $O(2^{\omega(2N)})$. This product is at least $2^{-\omega(2N)}$ and $2^{\omega(2N)}=x^{o(1)}$ by the factorial bound. A prime also dividing $b$ is automatically avoided.

Use the ordinary lift after shift $s=(a-D)/b\ge2$. Its series is
$$
 G'=z(z^sG-b)/u,\qquad H'=a,\qquad
 2D'=a^2/b+3a+N/b.
$$
Thus $(a,D')=1$. The positive truncated word is the join before the final lift, and the new length is below $2a$ by the spare-root bound. We have at least $Yx^{\delta-o(1)}$ outputs before removing duplicates.

For two distinct representatives of counts $b,c$ and invariants $N,M_2$, a common order-$(k-1)$ class forces the same $a$ and the same linear residue. As in the [two-prefix test](collisions.md), this implies
$$
 a\mid cN-bM_2.
$$
If the determinant is nonzero, it has $x^{o(1)}$ divisors. For each $a$ the shifts are unique. If it vanishes, the reduced fractions $N/b=M_2/c$ give $b=c$, hence the binary sums $D'$ are exactly equal. Any aligning shift between the two output truncations must therefore be zero. By the lift formula the two padded input series agree through degree $k$, contradicting the original choice of classes. This also handles distinct higher-order classes with the same quadratic invariant.

The number of colliding output pairs is at most $M^2 x^{o(1)}=o(Y x^{\delta-o(1)})$ by the fixed slack $\epsilon$. Merging duplicates loses at most one entry per colliding pair. This proves (1).

**Consequence.** A positive lower power for $W(x)=\sum_{b\le x}|S_b|/b$ is equivalent to a superlinear fixed power for $A_k$ for any one fixed $k\ge1$. One direction uses (1) repeatedly and $W(x)\ge A_1(x)/x$.

Conversely, suppose $W(y)\ge y^\delta$ for all sufficiently large $y$. Set $y=x^{1/4}$ and repeat the proof with one representative of each order-one record through $y$ and output counts in $(x/2,x]$. The unmerged count is at least $xW(y)y^{-o(1)}$. A zero determinant at a common output would force $b=c$ and then equal original records since $a\equiv D\bmod b$. The nonzero determinants cost at most $y^{4+o(1)}$ pairs since there are at most $y^2$ inputs. Thus $A_1(x)\ge x^{1+\delta/4-o(1)}$ and $A_k\ge A_1$. This also proves the analogous unbounded-sequence equivalence. At a fixed $k$ each application of (1) retains any excess exponent strictly below $\delta/(2+\delta)$. There is no uniform positive exponent from this iteration when $k$ grows with $x$.

## 2. A smaller collision problem in the original census

Let $C_{\rm per}^{*}(Y)$ count unordered pairs of distinct restricted histories with the same unit record at count $a\le Y$, both obtained by a final **ordinary** lift from coprime parents, and with $cN-bM_2=0$. Here a coprime parent of count $b$ means $\gcd(b,D)=1$, equivalently $\gcd(b,a)=1$. These are persistent pairs because once the shifts align the final counts they agree in binary sum for every further common increase of the shifts. We count pairs of histories at their actual shifts.

**Sufficient condition.** If $C_{\rm per}^{*}(Y)\le Y^\gamma$ eventually for any fixed $\gamma<162/125=1.296$, then $W(x)\ge x^\delta$ eventually for some fixed $\delta>0$. By [the growth criterion](../round10/residues.md) this removes the iterated-logarithm loss for typical prime rows. No bound on the other pairs is needed.

Take $U=x^{287/250-o(1)}$ coprime histories from [the restricted survival proof](sieve.md), thinning if needed. These have $H\le x$ and degree $x^{o(1)}$, so $D/H=x^{o(1)}$ uniformly. Partition by their order-two classes. In each class the common $b,N,D\bmod b$ allow a single common output $a$ with
$$
 a\equiv D\pmod b,\qquad a>\max D+2b,\qquad
 (a,2N)=1,\qquad a\le x^{1+o(1)}.
$$
Indeed after the lower threshold test an interval of $4\cdot 4^{\omega(2N)}$ consecutive representatives of the progression. The same inclusion-exclusion as in Section 1 gives a positive count. All resulting ordinary shifts are legal, and the children are unit records with identical binary sums in each class. Different paths remain different histories, since deleting the last operation recovers the entire input path.

If $n_i$ are the class sizes then $\sum_i\binom{n_i}{2}\le C_{\rm per}^{*}(x^{1+o(1)})$. Cauchy gives
$$
 A_2(x)\ge\frac{U^2}{U+2C_{\rm per}^{*}(x^{1+o(1)})}
 \ge x^{\min(287/250,\,574/250-\gamma)-o(1)}.
$$
The exponent exceeds one, as required in Section 1. This implication only needs the proposed coprime path lower bound, not a positive fraction of all histories.

## 3. What the finite data test

[The classification program](classify.cpp) reproduces the restricted census and labels each matching pair by whether the determinant vanishes, including both final modes. In mode $d$ use the adjusted invariant $N+2db^2$. All arithmetic for these comparisons is integral. The [output](classify.csv) has 80,372 colliding pairs through 131,072. Of those 32,780 have vanishing determinant and 32,765 of those involve an initial operation. Requiring coprime parents leaves 24,895 matching pairs and **none** with vanishing determinant. This larger test includes every pair counted by $C_{\rm per}^{*}$ in range.

The original sample contains infinitely extendible examples with noncoprime parents, as described in [the swap analysis](collisions.md). The zero observed for the smaller problem gives no uniform bound. In particular, path counts alone cannot be substituted for $A_2$.

## 4. A quartic test at arbitrary depth

[The two-pass search](jets.cpp) extends the census to 524,288 and computes $N$ directly for every path sharing an order-one record with another surviving path. Among 268,192,096 paths there are 141,419,884 coprime paths and 283,698 matching order-one pairs. **No two coprime paths in this range have the same order-two class**. The [results](jets.txt) count additional paths beyond the first in each such class. In the second pass the program uses the original coefficient recurrence with one extra retained term and exact unsigned 128-bit intermediates checked for overflow.

There is a stronger necessary condition for a coincidence here. Use a parent polynomial $P(z)=\sum_j c_j z^j$, with $b=P(1)$, mean exponent $\mu=D/b$ and centered sums
$$
 K=\tfrac12\sum_j c_j(j-\mu)^2,\qquad
 T_3=\sum_j c_j(j-\mu)^3.
$$
Write $K_d=K+db$ for final mode $d\in\{0,1\}$. For a common output count $a$ the new invariant is
$$
 N'(a)=\frac{a^4}{12b^2}-\frac{a^2}{12}
          +\frac{a^2}{b}K_d+\frac a3 T_3-K_d^2. \tag{2}
$$
To verify it, shift the exponents by $s$ so their mean is $a/b$. A monomial $z^j$ after the shift contributes $j$ to the new count, $j(j+3)/2+d$ to $D'$ and $(j^3+6j^2+11j)/6+d(j+2)$ to $E'$. These follow by summing the output exponents and their triangular numbers. Consequently
$$
 D'=a^2/(2b)+3a/2+K_d,\qquad
 E'=a^3/(6b^2)+a^2/b+11a/6+(a/b+2)K_d+T_3/6 .
$$
Substitution in $2aE'-D'(D'+a)$ proves (2). See the [exact checks](quartic.py).

For two fixed parent histories and fixed final modes:

* If the parent counts differ, the two quartics differ in their leading coefficients. Their difference has zero cubic coefficient, hence at most three distinct positive roots by the sum of the roots. Only these counts can give an order-two collision.
* At equal parent count with different $K_d$, there are at most two possible counts, by the quadratic term.
* If both $b$ and $K_d$ agree, a positive root requires identical $T_3$. In this last case the two quartics coincide, and for every common allowed output count the exact $D'$ values agree too.

The chronology of shifts and modes can be arbitrarily long in this test. What remains is a bound **summed over all parent pairs**. Even a constant bound per pair leaves too many possible pairs. In particular (2) does not prove that the zero in the census persists.
