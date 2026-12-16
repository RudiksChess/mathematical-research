# Counting many shifts in the arithmetic projection

**Rudik Rompich · proof draft for review**

Use the [offset sets and notation](transfer.md) of the transfer. We propose
$$
 \sum_{y<p\le 2y}\frac{|S_p|}p\ \ge\ y^{0.00001485}
 \quad\text{for all sufficiently large }y,\qquad p\text{ prime}. \tag{1}
$$
Together with the transfer this permits $c=0.0000037$. This depends on earlier proposed proofs, especially the high-order input and the entropy estimate. No numerical starting point is claimed. All logarithms in this note are base two.

## 1. Position before mass

Write $P(z)$ for a word's hare cut polynomial, $z=(1-u)^{-1}$, with nonnegative integral coefficients, $b=P(1)$ and $D=P'(1)$. Use a single representative per normalized order-$k$ class, i.e. Taylor data through degree $k$ at one modulo multiplication by $z^h$, $h\in\mathbb Z$. Use positive words under both rules, with multiplicities at most two, $b\ge2$, positive variance and $(b,D)=1$.

For $k\ge3$ put $j=k-1$. Center $P$ by $\widehat P=z^{-\lfloor D/b\rfloor}P$, so the centered mean belongs to $[0,1)$. If the degree of $P$ is at most $R$, the support of $\widehat P$ lies in $[-R,R]$ and has width at most $R$. Take integers $M\le S<2M$ and ordinary outputs
$$
 Q=\frac{z^2}{z-1}(z^S\widehat P-b).
$$
The word operation uses actual shift $S-\lfloor D/b\rfloor\ge2$ for $M>R+2$. It is padding by a tight factor followed by a fresh maximum. Centering is a coordinate choice only.

**Position lemma.** For fixed $k$, as $M\to\infty$ with $R^j/M^{j-1}\to0$, one normalized output of order $j$ accounts for at most two pairs (centered shift $S$, exact output record of order $j$).

Indeed compare two such outputs, aligned by $z^h$. Let $Z,W$ be the padded exponent variables sampled with coefficient multiplicity, of masses $b,b'$ before normalization and means $m\ge n$ respectively. Both means are in $[M,2M]$, hence $b\le b'$ by $bm=b'n$. The [ordinary moment formulas](../round12/inverse.md) give output means $(m+3)/2+O(R^2/M)$ and variances $(m^2-1)/12+O(R^2)$, and likewise for $n$. Equal variances imply $m-n=O(R^2/M)$, so $|h|=O(R^2/M)$ by the means. Multiplying the Taylor agreement by $(z-1)/z^2$ gives, for every polynomial $f$ of degree at most $j+1$,
$$
 b(\mathbb E f(Z)-f(0))=b'(\mathbb E f(W+h)-f(h)).
$$
Use $f(x)=x(x-m)^j$. The two supports after alignment lie within $O(R)$ of $m$, while $|h-m|\ge M/2$ eventually. Thus $|h|\ll_j R^j/M^{j-1}=o(1)$, forcing $h=0$. The exact outputs therefore agree. Applying the same identity with $f(x)=(x-m)^{j+1}$ yields $|b-b'|/b'\ll_j(R/M)^{j+1}$. Hence $m-n=m(1-b/b')=o(1)$. The floors $S$ can take at most two values. This uses only the positional part of the inverse argument and imposes no upper bound on $b$ in terms of $M$.

## 2. A many-shift entropy bound

Fix $k\ge1026$, $a=16/5$, $v=a/k^{3/2}$, $M=\lceil2^{vL}\rceil$. Suppose we have $B\le2^L$ normalized input classes as above, $\log b=O_k(L)$, and the position lemma's degree margin. We claim the distinct normalized unit output classes number at least
$$
 B\,2^{(a/2-6.05/a)L/k^{3/2}-o(L)}. \tag{2}
$$
The exponent of the displayed change is negative. It is a lower bound after allowing for collisions. Log count increases by at most $vL+O(1)$ and log degree becomes at most $vL+O(1)$.

Take the exact integer moment vector $X_i=((z\,d/dz)^i\widehat P)(1)$, $0\le i\le k$. These vectors are distinct since the fractional mean fixes the normalized representative's alignment. At fixed $S$, exact output records identify precisely the lines of direction $(1,-S,\ldots,(-S)^k)$ by multiplying the identity for $Q$ by $(z-1)/z^2$ and expanding at $z=e^u$. Denote the exact output by $Y_S(X)$.

The input law is uniform. Each input excludes the residue giving zero output count at each prime dividing $2N$ outside $b$, where $N=bX_2-X_1^2>0$. These lists have size $O_k(L)$. Indeed the [determinant identity](../round11/projection.md#1-one-fewer-coefficient) gives
$$
 b_+=bS+X_1,\qquad 2bD_+=b_+^2+3bb_++N .
$$
The exclusions suffice for $(b_+,D_+)=1$ since $(b,X_1)=1$. Select a prime $\ell\in(L^{20},L^{21}]$ missing from the lists of at least half the inputs and restrict to them, still uniformly. This costs at most one bit.

Put $d=\log\ell$, $T=L/d$, $U=\lceil T^{9/10}\rceil$ and $W=\lfloor vT\rfloor-2U$. Choose $w$ uniformly in $0,\ldots,W-1$, independently of $X$, then $S=\ell^w t$ uniformly among allowed shifts in $[M,2M)$ with $\ell\nmid t$. At each $X,w$ there are $\gg M\ell^{-w}/L^2$ choices. In fact sieve $t$ through $L^4$ by the [elementary bound](../round17/rootbudget.md#1-an-elementary-sieve-with-an-absolute-cutoff), then remove the remaining $O_k(L)$ primes including $\ell$ by the union bound. The interval has length at least $\ell^{2U}$, and multiplication by $\ell^w$ is invertible at every listed prime. For each $h\le U$, each residue of $t$ modulo $\ell^h$ has conditional probability at most $L^3\ell^{-h}$ by direct counting.

Here is precisely how we use the [pair projection proof, Sections 1–4](../round18/arithmetic.md). Its conditional entropy estimate, before selecting a common shift, gives
$$
 H(X\mid Y_S(X),S,w)\le\frac{6.05 L}{v k^3}+o(L). \tag{3}
$$
For clarity, the only shift-distribution test in the digit argument is that two refinements of depth $D_0\le T^{7/8}$ with a nonzero displacement before depth $h=o(D_0)$ determine $t\bmod\ell^{D_0-h}$ by a ratio of consecutive coordinates. The probability bound just proved applies at that precision, regardless of the high digits of $t$. Conditional on $S$ the line test is unchanged. All cell information and smooth derivatives there use the original uniform input law. Our coordinates are signed integers of bit size $O_k(L)$, and $X_0=b>0$. The coarse entropy bound remains $T$. The averaging rectangle has width $W=(v+o(1))T$. Specifically, with $m=\lfloor k/2\rfloor$ and $D_m=\sum_{r=1}^{m-1}(m-r)(2r-1)^2$, the integrated derivative bound there gives $4D_m\,\mathbb E I_{D_0}\le kT^2/(2nW)+o(1)$ for the digit information at a uniform level below $n$ where $\ell^n>\max b$ and $n\asymp_k T$. Multiplying by $nd$ gives (3), since $k^4/(8D_m)<6.05$ for $k\ge1026$. This explains both the changed constant and the role of the earlier entropy lemma.

Now $w$ is determined by $S$, and
$$
 H(S\mid X,w)\ge \log M-d\,\mathbb E w-O(\log L)\ge vL/2-o(L).
$$
Consequently $H(S,Y_S(X))=H(X)+H(S\mid X)-H(X\mid S,Y_S(X))$ gives (2) by (3) and the position lemma, which costs at most one bit on passing to normalized outputs. This is where counting many shifts improves upon retaining a single shift. The reduced family remains eligible after each step, with positive variance since the large ordinary lift contains consecutive exponents.

## 3. Accumulating the estimates

Use [Round 18, Section 5](../round18/arithmetic.md#5-budgets-for-the-descent), with the two-mode exponent $\sigma=57/40$, up to an arbitrarily large fixed order $K_0$. In particular we use its [private prime input](../round17/private.md), [survival law](../round18/analytic.md) and [initial descent](../round17/rootadic.md). The starting log count is at most $(40/57+o_{K_0}(1))L$, and log cardinality at least $(1-o_{K_0}(1))L$, after taking $L$ sufficiently large for fixed $K_0$. Thin to at most $2^L$ classes. To ensure the initial degree margin, one may first use that section's ordinary common-shift bounds all the way to $K_0$, which give log degree at most $(2.5/K_0^{3/2}+o(1))L$ with arbitrarily small additional slack by starting at a sufficiently large fixed order above $K_0$.

Apply (2) for $k=K_0,\ldots,1026$. The initial margin follows from $2.5<3.2(k-2)/(k-1)$. Subsequently the preceding log degree bound suffices since
$$
 (k+1)^3(k-2)^2-k^3(k-1)^2=k^4-6k^3+k^2+8k+4>0 .
$$
Thus $R^{k-1}/M^{k-2}\to0$ at each step. If needed thin each output family to $\lfloor2^L\rfloor$ since the guaranteed change in (2) is negative. There are finitely many steps independent of $L$. At $K=1025$ summing $k^{-3/2}$ by the integral bound $2/\sqrt K<2/32$ gives, up to arbitrarily small slack,
$$
 \frac{\log\max b}{L}\le\frac{40}{57}+\frac{2a}{32},\qquad
 \frac{\log\max\deg P}{L}\le\frac a{32^3},\qquad
 \frac{\log\sum 1/b}{L}\ge 1-\frac{40}{57}-\frac{a+12.10/a}{32}.
$$
The last inequality subtracts the unrounded count budget from the cardinality bound. Hence the respective upper, upper and lower budgets $0.902,0.000098,0.0799$ hold with strict slack.

## 4. Recovering the final coefficients

Use [simultaneous recovery](../round17/rootfinish.md#2-a-finite-recursion) down to order two. In units of $L$ let $B_0,F_0$ be the count and degree budgets, initially $0.902,0.000098$. For $k>2$, $d=\lfloor(k-1)/2\rfloor$, $q=k-d$, use the limiting recursion
$$
 v=\max\left(\frac{k-2d+1}{k-2d}F_0,\frac{B_0+kF_0}{q+1}\right),\qquad
 (k,B_0,F_0)\gets(q,B_0+dv,v).
$$
The actual shifts use the $\sqrt L$ log margin and the legal intervals of that proof. The [block inverse](../round15/blocks.md) for $d\ge2$ and [single-step inverse](../round12/inverse.md) for $d=1$ preserve distinct normalized histories, with the unit sieve losing $o(L)$ bits of reciprocal mass in total. The [rational check](checks.py) gives both budgets strictly below $A=2677$. Retain one representative per order-two class and thin to reciprocal mass $S\in[2^{0.0799 L},2^{0.0799 L}+1]$.

Set $y=2^{5356 L}$. Each input supplies $\gg y/(b\log y)$ primes $p\in(y,2y]$ in the class $D\bmod b$ by the progression estimate in [the transfer](transfer.md), with main term dominating since $A/5356<1/2$. The shift $(p-D)/b$ is legal since $D\le b\deg P\le 2^{2AL}$. Remove $O(1)$ primes dividing $2N$ per input. The remaining ordinary lifts give eligible offsets with total reciprocal mass $\gg S/\log y$ before merging.

At a common prime, two inputs producing the same offset must satisfy $p\mid b'N-bN'$ by the determinant identity. This determinant cannot be zero for distinct normalized classes at a common hit. The fractions $N/b$ are reduced, so equality forces $b=b'$, the hit gives $D\equiv D'\bmod b$, and equality of $N$ finishes the normalized order-two comparison. A nonzero determinant has $O(L)$ bits, hence costs $O(1)$ primes in that interval. There are at most $2^{AL}S$ inputs. Duplicate mass is at most
$$
 O(2^{2AL}S^2/y)=o(1).
$$
Thus (1) follows since $0.00001485\cdot5356<0.0799$ and $L$ is a free real parameter. Neither this calculation nor the finite lift tests verify the underlying asymptotic lemmas.
