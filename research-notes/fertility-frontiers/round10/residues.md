# A growth criterion for removing the iterated logarithm

Proposed proof for review. Use natural logarithms and write $t=\log X$, $L=\log t$, $R(X)=t^2/L$. For words with multiplicities at most two let $H,T$ be the two fertilities and write $G=G^H=H+Du+Eu^2+\cdots$ for the weak hare cut series. The set $\mathcal B_n$ contains all $T$ at $H>0,D=n$, hence is contained in the double-occurrence row $\mathcal J_n$ by [completion](../round8/construction.md).

For $b\ge2$ define
$$
 S_b=\{D(Y)\bmod b:H(Y)=b,\ T(Y)>0,\ |Y|\le 2b,\ (D(Y),b)=1\},
 \qquad W(y)=\sum_{2\le b\le y}\frac{|S_b|}{b}.
$$
All counts, including even and composite ones, are allowed. These are finite sets defined by the original word problem. No distribution of primes in progressions is built into the definition.

## Result

* If $W(y)\ge y^\delta$ for a fixed $\delta>0$ and all large $y$, then for every $B>0$ there is a $c>0$ such that, apart from $O_B(X/t^B)$ integers $n\le X$, the set $\mathcal B_n$ contains at least $\exp(cR(X))$ distinct values each at least $\exp(cR(X))$. In particular this holds for almost all primes by taking $B>1$. A lower bound on an unbounded sequence of $y$ gives the same conclusion on corresponding scales $X$.
* Conversely, positive lower polynomial growth of $W$ is **necessary** for the following construction to reach even a fixed positive proportion of primes on every large dyadic interval. Use at least $\gamma t/L$ pairwise coprime local counts $b_i\le t^J$ with residues in $S_{b_i}$, for fixed $\gamma,J>0$, and optionally one auxiliary prime with the standard quadratic residue below. Require the product to be at most $2X$ and the specified CRT congruence. More precisely $W(t^J)\ge t^{1-o(1)}$ is necessary. This gives an equivalence for this construction, allowing $\gamma,J$ to vary over fixed constants.
* For **unrestricted** witnesses of near equality on prime rows there is a different necessary condition. Let $W_{\rm pr}$ restrict the sum to prime $b$ and to residues produced by $Y=Zv$ ending at a unique maximum with $H(Z),T(Z)>0$ and $Z$ nonempty. Set $\beta_{\rm pr}=\limsup_{y\to\infty}\log(1+W_{\rm pr}(y))/\log y$. For any tolerance $\epsilon(X)\to0$, at most
$$
 X^{(1+\beta_{\rm pr})/2+o(1)}
 \tag{1}
$$
primes $p\in[X,2X]$ satisfy $\log M(p)\ge(1/4-\epsilon(X))R(p)$. The same bound holds for $\log|\mathcal J_p|$.

Thus a positive power, however small, would suffice for the first goal. Near equality on $X^{1-o(1)}$ prime rows would require exponent one in a narrower family. Estimate (1) alone puts no restriction on a limsup realized on a sparse sequence.

## 1. Converting arbitrary records to separated factors

Fix one representative per residue. Put
$$
 J_Y=2E-D(D+b)/b=N_Y/b.
$$
Since $N_Y\equiv-D^2\bmod b$, this fraction has exact denominator $b$ and is nonzero. The successive coefficient bound in [the transfer proof, (3)](../round9/transfer.md) gives $D\le b(4b+1)$ and $E\le b(4b+1)^2$, so $|N_Y|\ll y^4$. For a given fraction, the possible residues solve a unit square congruence. There are at most $2^{\omega(b)+1}$ of these. Indeed at odd prime powers the ratio of two roots is $\pm1$ since the two adjacent even-spaced factors of its square minus one are coprime at odd primes. At $2^k$ one of these factors has valuation one for $k\ge3$, leaving at most four roots. Apply CRT and $\omega(b)!\le b$ to obtain a uniform $y^{o(1)}$ bound. Retain one representative per distinct fraction. Their reciprocal mass is at least $W(y)y^{-o(1)}$.

Take a sufficiently large fixed integer $M$ and, independently for each retained representative, use all choices
$$
 y^{2M+18}<P\le y^{2M+19}\ \text{prime},\qquad
 y^M<v\le y^{M+1},\qquad Pv\equiv D\pmod b
$$
with all prime factors of $v$ greater than $y$ and $(v,N_Y)=1$. Write $a=Pv$, $s=(a-D)/b\ge2$. Join $Y$ to a tight word of parameter $s$ on separated alphabets, then append a fresh maximum to form $V$. The [cut identities](../round9/recursive.md) apply separately to both rules, with no requirement that their series agree. With $z=(1-u)^{-1}$ the pre-lift hare series is $z^sG$. Thus
$$
 H(V)=a,\qquad 2D(V)=a^2/b+3a+J_Y,\qquad
 T(V)=D_T(Y)+sT(Y),\qquad T(V^-) = T(Y)>0 ,
 \tag{2}
$$
where $V^-$ deletes the last letter. In particular $D(V)$ is a unit modulo $a$ since $a$ is odd, coprime to $bN_Y$. The fresh lift is a spare root so $|V|<2a$.

Given $P$ and $D(V)/v\bmod P$, doubling gives the residue of $N_Y/(bv)$. This fraction is reduced. Two such fractions with equal residue are equal over the rationals because the absolute cross difference is $O(y^{M+6})<P$. Split the denominator into its prime-power parts below or at $y$ and above $y$ to recover $b,v$ and then the retained representative. The signed value is available directly here. No assumption on the sign of $J_Y$ is needed.

## 2. Weight and collisions

Write $W'$ for the sum of $1/a$ over all these labels, including different records of the same count. Then
$$
 W'\gg W(y)y^{-o(1)},\qquad
 \max_\ell\Pr(\ell\mid a)\ll(\log y)/y
 \tag{3}
$$
for prime $\ell$ and sampling proportional to $1/a$. Every $a$ has at most $3M+20$ distinct prime factors.

For clarity, on a full dyadic interval $(Z,2Z]$ for $v$, sieve the indicated reduced progression by primes through $y$ outside $b$. At squarefree sieve divisor $d$ the count is $Z/(bd)+O(1)$. The dimension-one product condition follows from Mertens' theorem. The [fundamental lemma, conditions C1–C2](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf) at parameter $M-2$ gives $\gg Z/(b\log y)$ survivors since the summed remainder $O(y^{M-2})$ is negligible. Excluding the prime divisors of $N_Y$ above $y$ costs $O((\log y)(Z/(by)+1))$. On summing reciprocal weights over $\gg\log y$ disjoint intervals this gives $\gg1/b$ per $P$ before its weight $1/P$. The prime reciprocal sum over the displayed interval is bounded below by a positive constant by the prime number theorem. For a specified prime $\ell>y$ the divisibility condition on $v$ alone costs at most $O((\log y)(1/(b\ell)+y^{-M}))$ in reciprocal mass by counting in the progression before sieving. The case $P=\ell$ contributes $O((\log y)/(b\ell))$ after its prime weight. This proves (3) by summing over representatives.

## 3. Typical rows

Assume $W(y)\ge y^\delta$, $0<\delta\le1$. Choose
$$
 C=2(B+20)/\delta,\quad y=t^C,\quad J=(3M+20)C,\qquad
 r=\left\lfloor t/(100JL)\right\rfloor .
$$
For a sequence of admissible $y$ read this as $X=\exp(y^{1/C})$. By (3), $W'\ge t^{B+20}$ eventually. Among $2r$ draws the probability of any shared prime is $O_M(r^2\log y/y)\ll_B t^{-B-16}$. Retain coprime unordered collections $I$ of $r$ labels. Write $A_I=\prod a_i$, $D_I=\sum_i(A_I/a_i)D(V_i)$. Then $A_I\le X^{1/100}$ and $\sum_I1/A_I\ge(W')^r/(2r!)\ge2^r$.

For $X^{1/10}<q\le2X^{1/10}$ prime use the standard seed with $D_q=(q^2+6q+1)/4$ and impose
$$
 n\equiv qD_I+A_ID_q\pmod{q A_I}.
 \tag{4}
$$
These are exactly the hypotheses of [the outer second moment, Section 3](../round9/recursive.md). Indeed $4n\bmod q$ determines $A_I$, its prime factors above $y^{2M+18}$ give all designated $P$, and $n/(q(A_I/P))\bmod P$ gives $D(V_i)/v_i$. Thus distinct collections at a fixed $q$ are disjoint. For different $q,q'$ the shared divisor $g=(A_I,A_{I'})$ requires one class of $q'$ modulo $g$, by the unit condition. Its reciprocal mass is at most $2/g$ for $g>1$, cancelling the factor $g$ in the joint CRT density. Hence the cited variance bound applies unchanged and (4) succeeds outside $O_B(X/t^B)$ integers.

Discard $n<X^{9/10}$. Keep the $q$ seed fixed. For each of the $r$ other factors, both $T(V_i)$ and $T(V_i^-)$ are positive and $X^{o(1)}$ uniformly. Indeed the [balance and lift bounds](../round8/upper.md) give $T(U)\le |U|^{\log_2 H(U)}$ on these words of length at most $2t^J$. The [shared wraps](../round9/transfer.md) vary each factor to $T(V_i)+2k_iT(V_i^-)$ at a cost of $2k_i$ in the total binary ratio. For any multiset of $r$ primes in $[X^{1/2},2X^{1/2}]$, assign in sorted order and choose the least $k_i\ge0$ making each factor divisible by its assigned prime. The complementary factors are $X^{o(1)}$ since $k_i$ is smaller than the assigned prime. After dividing out the fixed $q$ contribution, unique factorization recovers the multiset. The remaining tight parameter
$$
 (n-qD_I-A_ID_q)/(qA_I)-2\sum k_i
$$
is an integer at least two, since $n/(qA_I)\gg X^{.79}$, $D_I/A_I\ll rt^J$, and $D_q/q=O(X^{.1})$. The product has logarithm at least $rt/2$ and the number of distinct products has logarithm at least $r(t/2-O(L))-\log(r!)$. This proves the first assertion, for example with $c=1/(300J)$.

## 4. Necessity and the size of the exceptional set

For the construction in the second assertion each choice specifies one class modulo its product $A\le2X$, containing at most $4X/A$ integers in $[X,2X]$. Allowing the optional standard prime costs at most $1+\sum_{q\le2X}1/q=O(t)$ in reciprocal mass. Counting unordered lists of length $r$ costs at most $W(t^J)^r/r!$, since the coprime factors are distinct. If $W(t^J)\le t^{1-\eta}$ for any fixed $\eta>0$, summing over $r\ge\gamma t/L$ bounds the number of hits by $X^{1-\gamma\eta+o(1)}$ by Stirling and a geometric tail. This proves necessity, and the same argument applies on subsequences. For arbitrary sizes without the cutoff one can replace the mass bound by
$$
 (2X)^\rho \left(\sum_{b\ge2}|S_b| b^{-1-\rho}\right)^r/r!
$$
whenever $\rho>\limsup\log(1+W(y))/\log y$, by partial summation. In particular subpower growth rules out such wide lists on a positive proportion of primes even with unrestricted sizes.

Finally take an unrestricted witness in (1). By the [inverse theorem, (10)–(12)](../round9/inverse.md), there are $m\sim t/(2L)$ distinct primes with product $A=X^{1/2+o(1)}$ and a cofactor $C_{\rm rem}=X^{o(1)}$. Each prime has a residue counted by $W_{\rm pr}$ and together with $C_{\rm rem}$ they specify one class modulo $A$. For any fixed $\rho>\beta_{\rm pr}$ the sum of $1/A$ over such lists is bounded by
$$
 X^{\rho/2+o(1)}
 \left(\sum_{b\ {\rm prime}} |S_b^{\rm pr}| b^{-1-\rho}\right)^m/m!
 = X^{(\rho-1)/2+o(1)},
$$
where $S_b^{\rm pr}$ denotes the restricted set. Here the sum converges by partial summation and $m!=X^{1/2+o(1)}$. Summing $4X/A$ over lists, and allowing $X^{o(1)}$ choices of $m,C_{\rm rem}$, proves (1) on letting $\rho$ decrease to $\beta_{\rm pr}$. The inequality $|\mathcal J_p|\le M(p)+1$ handles cardinalities.

## Remaining gap

[Round nine, (5)](../round9/recursive.md) already gives $W(y)\ge y^{\exp(-O(1+\log^* y))}$ for all large $y$. Indeed choose $U=(\log y)\exp(-C_1(1+\log^* y))$ with $C_1$ sufficiently large so $F(U)\le\log y$. The label invariant makes the records distinct, and the fresh lifts have length below twice their count. This lower bound still allows both growth exponents to vanish for the unrestricted sum (liminf and limsup). The proof above removes the requirements of separated prime factors, shared cut series and structured residue sets from the input to the construction. It does not yet give a fixed $\delta$.


## Direct checks and a finite lower census

[residues.py](residues.py) computes the weak cuts directly on normalized words through length eight and checks (2) with tight parameters two or three. It then tests recovery using two prime cofactors per retained fraction and one large prime, checking the cross-product bound explicitly. This tests the arithmetic, independently of the sieve estimates.

The second calculation enumerates a restricted family to give certified lower counts for $W$ and $W_{\rm pr}$. Use [the polynomial operations](polynomials.md) without side factors. Start with $L(z^k)$ for $k\ge2$ or $L(Kz^k)$ for $k\ge3$. The latter is a doubled maximum above tight blocks of parameters $2$ and $k-1$. Use all subsequent allowed shifts without the cutoff 96 until the count exceeds the limit. If $g$ is the current series in $u$, apply $f=z^s g$ followed by $zS_1(f)+d u z^2 f$ for $d=0,1$. The resulting count is $D+sH\ge2H$. One extra coefficient is needed per further lift, so the program retains $H,D$ and $\lfloor\log_2(\text{limit}/H)\rfloor$ additional coefficients. Only a final ordinary operation enters the prime census. Sets remove all duplicate residues at each count.

The [output](residues.txt) shows 970,671 distinct unit records through 16,384 and 87,966 in the prime census. The sums printed to five decimal places use floating point for display. The enumeration and duplicate removal use integers. These numbers give lower bounds for finite sets and do not establish an asymptotic exponent.
