# Linear length for permutation jets at every modulus

Research draft for Rudik Rompich, developed by OpenAI Codex. This is a proof candidate pending independent review. It uses Section 1 of [the permutation note](permutation-jets.md) and the bounded-degree case of the [quadratic theorem](permutation-quadratic.md). See [script](permutation_linear.py) and [transcript](permutation_linear.txt).

**Theorem.** For each fixed modulus $m\ge2$, let $N_m(k)$ be the least positive integer such that at every length $N\ge N_m(k)$ all parity-permitted permutation jets through degree $k$ occur. Then
$$
 k+2\le N_m(k)\le C_m(k+1).
$$
The upper bound holds even when the permutations realizing the jets are required to be positive. The argument does not optimize $C_m$.

## 1. Nonempty coefficients and reflection

Work in $(\mathbb Z/m\mathbb Z)[t]$, and put $X=1+t$. For a permutation $W$ of length $n+1$ use its nonempty cut polynomial
$$
 P(t)=\sum_{j=1}^{n+1} p_j t^{j-1}.
$$
It is monic of degree $n$ since the all-singleton decomposition is unique. With $t=u/(1-u)$ the weak series is $X^2P(t)$. The change of coordinates and its inverse preserve every jet precision. Therefore the zero jet is impossible when $n\le k$, proving the lower bound. For even modulus the allowed jets of $P$ have even coefficients at indices of parity different from $n$, by the permutation note.

A singleton starts with $P=1$. Product with a positive permutation of polynomial $Q$ multiplies $P$ by $X^2 Q$. Appending a fresh maximum acts by
$$
 L(P)=(X^2P-P_0)/t,\qquad P_i=[t^i]P.
$$
In particular $L(1)=2+t$. We may multiply by $X^{2b}$ for any $b\ge0$ by singleton products. All operations preserve positivity before reduction.

For every $q\ge0$,
$$
 [t^i]L^q(P)=[t^{q+i}]X^{2q}P-[t^{q-2-i}]X^{2q}P,\qquad i\ge0. \tag{1}
$$
Negative indices denote zero. To prove this extend the coefficient sequence of $P$ to negative indices by $P_{-1}=0$ and $P_{-2-i}=-P_i$. The symmetric operator $t+2+t^{-1}$ preserves this antisymmetry and agrees on nonnegative indices with $L$. Its $q$th power is $t^{-q}X^{2q}$. The negative part contributes the second term by binomial symmetry.

Fix a target prime power $p^e\parallel m$ and call the other exact prime-power divisors the auxiliary components. Our first goal is a family of fixed length with arbitrary permitted jet in the target component and an invariant jet of unit constant in every auxiliary component.

For any $q=O_m(k+1)$ choose an even $a\ge0$ of size $O_m(k+1)$ with
$$
 X^{2q+a}=1\pmod {t^{q+k+1},p^e}.
$$
Indeed take $2q+a=2m p^s$ with $p^s$ the least power strictly larger than $q+k$. The binomial identity $i\binom{2q+a}{i}=(2q+a)\binom{2q+a-1}{i-1}$ proves the congruence. Thus after padding by $X^a$ the output modulo $p^e$ through degree $k$ of $L^q$ is simply
$$
 P_{q+i}-P_{q-2-i}. \tag{2}
$$

## 2. A controllable step

For some fixed even $D\ge4$ depending only on $m$, we can use a finite list of multipliers $E=X^2Q$ of degree $D$ with $E_0=1$ modulo $p^e$ realizing every prescription of $E_1,E_2,E_3$ allowed by parity in this component. In **every** auxiliary component prescribe $E_0=E_1=0$ and $E_2=1,E_3=0$, so the first nonzero term is exactly $t^2$. Indeed apply the quadratic theorem at degree three to $E/X^2$ in nonempty coordinates, taking $Q$ of common even degree $D-2$ and combining the prescriptions by the Chinese remainder theorem. Use at least two entries in the list, repeating one if necessary. For $p=2$ the two odd coefficients of $E$ must be even and $E_2$ is arbitrary.

A step adds $d=D+2$ to the degree. First multiply by $E$ and call the result $R$. Then choose either the ordinary multiplication $X^2R$ or the two lifts $L^2(R)$. Within the target component we maintain one of the two conditions
$$
 P_0=1 \text{ at even degree},\qquad
 P_0=2 \text{ at odd degree}.
$$
At odd degree for $p=2$ we maintain in addition that $P_1$ is odd. The initial choices at any sufficiently large even degree are $X^n$. At sufficiently large odd degree start with an odd-degree polynomial prescribing $P_0=2,P_1=1$ in the target and $P_0=0,P_1=1$ at every auxiliary component. This is available by the quadratic theorem in degree one, and one can reach larger odd degrees by multiplication by even powers of $X$, retaining the needed conditions. In particular the initial auxiliary valuations in $t$ are zero at even degree and one at odd degree. The ordinary multiplication option preserves the target conditions.

The two-lift option can also preserve the conditions. Indeed
$$
 [t^0]L^2(R)=5R_0+4R_1+R_2,\qquad
 [t^1]L^2(R)=4R_0+6R_1+4R_2+R_3.
$$
At an odd prime, or at even degree, choose $E_1=E_3=0$ and solve for $E_2$ to preserve the constant, which is a unit in these cases. At odd degree for $p=2$, take $E_3=0$ and choose $E_2$ so that $P_3+P_1 E_2$ is odd. Then set
$$
 (P_1+8)E_1=-P_2-2E_2-4P_1-8.
$$
The coefficient on the left is a unit, and the right side is even by parity of $P_2$. This choice makes the new constant two and the new linear coefficient odd.

For a monic polynomial of degree $n$ write $\widehat P(x)=x^n P(1/x)$, and put $Y=1+x$. The ordinary step multiplies the reversed polynomial by $Y^2\widehat E$. In the lift option, if $b$ is the degree **after** the step, the reversed polynomial becomes
$$
 Y^4\widehat E\widehat P - R_0 x^b Y^2 -(R_1+2R_0)x^{b+1}. \tag{3}
$$
This follows from $L^2(R)=(X^4R-X^2R_0-t(R_1+2R_0))/t^2$. The correction in (3) starts exactly at the prescribed depth $b$ with value $-P_0$, unless that residue vanishes.

## 3. Programming a consecutive block

Fix $b_0=2k+2d+C$ with a sufficiently large fixed even $C\ge4$ so all initial degrees below are available. We prescribe the reversed coefficients at depths $b_0,b_0+1,\ldots,b_0+k$, while those at smaller depths remain fixed. For $p=2$ the odd depths are necessarily zero modulo two.

For each $r=0,\ldots,d-1$ start $m-1$ independent permutations at degree $b_0+r-d$ using Section 2. Each performs one step at each depth $b=b_0+r+jd$ with $j\ge0$ and $b\le b_0+k$. Thus every desired depth has exactly $m-1$ choices of the two-lift option, each on a different permutation. We call the independent constructions streams. The number of streams is bounded in terms of $m$. The total number $S$ of steps is $(m-1)(k+1)$.

After these steps, perform the following completion.

1. Multiply every stream by a fixed power $X^{2h}$ large enough to bring its degree strictly above $b_0+k$, for example $h=b_0+k+1$.
2. In one stream add enough copies of each listed $E$ that its total count over all streams equals $S$. Also add ordinary multiplications by $X^2$ and pairs of lifts so that each of these two operation types occurs exactly $S$ times, counting the original steps and these additions.
3. Combine all streams by the product construction.

The final degree $N$ is fixed and $O_m(k+1)$, independently of every choice. To see why the prescribed coefficients can be chosen successively, follow the reversed calculation through degree $b_0+k$. Start by ignoring the correction terms in (3) and the analogous terms of the completion lifts. The resulting baseline is fixed. It is the product of all reversed initial polynomials and multipliers, with $Y^2$ for each ordinary multiplication, $Y^4$ for each pair of lifts, the fixed padding powers, and $Y^2$ for each stream join. The counts are fixed by construction. Its constant is one.

More explicitly, divide each intermediate reversed polynomial by its own baseline so far. This is a formal power series operation, since all baselines have constant one. A pure multiplication leaves the quotient unchanged. A lift pair at depth $b$ adds the correction in (3) divided by the new baseline so far. This series starts at depth $b$ with coefficient $-P_0$. Its coefficients are determined by the stream history through this step alone. The completion lift pairs contribute nothing through the requested depth. The final reversed polynomial is the fixed total baseline times the product of these normalized series. In particular, choices at a later depth cannot affect an earlier coefficient.

Process the depths in order. Modulo $p^e$ at depth $b$ the current choice can add $-P_0$ zero through $m-1$ times to the coefficient computed from earlier choices. This covers every residue modulo $p^e$ when $P_0$ is a unit there. In the remaining case $P_0=2$ and $p=2$, so it covers the even residues. This is sufficient since $b$ is then odd and all reversed odd coefficients must be even. This proves the programming assertion. All choices are realized by the positive permutation constructions, with formal division used only for the calculation.

## 4. Keeping every auxiliary component fixed

At each auxiliary component a step using two lifts has input divisible by $t^2$, thanks to its multiplier $E$. The lifts therefore act exactly by $X^4/t^2$, with no subtractions. Perform the additions in the completion by including the spare $E$ factors first. There are at least $S$ of them, covering every completion lift pair in that stream. Thus at each auxiliary component the entire final polynomial is independent of all active choices. Only the total counts matter. It has the same initial term $t^v$ in every auxiliary component, where
$$
 v=I+2S(\#\{\text{list entries}\}-1)
$$
and $I$ is the number of odd-degree starts. This follows by adding the starting orders and two for each listed multiplier occurrence, and subtracting two per lift pair. In particular $v\equiv N\pmod2$. If there are no auxiliary components, use the same integer $v$ as a formal parameter.

Let $w=p^s$ be the least power strictly larger than $N+v+k+10$. Multiply the degree-$N$ polynomial by an even power of $X$ so that the new degree $N'$ satisfies
$$
 q=N'-b_0+2=v+2w.
$$
This increases the degree by a nonnegative even amount and keeps $q=O_m(k+1)$. Denote the resulting polynomial by $P$. This additional multiplication is fixed, so it can be included in the total reversed baseline of Section 3. It does not change the ability to program the same block.

Use the quadratic theorem once more, at a degree of precision depending only on $m$, to construct a multiplier $J=X^2Q$ of even degree with
$$
 J\equiv1\pmod{t^{B+1},p^e},\qquad B=4p^{e-1},
$$
and $J\equiv t^2\pmod {t^3}$ at every auxiliary component. These are admissible prescriptions for $Q$ after dividing by $X^2$ and completing any unspecified coefficients compatibly. At an auxiliary component $J^w P$ begins with $t^q$. At the target component $J^w$ agrees with one through degree $q+k$. Indeed $(1+(J-1))^w$ has no contribution modulo $p^e$ from $1\le i<w/p^{e-1}$ in its binomial expansion, by $i\binom wi=w\binom{w-1}{i-1}$. Every other positive power $(J-1)^i$ starts strictly past $4w>q+k$.

Now form $L^q(X^a J^w P)$ with $a$ as in Section 1. At auxiliary components the input has fixed initial term $t^q$, so after the $q$ lifts the entire jet is invariant and has constant one. At the target component (2) applies to $P$ unchanged.

## 5. Reading the block and adjusting the length

In (2) the second coefficient is the reversed coefficient at depth $b_0+i$, whereas the first is at the fixed depth $b_0-2-i$. We can therefore prescribe every allowed output at the target component. The final degree $N'+a+w\deg J+q$ is even because $b_0$, $a$ and $\deg J$ are even.

Use one such construction for each target prime and combine them by the product rule. At each prime power the unwanted contributions, including the fixed powers of $X^2$ from product joins, are fixed units. Divide the desired nonempty jet by these units before choosing the corresponding construction. At the prime two the divisions preserve the parity restriction because all degrees of the constituent permutations' polynomials are even, so the units reduce to series in $t^2$. The Chinese remainder theorem now realizes every allowed odd-length jet at one and the same length $O_m(k+1)$.

For any larger odd length, the additional multiplication by $X^{2h}$ is a unit on jets and preserves their permitted set, since modulo two both this factor and its inverse involve only even powers. Apply the construction to the target divided by this factor.

For a sufficiently large even length let $U$ be the permitted nonempty jet wanted at that length. Construct $P=tU/X^2$ through degree $k+1$ at the preceding odd length. Its reduction modulo two, when relevant, involves only even powers. One final $L$ gives the desired jet. This finishes the proof.

## Reproduction

The independent algebra checks use synthetic monic polynomials with the required low coefficients. Their higher coefficients need not come from permutations. The bounded-degree existence of the actual factors follows from the quadratic theorem. The script also checks the reflection formula against iterated lifts and the power congruences against direct truncated expansion.

    python3 -EB literature/permutation_linear.py | diff -u literature/permutation_linear.txt -
