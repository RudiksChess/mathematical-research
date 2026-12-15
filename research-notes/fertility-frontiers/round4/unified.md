# Almost every diagonal value has a short double-occurrence witness

Let $H(W)$ and $T(W)$ be the numbers of preimages of $W$ under hare and tortoise, respectively. A double-occurrence word has exactly two copies of every letter in its alphabet. Define $L(N)$ to be the minimum length of such a word with $H(W)=T(W)=N$, or $+\infty$ if there is none.

**Theorem.** For every $\epsilon>0$,
$$
\#\{N\le X:L(N)>\epsilon N\}=o(X),\qquad
\#\{p\le X:p\text{ prime},\ L(p)>\epsilon p\}=o(\pi(X)).
$$
In particular almost every positive integer, and almost every prime in relative density, occurs on the diagonal. These are density statements. The argument leaves open whether all sufficiently large values occur.

## 1. Cut identities

Write $F$ for either count and set $F(\varnothing)=1$. If a nonempty word does not end in a maximum its count is zero. For $m$ maximal in $Wm$,
$$
 F(Wm)=\sum_{AB=W}F(A)F(B)
$$
with the restriction $m\notin A$ for hare and $m\notin B$ for tortoise. This is the inverse recurrence obtained by splitting an input at the first or last maximum respectively. In particular hare outputs have all maxima consecutive at the end, by induction on the right factor.

Let $C_j^F(W)$ be the sum of products of $F$ over weak cuts into $j+1$ consecutive factors, allowing empty factors. Put $D_F=C_1^F$, $G_W^F=\sum_{j\ge0} C_j^F(W)t^j$ and $z=(1-t)^{-1}$. Suppress $F$ in the series when the map is clear. For $m$ a fresh maximum,
$$
 G_{Wm}=z(G_W-F(W))/t. \tag{1}
$$
Indeed, before adding any trailing empty factors, removing $m$ from the last nonempty factor and applying the inverse recurrence adds one cut, with no restriction. Trailing empty factors contribute $z$.

Suppose $A,B$ are nonempty and every interval crossing $A|B$ has zero count for the map under consideration. Then $G_{AB}=(t/z)G_A G_B$. Place the separating cut immediately after the last nonempty factor on the left. This removes trailing empty factors on that side and contributes one cut. By (1),
$$
 G_{ABm}=G_A G_B,qquad F(ABm)=F(A)F(B),\qquad
 D_F(ABm)=D_F(A)F(B)+F(A)D_F(B). \tag{2}
$$
The crossing condition holds for both maps when every letter in $A$ exceeds every letter in $B$. It also suffices that $A$ ends above every letter in $B$.

For tortoise alone, let $v$ exceed every letter of $A,B$. Then
$$
 T(AvBv)=T(Av)T(B),\qquad
 D_T(AvBv)=D_T(Av)T(B)+T(Av)D_T(B). \tag{3}
$$
Only the root cut immediately after the first $v$ can contribute. For the binary sum, the cuts before that $v$ give $(D_T(Av)-T(Av))T(B)$ by applying the first identity to each suffix. The cut immediately following it gives $T(Av)D_T(B)$. A cut at a later position in $B$ ends the left factor below its maximum. The final cut restores $T(Av)T(B)$. We shall also use
$$
 G^T_{vBv}=z^2 G^T_B. \tag{4}
$$
If both copies of $v$ share a factor, that factor is the whole word, giving $z^2 T(B)$ with empty factors on either side. Otherwise the first nonempty factor must be the singleton $v$, so the contribution is $tzG^T_{Bv}=z^2(G^T_B-T(B))$.

## 2. Two operations and two starting words

Wrapping a nonempty word $W$ as $x^r W y$ for $r=1,2$ and fresh $y>x$ above $W$ multiplies both series by $z^{r+1}$ by (2), since a run of $r$ equal letters has series $z^{r+1}$ by weak compositions. A **tight word** of any length $b\ge1$ with both series $z^{b+1}$ can be made on a sorted list of $b$ distinct letters when $b$ is odd, or a list with just the least letter doubled when $b$ is even. Use the list itself for lengths one and two. Otherwise remove the largest two letters $x<y$, recursively make $W$ on the remaining list and return $xWy$.

When $W$ ends in a unique maximum $v$ and $|W|\ge2$, write $W^-$ for its truncation deleting the last letter. Let $R(W)=vWm$ for a fresh maximum $m$. Every hare-positive interval crossing $v|W$ would end below its maximum or have separated maxima, both impossible. Thus
$$
 G^H_{R(W)}=z^2G^H_W,\qquad G^T_{R(W)^-}=z^2G^T_{W^-}, \tag{5}
$$
by (2) and (4). This operation increases length by two without pushing any multiplicity above two.

Fix a valuation $v_2(N)=v\ge0$ and let $a=2^{v+1}$. Use two auxiliary primes $h,\ell$ with
$$
 h\ge11,\qquad \ell>ah,\qquad
 h\equiv\ell\equiv
 \begin{cases}3\pmod4 & v=0,\\1\pmod4 & v\ge1.\end{cases}
$$
The bound $h\ge11$ can be relaxed to $h\ge5$ when $v\ge1$. Put $d_0=(h+1)/2$ and $d=(\ell+1)/2$. These have the same parity and $d>d_0$.

For an even $s\ge a$, take $P_0$ to be a tight word of length $a-1$ on distinct letters followed by a fresh maximum. Define $P=R^{(s-a)/2}(P_0)$. From the initial series $z^a$ before appending the maximum, equations (1) and (5) give
$$
 |P|=s,\quad H(P)=a,\quad
 D_H(P)=a(a+3)/2+a(s-a),\qquad
 T(P^-)=1,\quad D_T(P^-)=s. \tag{6}
$$
In particular $D_H(P)\equiv a/2\pmod a$.

For the other word start from $12$, whose two series are $z^2+z^3$ by (1). Add $d_0-3$ positions by the first wrapping operation. When $d_0$ is odd use only length-two wraps. When $d_0$ is even it is at least six, so use one length-three wrap and then length-two wraps. The resulting series are $z^{d_0-1}+z^{d_0}$. Append a fresh maximum to form $Q_0$, and let $Q=R^{(d-d_0)/2}(Q_0)$. Set $A(u)=(u+1)^2-2$. The linear and quadratic coefficients of $z^{u-1}+z^u$ are $2u-1$ and $u^2$. Equations (1) and (5) therefore give
$$
 |Q|=d,\quad H(Q)=h,\quad
 D_H(Q)=A(d_0)+h(d-d_0),\qquad
 T(Q)=\ell,\quad D_T(Q)=A(d). \tag{7}
$$
Indeed $G^T_{Q^-}=z^{d-1}+z^d$. We have $A(d_0)=(h^2+6h+1)/4$ and $4A(d)-1=\ell(\ell+6)$.

## 3. Joining and completing the word

Identify the unique terminal maxima of $Q,P$ by increasing relabelings, keeping the other letters disjoint. Form $V=QPm$ with a fresh maximum $m$. Every interval crossing $Q|P$ ends below its maximum or has separated maxima, so (2) applies to hare. Applying (1) and (3) to tortoise gives
$$
 H(V)=ah,\quad D_H(V)=aD_H(Q)+hD_H(P),\qquad
 T(V)=D_T(Q)T(P^-)+T(Q)D_T(P^-)=A(d)+\ell s. \tag{8}
$$

Suppose now that
$$
 h\mid4N-a,\qquad \ell\mid4N-1. \tag{9}
$$
Then $s=(N-A(d))/\ell$ is integral. If $v=0$ then $d$ is even and $A(d)$ odd, while if $v\ge1$ then $d$ is odd and $A(d)$ even. Thus $s$ is even in both cases. For fixed $a,h,\ell$ and sufficiently large $N$ one has $s\ge a$. Moreover
$$
 D_H(V)\equiv h(a/2)\equiv N\pmod a,\qquad
 4D_H(V)\equiv a\equiv4N\pmod h.
$$
Since $h$ is odd and coprime to $a$, the integer $c=(N-D_H(V))/(ah)$ is well defined. With $a,h,\ell$ fixed, its numerator has positive slope $\ell-ah$ in $s$. Hence $c\ge2$ eventually.

Take a tight word $L$ of length $c-1$ below all of $V$, and a fresh maximum $n$. For $U=VLn$, equation (2) gives
$$
 T(U)=N,\qquad D_H(U)=D_H(V)+ahc=N.
$$
Collect the singletons of $U$ in increasing order. If their number is even, insert a pair of new equal minima. Use this list to form a tight word $C$, and take fresh $x<y$ above everything. Set
$$
 Z=xUxCyy.
$$
The word is double-occurrence. For hare the terminal pair $yy$ gives a three-factor weak cut of $xUxC$ by two applications of the inverse recurrence. The two boundaries $x|Ux$ and $Ux|C$ cannot be crossed by a hare-positive factor, so $H(Z)=H(x)H(Ux)H(C)=D_H(U)$. For tortoise the terminal pair gives a binary cut of $xUxC$, because in any word ending in $yy$ with $y$ fresh the final root cut must be immediately after the first $y$. This binary cut is forced at $xUx|C$. Thus $T(Z)=T(xUx)T(C)=T(U)$ by (3).

The length is at most $2|U|+6=2(d+s+c)+8$. Substitution into (8) gives the cancellation
$$
 d+s+c=\frac{N}{ah}+d_0-\frac{A(d_0)}h+\frac{a-3}2.
$$
Consequently
$$
 |Z|\le\frac{2N}{ah}+\frac h2+a+3. \tag{10}
$$

## 4. Two finite sieves

Fix $v$ and first work inside $N\equiv a/2\pmod a$. For $v=0$ we also run the argument with primes as the ambient set. Fix $\epsilon>0$ and require $h$ so large that $2/(ah)<\epsilon/2$. Each fixed admissible pair $h,\ell$ then produces $L(N)\le\epsilon N$ for all sufficiently large $N$ in (9), by (10).

Fix one such $h$, and restrict further to $h\mid4N-a$. For any finite set $E$ of admissible primes $\ell$, except for finitely many exceptions, a failure must avoid the residue $4^{-1}$ modulo each $\ell\in E$. By the Chinese remainder theorem the upper relative density of failures in this restricted set is bounded by
$$
 \prod_{\ell\in E}(1-1/\ell)
$$
for integers. For primes replace $\ell$ by $\ell-1$ in each denominator, by the [prime number theorem in arithmetic progressions](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf#page=1) for the fixed modulus $ah\prod_{\ell\in E}\ell$. The prime case only concerns $a=2$, and the chosen residues modulo $h,\ell$ are nonzero. The reciprocal sum over the admissible primes $\ell$ diverges by the prime number theorem in arithmetic progressions and partial summation. Enlarging $E$ proves that failures have relative density zero within the restriction for this $h$.

For any finite set $J$ of permitted $h$, the union of these zero-density exceptions still has density zero. Outside this union every failure avoids $a/4$ modulo every $h\in J$. The same CRT argument bounds the upper relative density by $\prod_{h\in J}(1-1/h)$ for integers, or $\prod_{h\in J}(1-1/(h-1))$ for primes. Both can be made arbitrarily small, since removing a fixed initial segment does not affect divergence. This proves the prime assertion and the integer assertion in each fixed valuation class. Finally the integers with valuation at least $b$ have density $2^{-b}$. Combining the finitely many smaller classes and letting $b$ tend to infinity proves the full integer assertion. Only fixed moduli occur in each density limit.

The formulation also gives a single set of density one on which $L(N)/N\to0$, and similarly for the primes. Indeed, for each $j\ge1$ take increasing thresholds $X_j$ tending to infinity so that beyond $X_j$ the proportion of failures for $\epsilon=1/j$ is at most $1/j$. In $[X_j,X_{j+1})$ discard those failures. Up to any $X$ in this interval all earlier discarded values also fail the current stricter threshold, so their cumulative proportion is at most $1/j$. The remaining set has the claimed property.

## 5. Checks

Run `python3 unified.py` with `progression.py` beside it. The script checks every intermediate count and both final counts by inverse cuts at seven values spanning valuations zero through three. For $N=646$ and the prime $N=2767$ it also enumerates every inverse under both maps, checks distinctness and applies the forward algorithms to all $6826$ resulting inputs across the four lists. Run `python3 unified.py 646 5 41 --enumerate` for a 54-letter example on a consecutive positive alphabet. The script takes $N,h,\ell$ as inputs and checks an admissible triple. Its recursive verification routines are intended for moderate examples.
