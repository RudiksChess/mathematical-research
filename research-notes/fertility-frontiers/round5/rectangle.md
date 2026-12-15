# A large Cartesian product in the joint spectrum

Write $H(w)$ and $T(w)$ for the two preimage counts. The joint spectrum
$\mathcal J$ records $(H(w),T(w))$ on **one** nonempty word with exactly
two occurrences of each letter. The [joint manuscript](https://github.com/RudiksChess/joint-fertility/blob/978bf0b1ac057af844fc65b995aac45eac16ad77/paper/main.tex)
proves density one in squares by treating composite first coordinates.
Here we propose a stronger conclusion. The proof below is for review. See [the product extension](pairs.md) for a further improvement.

**Theorem.** There is a constant $\gamma>0$ such that, for sufficiently
large $X$, a subset $S_X\subseteq\{1,\ldots,\lfloor X\rfloor\}$ satisfies
$$
 |\{1,\ldots,\lfloor X\rfloor\}\setminus S_X|
 \ll X\exp(-\gamma\log\log X\log\log\log X),\qquad
 S_X\times S_X\subseteq\mathcal J. \tag{1}
$$
Every ordered pair $(n,m)$ in this product admits a word of length at most
$2n\exp(-\sqrt{\log X})$. All logarithms are natural.

In particular the number of missed primes through $X$ on the diagonal
is $O_A(X/(\log X)^A)$ for **every fixed** $A>0$. This conclusion also
holds for failures along any permutation of $[1,\lfloor X\rfloor]$,
since at most twice the deleted set size can meet a deleted coordinate.
For any fixed positive integer $k$, almost every ordered tuple of $k$
primes up to $X$ admits all $k^2$ pairings, each on its own word. This
follows by the prime number theorem and the union bound. The argument
allows exceptional values arbitrarily far out.

## 1. Creating many independent congruences

We use [the cut operations](../round4/unified.md), equations (1)–(5).
For each map let $G_W(t)=\sum_{i\ge0} C_i(W)t^i$ encode weak cuts
into $i+1$ factors. Set $D=C_1$ and $z=(1-t)^{-1}$. A lift appends a
fresh maximum and sends $G$ to $z(G-G(0))/t$. Strictly wrapping $W$
as $x^r W y$, with $r=1,2$ and fresh $y>x$ above $W$, multiplies both
series by $z^{r+1}$. Thus we can multiply by $z^j$ for $j=0$ or $j\ge2$.
The shared wrap $R(W)=vWm$ for unique terminal maximum $v$ and fresh
$m$ multiplies the hare series of $W$ and the tortoise series **with
the terminal letter removed** by $z^2$. It requires $|W|\ge2$.
Every operation respects the cap of two on each multiplicity.

Let $b\ge9$ be odd. The example $b=5$ also works. Write $d=(b+1)/2$.
Starting with $12$, multiply its two series by $z^{d-3}$ and lift,
giving a word $W_b$ of length $d$. Before the lift the series are
$z^{d-1}+z^d$. Hence both series after the lift start as
$$
 b+D_bt+E_bt^2,\quad
 D_b=(b^2+6b+1)/4,\quad
 E_b=D_b+\binom{d+1}{3}+\binom{d+2}{3},
$$
where higher terms are suppressed. Put
$$
 K_b=E_b-\frac{D_b(D_b+b)}{2b},\qquad
 F_b(x)=\frac{x^2}{2b}+\frac{3x}{2}+K_b.
$$
The reduced denominator of $K_b$ is **exactly $b$**. Indeed
$\gcd(b,D_b)=1$ since $4D_b\equiv1\bmod b$. The product
$D_b(D_b+b)$ is even and coprime to $b$. In particular distinct
$b$ give distinct rational offsets. This is the source of the sieve gain.

If $x=D_b+br$ with $r=0$ or $r\ge2$, multiplying the series of $W_b$
by $z^r$ and lifting gives count $x$ and binary cut sum
$$
 x+E_b+rD_b+b\,r(r+1)/2=F_b(x).
$$
Choose odd primes $h,\ell$ congruent to $D_b$ modulo $b$, with
$\ell>h\ge D_b+2b$. Take $x=h$ and follow this construction by
$(\ell-h)/(2b)$ shared wraps. The result $Q$ has
$$
 |Q|=d+1+(\ell-D_b)/b,\quad H(Q)=h,\quad
 D_H(Q)=F_b(h)+h(\ell-h)/b,\quad T(Q)=\ell,\quad D_T(Q)=F_b(\ell).
 \tag{2}
$$
In fact the tortoise series after removing the top is precisely
$z^{(\ell-D_b)/b}G_{W_b}$. The two odd residue classes modulo $4b$
lying over $D_b\bmod b$ are reduced. They give opposite parities for
$F_b(\ell)$ since $F_b(x+2b)-F_b(x)=2x+5b$ is odd and the next such
step restores parity.

## 2. A sufficient condition with separate choices for the two counts

Given $n,m>0$, put $a=2^{1+v_2(n)}$, so $n\equiv a/2\bmod a$.
Require the two congruences and the parity condition
$$
 n\equiv aK_b\bmod h,\qquad m\equiv K_b\bmod\ell,\qquad
 m\equiv F_b(\ell)\bmod 2. \tag{3}
$$
The denominators are invertible since $h,\ell>b$. Then
$s=(m-F_b(\ell))/\ell$ is an even integer, since
$2b(F_b(\ell)-K_b)=\ell(\ell+3b)$.
Assume for now $s\ge a$. As in the [unified construction](../round4/unified.md),
lift a tight word of length $a-1$ and apply $(s-a)/2$ shared wraps.
The resulting word $P$ satisfies
$$
 |P|=s,\quad H(P)=a,\quad D_H(P)=a(a+3)/2+a(s-a),\quad
 T(P^-)=1,\quad D_T(P^-)=s,
$$
with $P^-$ deleting the terminal letter. Identify just the terminal
maxima of $Q$ and $P$, and lift $QP$ to $V$. The shared-maximum
identities give
$$
 H(V)=ah,\quad T(V)=F_b(\ell)+\ell s=m,\quad
 D_H(V)=aD_H(Q)+hD_H(P).
$$
The right side is $a/2$ modulo $a$ and is $aK_b$ modulo $h$.
Consequently $c=(n-D_H(V))/(ah)$ is integral by (3).
If $c\ge2$, lift $V$ concatenated with a tight lower block of length
$c-1$ to obtain $U$ with $D_H(U)=n$ and $T(U)=m$.

For clarity, complete the singletons of $U$ in a tight word $C$, adding
a new doubled minimum if the number of singletons is even. For fresh
maxima $x<y$ above the two words use $xUxCyy$. The terminal pair
forces three hare factors $x,Ux,C$ and two tortoise factors $xUx,C$
as in Section 3 of the unified construction. Thus the counts are $n,m$
and the word is double-occurrence. Its length is at most
$$
 2(|Q|+s+c)+8. \tag{4}
$$

## 3. Separating the scales

Set $t=\log X$, $L=\log t$, $B=\lfloor L\rfloor$ and $J=L\log L$.
Take all odd $9\le b\le B$ and define two prime ranges
$$
 I_H=[\exp(t^{1/2}),\exp(t^{2/3})],\qquad
 I_T=[\exp(t^{3/4}),\exp(t^{5/6})].
$$
Discard values below $X e^{-J}$ and first coordinates with $a>e^J$.
This costs $O(X e^{-J})$ since such first coordinates are divisible by
a single power of two greater than $e^J/2$.

For each $b$ take one of the two reduced classes modulo $4b$ above
$D_b\bmod b$ for $h$ and the one giving the required parity for $\ell$.
Any primes $h\in I_H,\ell\in I_T$ in these classes satisfying (3)
will work for the retained coordinates when $X$ is large.
Indeed $|Q|=O(\ell)$, $D_H(Q)=O(h\ell)$ and $F_b(\ell)=O(\ell^2)$
uniformly, by (2) and the polynomial sizes of the coefficients in $B$.
Therefore $s\sim m/\ell\gg a$ and
$$
 D_H(V)=O(ah\ell+ahX/\ell)=o(Xe^{-J})=o(n),
$$
since $J=o(t^{1/2})$ and $\ell/h\ge\exp(t^{3/4}-t^{2/3})$.
Thus $c\ge2$. Also $c\le n/(ah)$, while $|Q|+s+4=o(n\exp(-\sqrt t))$.
Equation (4) yields the claimed uniform length bound.

## 4. Counting missed congruences

Assign index $b$ weight $w_b=1/\varphi(4b)$, where $\varphi$ is Euler's
totient, and let $W=\sum_b w_b$. Then $W\gg\log B$ by comparison with
the odd harmonic sum. A first coordinate hits $b$ if an allowed $h$
satisfies its part of (3). A second coordinate hits $b$ if an allowed
$\ell$ satisfies its part. If both hit more than half the total weight
they have a common index and hence a joint witness.

Fix a subset of missed indices of weight at least $W/2$. Fix also
the value of $a$ for first coordinates, or the parity for second
coordinates. We bound the number of integers through $X$ avoiding all
the corresponding residues, even dropping this last restriction once
the forbidden classes have been selected.

For either range $I=[\exp(t^\alpha),\exp(t^\beta)]$ each index supplies
a single reduced progression of primes $q\bmod 4b$. Uniformly,
$$
 \sum_{\substack{q\in I\text{ prime}\\q\equiv r\bmod 4b}}\frac1q
 =\frac{(\beta-\alpha)L}{\varphi(4b)}+O(t^{-2}). \tag{5}
$$
For example, apply the [Siegel–Walfisz theorem, Theorem E.3.3](https://web.math.princeton.edu/mathlab/jr02spring/plfrmt.pdf#page=164)
to the log-weighted prime count with error $O(y/(\log y)^{10})$
and use partial summation with $1/(y\log y)$. Here $4b\le4L\le\log y$
throughout the ranges for large $X$. All implied constants in (1)
may be ineffective.

Each prime $q$ can belong to several of these progressions. The forbidden
residues for distinct indices are distinct modulo $q$. Indeed
$K_b-K_{b'}$ has a nonzero numerator of polynomial size in $B$ over
denominator $bb'$. All primes in either range exceed that size, and
the common multiplier $a$ is a power of two. Let $\rho(q)$ count the
forbidden residues at $q$. By (5) their reciprocal mass satisfies
$$
 \mu=\sum_q\rho(q)/q\gg L\log L,\qquad \mu=O(L^2).
$$

Here is an elementary upper sieve to handle the growing number of
classes. Use inclusion-exclusion through the even order
$R=2\lceil L^3\rceil$, an upper bound by Bonferroni. A set of primes
has simultaneous forbidden count $X\prod_q(\rho(q)/q)+O(\prod_q\rho(q))$
by CRT. The sum of all rounding errors is at most
$(1+B\exp(t^{5/6}))^{R+1}=X^{o(1)}$. The truncated main term divided
by $X$ differs from $\prod_q(1-\rho(q)/q)$ by at most
$\sum_{j>R}\mu^j/j!\le\exp(-\Omega(L^3\log L))$ by the factorial bound.
The product is at most $\exp(-\mu)$. Thus the count for the fixed
choices is $\ll X\exp(-\Omega(J))$.

There are at most $2^B$ subsets and $O(1+J)$ choices of the power of two
or parity. Their product is $\exp(o(J))$, so the same estimate with a
smaller constant holds for all bad coordinates. Delete them on **both**
axes along with the initial discards to obtain $S_X$. This proves (1).

For just the arbitrary fixed logarithmic savings, one may instead take
a sufficiently large **fixed** $B$ depending on the desired exponent,
discard values below $X/(\log X)^{A+2}$ and powers $a>(\log X)^{A+2}$.
Then (5) with error $o(L)$ follows from the prime number theorem in
each fixed progression. The sieve exponent is at least a constant
times $WL$, with $W$ arbitrarily large. This version avoids any need
for a uniform prime number theorem.

## 5. Checks and limits

[The replay](rectangle.py) builds the words and independently checks
the two binary inverse recursions for each. The [recorded examples](rectangle.tsv)
include all nine pairings of $\{2549,2897,3187\}$ with
$\{1283,2351,2707\}$, six primes in total. It enumerates both complete
preimage sets and checks each input by forward stacks in these nine
cases. The finite samples exercise the algebraic construction without
the very large asymptotic cutoffs. They do not test convergence or
prove the analytic estimates. The theorem is a written draft awaiting
independent mathematical review.
