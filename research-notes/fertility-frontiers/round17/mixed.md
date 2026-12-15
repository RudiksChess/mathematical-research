# The uniform mixed densities as multiplicity grows

**Rudik Rompich · Proof draft for review**

Use the reversed-maximum model of [Round 16](../round16/profile.md). Each letter occurs exactly $k$ times, with arbitrarily many labels available below the largest. The first operator splits recursively at the last maximum for the largest letter, and at the first maximum for lower letters. The second always uses the first maximum. At a fixed positive first count $n$, let $\rho_{n,k}$ be the natural density of distinct positive second counts. Round 16 established existence and rationality for every $n,k$ with $k\ge2$.

**Theorem.** For each fixed $n$ there is a computable positive integer $J_n$ such that, with an absolute $c>0$,
$$
 \rho_{n,k}=\frac{2J_n}{n k!}\big(1+O_n(e^{-ck})\big)
 \qquad(k\to\infty). \tag{1}
$$
Here $J_1=1$. Thus the formula $2/k!$ for the first row through $k=5$ is asymptotically sharp but fails as an exact identity already at $k=6$. The exact calculation in Section 5 gives
$$
 10^{-6}<1-360\rho_{1,6}<1.1\cdot10^{-6},\qquad
 \rho_{1,7}<1/2520.
$$
Only these small-case strict inequalities use computer-assisted rational calculations. Equation (1) is a limit after taking the density at each fixed pair $(n,k)$. There is no uniform assertion here about a finite cutoff for the second count.

## 1. Directions and residue classes

Write $d=k-1$. Recall the [parameter description](../round16/profile.md#1-the-parameter-region). For sufficiently large $k$ at each fixed $n$, the catalogue $\mathcal Q_n$ stabilizes. It consists of the products of the stopping polynomials with product of constant terms $n$, with the empty product at one. Indeed a stop of count $p$ has length at most $3p-4$, so eventually the multiplicity cap imposes no further constraint. For $Q$ in the catalogue use
$$
 B_Q=ZQ,\qquad Z=(1-t)^{-1},\quad g_1=\log Z,\qquad
 K_i=1+\sum_{j=1}^{i-1}t^{j+1} Z^j,\quad
 g_i=\log(K_i/K_{i-1})\quad (i\ge2).
$$
Then $g_i=t^i+O(t^{i+1})$. With $x_1=a$ and $x=(a,x_2,\ldots,x_d)$ integral, the outputs to count are
$$
 f_Q(x)=[t^d]B_Q\exp\left(\sum_{i=1}^d x_i g_i\right),\qquad
 x_2\ge\cdots\ge x_d\ge0,\qquad 3x_2+\sum_{i=3}^d x_i\le a. \tag{2}
$$
For output cutoff $Y$ use $0<a\le H=(d!Y/n)^{1/d}$. The bounded-width boundary corrections cost $O_{n,d}(H^{d-1})$ points. There is no congruence for these uniform words since the lower multiplicity $k$ exceeds $d$.

Put $v=x/a$. On $v_1=1$ the cone section is the simplex
$$
 u_i=(i+1)(v_i-v_{i+1})\ge0\quad(2\le i\le d),\qquad
 \sum_{i=2}^d u_i\le1,\qquad v_{d+1}=0.
$$
In particular $v_i=\sum_{j=i}^d u_j/(j+1)$ for $i\ge2$. The volume in coordinates $v_2,\ldots,v_d$ is $2/((d-1)!(d+1)!)$. Integrating the sections in (2) shows that each catalogue entry, counted before merging, contributes $2/(n(d+1)!)$ to the density. As $Y\to\infty$ at fixed $d$, the direction of a uniform tuple tends to the uniform simplex law. The integer coordinates of $x$ modulo any fixed integer become independent uniform residues, independent also of the direction. These statements follow by the same lattice count in each residue class on any polyhedral part of the section, as in [the volume proof](../round16/profile.md#4-counting-distinct-outputs).

### Removing exact translations

Define $J_n$ by grouping the stabilized catalogue under
$$
 Q\sim Q'\quad\Longleftrightarrow\quad Q/Q'\in1+t\mathbb Z[[t]].
$$
This is an equivalence since inverses of integral series with constant one are integral. For an effective test cancel the polynomial gcd over $\mathbb Q$, writing the ratio as $A/B$ with primitive integer polynomials of equal nonzero constant. This normalization is possible since every $Q$ has $Q(1)=1$ and hence is primitive. At a stop the equality follows by evaluating the weak-cut normalization at $t=1$, where only the factorization into singletons survives. The test is $|B(0)|=1$. Sufficiency is immediate. For necessity Bézout gives a nonzero integer $m$ with $m/B$ integral as a series. If $p\mid B(0)$, reduce $B(m/B)=m$ modulo $p$. Its constant term forces $p\mid m$, and primitivity of $B$ then forces every coefficient of $m/B$ divisible by $p$ since $\mathbb F_p[[t]]$ is an integral domain. Repeating this division contradicts $m\ne0$.

Equivalently all coefficients $c_i$ in $\log(Q/Q')=\sum_{i\ge1} c_i g_i$ are integers. Indeed the series $\exp(g_i)$ have integral coefficients and begin $1+t^i+\cdots$, so one can divide out their integral powers successively. Such catalogue entries differ by an integer translation of (2) for every $d$, hence only boundary terms distinguish their images. Retain one representative per class. For any two distinct representatives the first nonintegral $c_i$ occurs at a fixed finite index. Let $r_0(n)$ bound all such indices, or use zero if there is only one class.

## 2. Constraints from a change of variable

The [formal residue identity](../round16/profile.md#3-every-collision-comes-from-a-finite-list-of-affine-maps) supplies all possible coincidences $f_Q(x)=f_{Q'}(x')$ by a finite list of rational affine maps $x'=Tx$ for each fixed $d$. For clarity their defining identity is
$$
 \sum_i (Tx)_i g_i(s)\equiv
 \log\left(\frac{B_Q(\phi(s))}{B_{Q'}(s)}\phi'(s)
                  (s/\phi(s))^{d+1}\right)+\sum_i x_i g_i(\phi(s))
 \pmod{s^{d+1}},\quad
 \phi(s)=s+\sum_{j=1}^{d-1} b_j s^{j+1}. \tag{3}
$$
This corresponds to substitution in the formal residue with factor $dt/t^{d+1}$. The linear part is lower triangular with unit diagonal. At stage $j<d$, varying $b_j$ changes $(Tx)_j$ by $(j-d)b_j$ relative to setting $b_j=0$, and does not change any earlier coordinate. Thus the coefficients are uniquely determined by a pair, successively. The last coordinate then follows from equality of the outputs since it enters with coefficient $n$.

Except for identical tuples within an entry, take $r$ the first index with $b_r\ne0$. For all sufficiently large $d$ this exists. Indeed if $\phi=s$ then the map is translation by $(c_i)$, impossible between distinct retained entries when $d\ge r_0(n)$. We have
$$
 h=x'_r-x_r-c_r=(r-d)b_r\ne0,\qquad
 v'_{r+1}=v_{r+1}+b_r \tag{4}
$$
in the limiting directions. Here and below primes on directions denote the image by the linear part of $T$, since translations and $x'_1-x_1$ have bounded size at fixed $d$. For distinct entries necessarily $r\le r_0(n)$, while within one entry $h$ is an integer.

Two further facts follow from (3) at any $r<j<d$.

* The integrality of $(Tx)_j$ has the form
$$
 (j-d)b_j+(j-r)b_r x_{j-r}+C_j(x_1,\ldots,x_{j-r-1})\in\mathbb Z. \tag{5}
$$
Here $C_j$ is rational affine for given previous choices of the $b_i$. Indeed $g_i(\phi)-g_i(s)$ begins with $i b_r s^{i+r}$. Thus the coefficient of $x_{j-r}$ in the change is exactly $(j-r)b_r$, and $x_j$ itself is already integral.
* The limiting coordinate $v'_{j+1}$ equals $b_j$ plus a quantity fixed by the direction and previous choices. Indeed $b_j$ contributes $s^{j+1}b_j$ to $g_1(\phi)$ and does not yet affect the other basis elements, while $v_1=1$.

In particular (5) uses a **new** integer coordinate $x_{j-r}$ at each step. The earlier restrictions only used coordinates of smaller index, once the limiting direction is fixed.

## 3. Where most directions lie

Set $R=\lfloor d/100\rfloor$. We work with sufficiently large $d$ that $R>r_0(n)+2$. Up to a fraction $O(e^{-c_0 d})$ of simplex volume for some absolute $c_0>0$, all the following bounds hold simultaneously.
$$
 \left|d v_i-\sum_{j=i}^d\frac1{j+1}\right|
 \le \frac1{16}\max(1,R/i)\qquad(2\le i\le d). \tag{6}
$$
In particular the width allowed for $v_i$ is $w_i=\max(1,R/i)/(8d)$.

To verify this take $d$ independent exponential variables of mean one, indexed $1,\ldots,d$, and write $S$ for their sum. The ratios $u_i=E_i/S$, $i\ge2$, give the uniform simplex law by the change of variables with Jacobian $S^{d-1}$. For $Z_i=\sum_{j=i}^d(E_j-1)/(j+1)$ and $|s|\le i/2$ we have
$$
 \log\mathbb E e^{sZ_i}\le s^2/i
$$
by $-u-\log(1-u)\le u^2$ for $|u|\le1/2$. Using $s=\pm i/128$ gives probability at most $2e^{-\max(i,R)/16384}$ that $|Z_i|>\max(1,R/i)/64$. Also $|S/d-1|\le1/(64\log 400)$ outside a set of exponentially small probability by the same argument. Since $\sum_{j=i}^d1/(j+1)\le (\log 400)\max(1,R/i)$ for large $d$, the identity $dv_i=(d/S)(Z_i+\sum_{j=i}^d1/(j+1))$ proves (6) by a union bound.

## 4. Few coincidences among these directions

Discard tuples violating (6). This includes discarding them on **both** sides of a proposed collision. We lower bound the distinct output count of the remaining tuples only. Fix their source and target catalogue entries and a source direction in (6). All probabilities below are in the limiting residue-class experiment of Section 1. At each fixed $d$ the list of affine maps is finite. We may therefore take a common modulus divisible by the denominators of all the rational expressions in (5) for those maps. Equivalently we may build a finite tree of possible parameters by the interval and congruence tests below, then choose a common modulus. The direction conditions use finitely many linear inequalities and their boundaries cost zero volume.

Equation (4) shows $r<R$. Otherwise $h$ is a nonzero integer, whereas $|h|\le(d-r)w_{r+1}\le1/8$. For each $r$ there are at most $2d$ choices of $h$ since it lies in a translate of the integer lattice and $|h|\le(d-r)w_{r+1}$. In particular $0<|b_r|<1$, so $b_r$ in lowest terms has denominator at least two.

For $j>r$, after previous choices the direction test puts $b_j$ in an interval of length $w_{j+1}$. By (5), for given residues its possible values lie on a progression with spacing $1/(d-j)$. Through $j<R$ there are therefore at most
$$
 \prod_{j=1}^{R-1}\big(1+R/(j+1)\big)\le 4^R
$$
continuations per initial choice, by the binomial coefficient bound. For $R\le j<d$ the length is at most $1/(8d)$, allowing at most one continuation. If $(j-r)b_r$ has denominator $N_j\ge2$ in lowest terms, the fresh coordinate in (5) gives a uniform choice of $N_j$ equally spaced phases modulo one. The probability that the progression meets the required interval is at most
$$
 (d-j)w_{j+1}+1/N_j\le 5/8.
$$
This estimate is conditional on every earlier residue exposed along that branch. No independence between different branches is needed. Since $b_r$ has denominator at least two, at least $\lfloor(d-R)/2\rfloor$ of the final steps have $N_j\ge2$. Summing the resulting expected number of branches, the probability of any match is bounded by
$$
 2d^2\,4^R(5/8)^{\lfloor(d-R)/2\rfloor}=O(e^{-c_1 d}).
$$
A union bound over the fixed target catalogue and the discarded directions of Section 3 proves that all but an exponentially small proportion of the original tuples supply different values. The upper bound is the unmerged count. This proves (1).

## 5. Why the first-row loss is nonzero at six and seven

For $n=1$ the catalogue contains only $Q=1$. If $d=5$ or $6$, (4) gives $|h|\le (d-r)/(r+2)$ since $0\le v_{r+1}\le1/(r+2)$. At $r\ge2$ this excludes a nonzero integer except on the boundary when $d=6,r=2$. At $r=1$ the only possibilities are $\pm1$. Away from finitely many lower-dimensional boundaries, each fiber thus has size at most two. Order the pair by increasing $a$, so $h=1$. The density lost equals the sum of the densities of the pair domains in this orientation. Different maps cannot represent the same ordered pair by the triangular identities in Section 2.

[The exact computation](mixed.py) uses the following algorithm. Start at the simplex section in Section 1 and the lattice of all integer tuples. In each step $j$ set $b_j=0$ temporarily. Write the resulting row $j$ of (3) as $c+Lx$ and the current lattice as $x=e+Cz$, using integer columns in $C$. Let $N$ be the least common denominator of the entries of $LC$. Integrality requires
$$
 b_j=\frac{c+Le+i/N}{d-j},\qquad NLCz\equiv i\pmod N.
$$
All residues are possible for the new linear congruence by minimality of $N$. Intersect the lattice with it by extended gcd operations, multiplying the index by $N$. At $j=1$ use only $i=-1$.

To bound the finite range of $i$, write $L_{j+1}$ for the next row’s linear part with $b_j=0$. The next limiting coordinate is $L_{j+1}v+b_j$. It must be positive and, for index two, at most $1/3$. At later indices it must not exceed the preceding coordinate or the residual slack in (2). Bound each inequality by its extremum on the current vertices, then clip the polytope by the actual inequalities for each candidate. Equality-only regions have zero volume. The script intersects edges by exact rational interpolation. Two vertices are adjacent precisely when the facets they share contain no third vertex. Finally the last output coordinate is automatically integral since its coefficient is one and the other terms at integral arguments are integral.

Triangulate by coning each face from a vertex to its facets not containing that vertex. For a simplex in $v_1=1$ the absolute determinant of its vertex rows equals $(d-1)!$ times its volume, exactly the factor converting volume to density at $n=1$. Divide by the lattice index for each surviving map. At $k=6$ there are 26 full-dimensional pair domains. At $k=7$ the calculation stops after certifying one such domain. The [recorded output](mixed.txt) includes the exact rational density at six and an explicit lower bound on the loss at seven. Run `python3 -B mixed.py` to reproduce it.
