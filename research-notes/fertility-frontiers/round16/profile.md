# Rational densities in mixed fertility rows

**Rudik Rompich · Proof draft for review**

Take the model from [Round 15, Section 6](../round15/profile.md#6-all-lower-multiplicity-sets-containing-a-repeated-size). A fixed largest letter occurs $k\ge2$ times. The first map splits recursively at the last maximum there, and the first maximum elsewhere. The second always splits at the first maximum. Write $F,G$ for the preimage counts. Arbitrarily many lower labels are available and omissions are allowed. Each used lower label independently has a multiplicity in a fixed set $S$ of positive integers containing at least one integer $\ge2$.

Fix $n\ge1$, and let $R_n(Y)$ count distinct positive values $G\le Y$ for which $F=n$. Put
$$
 d=k-1,\qquad M=\sup S,\qquad D=\min(M,d),\qquad g=\gcd S.
$$
The supremum may be infinite.

**Theorem.** There is a positive rational number $C$ such that
$$
 R_n(Y)=C\left(\frac{d!Y}{n}\right)^{D/d}
         +O_{n,k,S}\big(Y^{(D-1)/d}\big). \tag{1}
$$
The leading constant is computable from $n,d,M,g$ alone. It is independent of $g$ if $M>d$. In particular the **natural density exists and is positive and rational in every uniform row**, with $S=\{k\}$. For $M<d$ the density is zero and (1) describes the sparse set. The distinct-letter case, excluded here, is covered by the [permutation argument](../round14/profile.md#5-distinct-lower-letters).

Two ingredients give the improvement over the previous order-of-growth estimate. First, several branches can share each new label in a construction attaining the full parameter region up to a bounded boundary. Second, a change of variable in a formal residue turns every coincidence of outputs into one of finitely many rational affine maps. This works even when the coefficient formula is nonlinear in several parameters.

## 1. The parameter region

Use the hare cut series $P_X(t)=\sum_{i\ge0} C_i(X)t^i$ on lower words, with $C_i$ the weak cut sum into $i+1$ parts. Write $v_X$ for its order and $Q_X=t^{-v_X}Z^{-|X|-1}P_X$, where
$$
 Z=(1-t)^{-1},\quad
 K_c=1+\sum_{i=1}^{c-1}t^{i+1}Z^i,\quad
 E_r=K_r/K_{r-1}=1+t^r+O(t^{r+1})\quad(r\ge2).
$$
We repeat the consequences of the [cut decomposition](../round15/profile.md#the-coefficient-coordinates) needed here. Both scores positive force a target $X m^k$ with all lower letters in $X$, and then $F=C_1(X)$, $G=C_k(X)$. Up to a finite set of values, $v_X=1$ and its leading coefficient is $n$.

At forced boundaries the normalized polynomials multiply and the orders add plus one. Constant runs have order zero and normalized polynomial one. A terminal run $y^c$ above a nonempty lower $U$ is inherited if $v_U\ge c$. It lowers the order by $c$ and multiplies the normalized polynomial by $Z^{1-c}K_c$. Otherwise stop at $V=U y^c$, with $p=C_c(U)\ge2$. Its normalized polynomial $Q_V$ has constant term $p$. In fact
$$
 |U|\le2p-3,\qquad c\le p-1 .
$$
The first bound is the [cut length inequality](../round7/mixed.md#1-cut-data-and-a-length-inequality). For the second, a minimal positive factorization into $v_U+1$ nonempty pieces gives at least $\binom{c+1}{v_U+1}\ge c+1$ weak factorizations. This also bounds the stopping words when $S$ is unbounded.

Form the finite catalogue $\mathcal Q$ of all products of stopping polynomials for which $\prod p=n$, with each individual stopping word having multiplicities at most $M$. Order-normalize its alphabet when listing it. Use the empty product at one. These local bounds suffice for the construction below. The catalogue is nonempty by taking a tight word of length $n-1$ and a fresh top when $n\ge2$.

Write $m_c$ for the numbers of inherited runs of size $c$. With $L=|X|$, put
$$
 a=L-\sum_c(c-1)m_c,\qquad j_r=\sum_{c\ge r}m_c .
$$
The order-one condition forces at least $2+\sum_c c m_c$ leaves, so $L\ge 2+2\sum_c c m_c$. We count integer points $x=(a,j_2,\ldots,j_D)$ in the cone
$$
 a\ge0,\qquad j_2\ge\cdots\ge j_D\ge0,\qquad
 3j_2+\sum_{r=3}^D j_r\le a. \tag{2}
$$
When $D=1$ omit the inequalities involving $j_r$. If $M\le d$, impose also
$$
 a+\sum_{r=2}^D j_r\equiv0\pmod g. \tag{3}
$$
Indeed the left side equals $L$ in this case. In general the omitted excess in $L$ is $\sum_{c>D}(c-D)m_c$. The output is
$$
 f_Q(x)=[t^d] Z^{a+1}Q\prod_{r=2}^{D} E_r^{j_r},\qquad Q\in\mathcal Q . \tag{4}
$$
Thus (2)–(4) cover every output except finitely many. We show that all points outside bounded-width strips along the faces of (2) are attainable for each $Q$.

## 2. Completing the multiplicities with bounded extra length

First assume $3\le M<\infty$. We claim that arbitrary nonnegative counts $m_c$ for $2\le c\le M$ with $m_M\ge1$ can be realized, for the chosen $Q$, at **every** length
$$
 L\equiv0\pmod g,\qquad L\ge 2\sum_{c=2}^M c m_c+C_{n,S} . \tag{5}
$$
Inherited single runs need no prescription. It suffices to realize the corresponding series, regardless of which decomposition is used to read it.

Reserve one size-$M$ run for the final step. Each other prescribed size-$c$ operation on a positive block takes $c$ singleton leaves in strictly descending order below its final maximum, appends these leaves and then $c$ copies of a new maximum. The $c$ boundaries are forced inside the prefix before this new run, so the result is positive and has gained the desired factor at cost exactly $2c$ letters. The difficulty is to keep the number of incomplete labels bounded.

For each $c$ separately put $p=\lfloor M/c\rfloor$, $r=M-pc$. Use $p$ positive branches, each starting in its own fresh constant run of length $M$. Perform $b$ steps simultaneously in all $p$ branches, where $pb$ is the largest multiple of $p$ not exceeding the requested number of operations after the reservation. Skip this group if $b=0$. The remaining fewer than $p$ operations may be done separately on fresh material. Each simultaneous step $i=1,\ldots,b$ uses the **same** new maximum $y_i$ on every branch. These maxima are increasing above all initial runs.

* In the first branch fill the first $r$ leaf slots at step $i$ by $y_{i-2},y_{i-3},\ldots,y_{i-r-1}$. Use ordered placeholder labels $y_{-r},\ldots,y_0$ below the initial runs for nonpositive indices. The list is empty if $r=0$. All these leaves lie below the preceding final maximum. Each $y_i$ for $i>0$ therefore appears $pc$ times in its own step and at most $r$ times subsequently. Only the last $r+1$ such labels can have fewer than $M$ copies.
* Fill all other leaf slots by labels below the placeholders and initial runs. For each fixed branch and slot repeat a label for $M$ consecutive steps, then use a fresh one. Use disjoint ordered ranges for the slots to make each leaf list strictly descending. Each slot leaves at most one incomplete label.

Consequently the number of incomplete labels is bounded in terms of $M$ alone. To combine the branches concatenate two positive blocks and append a fresh maximum. The first boundary is forced even though the branches share the same last maximum, since any crossing interval ends lower or contains separated maxima. After this first join the new maximum is strictly higher, and the remaining joins are forced in the usual way. The number of joins is bounded independently of $b$.

Combine these groups, the bounded remainders, and positive representatives of the factors of $Q$ using descending disjoint alphabets and fresh joining maxima. Start with a singleton for the empty product. This yields a positive block $A$ with the required factors except the reserved one. The excess length over twice the sum of the prescribed run sizes used so far and the number of incomplete labels are both $O_{n,M}(1)$.

Apply the [uniform completion, steps 1–3](../round15/profile.md#a-uniform-construction-for-every-mge3) to $A$. It joins each missing run with a singleton root, completes these roots with a complementary tight block, and puts $M+2$ positive blocks before a final $M$-fold maximum. This supplies the reserved operation, gives order one and makes every multiplicity $M$. The number of extra letters is bounded because the number of incomplete labels is bounded. For clarity, the completion works for any positive $A$ of multiplicities at most $M$. The initial joining run above $A$ makes the subsequent right leaves lower than the current final letter even if they supply copies of symbols already in $A$.

In the chain of right leaves of that completion, each additional fresh run of length $s\in S$ adds $s+M$ to the total length. The new joining root is completed to multiplicity $M$ by the complementary block. Splitting one fresh size-$M$ leaf into two consecutive right leaves of lengths $1,M-1$ adds $3M$ relative to using neither. The available increments include $2M,3M$ and every $s+M$, and their gcd is $g$. They generate all large multiples of $g$ by the elementary residue argument for a numerical semigroup. This proves (5).

### From (5) to the full cone

When $M\le d$, take $m_c=j_c-j_{c+1}$ for $2\le c\le D$ with $j_{D+1}=0$. Then $L=a+\sum_{r=2}^D j_r$ and the excess $L-2\sum c m_c$ is $a-3j_2-\sum_{r=3}^D j_r$. When $M>d\ge2$, use the same initial prescription and replace a bounded number of size-$d$ runs by one of size $M$ and $u$ of size $d+1$, with $0\le u<g$. This leaves the visible $j_r$ unchanged and increases the necessary $L$ by $M-d+u$. Choose $u$ to achieve $L\equiv0\pmod g$. The required excess decreases by only this bounded amount. The omitted edge cases $j_D$ small or insufficient slack lie within bounded distance of a face of (2). If $d=1$ choose one size-$M$ run and $u$ size-two runs to adjust $L=a+M-1+u$ instead. This gives all large $a$.

For unbounded $S$, restrict the construction to one fixed permitted size $M'>\max(d,2)$ large enough to cover every stopping word in the catalogue. This already fills the unconstrained interior. Finally $M=2$ follows directly from the [two-parameter completion](../round15/profile.md#2-filling-the-parameter-region) with $g=1,2$, including the freedom to choose $j_2$ to meet the parity when $d=1$.

## 3. Every collision comes from a finite list of affine maps

Extend $x$ by zeros to length $d$, using $x_1=a$ and $x_r=j_r$ for $2\le r\le D$. Work in rational power series and put
$$
 g_1=\log Z,\qquad g_r=\log E_r\ (2\le r\le d),\quad
 B_Q=ZQ.
$$
Since $g_r=t^r+O(t^{r+1})$, they form a basis of the series with zero constant term modulo $t^{d+1}$. The same notation $f_Q$ now denotes the polynomial on all $d$ coordinates obtained by extracting $[t^d] B_Q\exp(\sum x_r g_r)$.

For a polynomial $\phi(s)=s+\sum_{i=2}^{d+1}u_i s^i$ with rational coefficients, there is a rational affine map $T=T_{Q,Q',\phi}$ satisfying
$$
 f_Q(x)= f_{Q'}(Tx)\qquad\text{identically}. \tag{6}
$$
Indeed extract the coefficient as a formal residue against $dt/t^{d+1}$ and substitute $t=\phi(s)$. This substitution preserves the residue since all Laurent monomials other than $t^{-1}$ are derivatives and $\phi'/\phi$ has residue one. Express
$$
 \log\!\left(\frac{B_Q(\phi)}{B_{Q'}(s)}
                    \phi'(s)(s/\phi(s))^{d+1}\right)
       +\sum_i x_i g_i(\phi)
 \equiv\sum_i (Tx)_i g_i(s)\pmod{s^{d+1}}. \tag{7}
$$
The ratio inside the logarithm has constant one, as both catalogue entries have constant $n$. The linear part of $T$ is lower triangular with diagonal entries one. Varying $u_{r+1}$ by $v$ leaves the first $r-1$ coordinates unchanged and adds $(r-d)v$ to coordinate $r$. In fact $\log\phi'$ contributes $(r+1)v$ and $-(d+1)\log(\phi/s)$ contributes $-(d+1)v$ in degree $r$. The remaining terms agree through that degree.

We construct a finite list of these maps that captures **all** coincidences on (2). Suppose $f_Q(x)=f_{Q'}(x')$. Their leading terms $n a^d/d!+O((a+1)^{d-1})$ imply $a'-a=O(1)$. Initially take $\phi(s)=s$. Given a fixed choice through $u_r$, keep all later coefficients zero for now. Suppose $w=Tx$ already agrees with $x'$ through coordinate $r-1$. Then
$$
 x'_r-w_r=O(1).
$$
For $r=1$ this follows from the first-coordinate estimate and the fixed translation. For $r\ge2$ all coordinates of $w,x'$ are $O(a+1)$, and they have the same first coordinate $a'$. Subtract the contribution with all coordinates from $r$ onward set to zero from both sides of (6). Each remaining expression at $v=w,x'$ equals
$$
 \frac{n(a')^{d-r}}{(d-r)!}v_r+O((a'+1)^{d-r}).
$$
Indeed the first term from $g_r$ has degree $r$, every further factor from a coordinate of index at least two consumes at least two degrees for one power of $a'+1$, and the first term from a higher index already loses one degree. This proves the bound also for bounded $a'$ by the coordinate bounds.

Since $T$ is rational and $x,x'$ integral, this bounded difference lies in a fixed rational lattice. At $r<d$ each of its finitely many options determines $u_{r+1}$ making the $r$th coordinates match by (7). At $r=d$ the equality is automatic because the last coordinate has coefficient $n$ once all previous ones agree. This finite induction proves $x'=Tx$ for a map on the list. For $d=1$ equality already forces the unique translation. The bounds are effective, for example by summing absolute coefficients in the finite polynomial remainders after the indicated leading terms are removed.

## 4. Counting distinct outputs

Set $H=(d!Y/n)^{1/d}$. For each $Q$ take the first $D$ coordinates in (2), $a\le H$, subject to (3) when applicable. This differs from the tuples for actual outputs through $Y$ only by $O(H^{D-1})$ points. Indeed the finite exceptions and bounded edge strips cost this much, as does replacing the output cutoff by $a\le H$ by the common leading term. Points with a nonpositive formal output are confined to bounded $a$.

Order the catalogue and use lexicographic order within each entry. Keep a tuple only when there is no smaller one with the same value. By Section 3 this discards a finite union of sets defined by $x'=Tx$ with a fixed rational affine map, membership of $x'$ in the corresponding region, integrality, congruences and lexicographic comparison. Integrality of rational affine coordinates and (3) depend only on a fixed residue class of $x$ modulo a common denominator times $g$. The coordinates after $D$ must vanish. The other conditions are rational affine equalities or inequalities. Thus by splitting into residue classes and applying inclusion-exclusion we need only count lattice points in finitely many bounded polyhedral regions with fixed offsets and upper truncation $H$.

For each full-dimensional piece the count is its limiting rational volume after scaling by $H$, divided by the lattice index, times $H^D$, up to $O(H^{D-1})$. To see this, drop identically true constraints and remove any impossible ones before scaling. The fixed offsets then affect only bounded-width strips along finitely many hyperplanes, which meet $O(H^{D-1})$ fundamental cells. The same bound handles boundaries, strict inequalities and lower-dimensional pieces. The remaining constant is a rational polytope volume divided by an integer, hence rational by triangulation. This proves (1). It is positive because (2) has positive volume at unit truncation, and the finite list bounds the number of preimages of each output uniformly.

### First-row densities through top multiplicity five

For $n=1$, the catalogue consists of $Q=1$. At $d\le4$ different tuples give different outputs except for $O(H^{D-1})$ boundary tuples. Indeed if the first difference is at coordinate $r< D$, the difference $h$ there is a bounded nonzero integer by Section 3 (take $\phi=s$ until this first mismatch). For $d-r\ge1$, subtracting values and expanding the first two relevant degrees gives, with $x'_r-x_r=h$,
$$
 0=\frac{h\,a^{d-r}}{(d-r)!}
   +\frac{(x'_{r+1}-x_{r+1})a^{d-r-1}}{(d-r-1)!}
   +O((a+1)^{d-r-1}).
$$
To see this factor out the first $r-1$ common coordinates when $r\ge2$, or factor out $Z^a$ when $r=1$. A bounded change in coordinate $r$ creates the first term. Its interactions with any index $\ge2$ cost at least two degrees per additional power of $a$. A first difference in any index higher than $r+1$ is already within the error. For $r=1$ use $Z^h=1+ht+O(t^2)$.

Now both coordinates at index $r+1$ are between zero and $(a+O(1))/(r+2)$ by (2). Thus $1/(d-r)\le1/(r+2)+O(1/a)$, impossible for large $a$ unless $d=4,r=1$. That case forces one of the two points within bounded distance of $j_2=0$, so costs only the stated boundary error by bounded fibers. A first difference at $r=D$ is impossible at large $a$ since higher coordinates are zero and the first term alone dominates (at $r=d$ the dependence is exactly linear).

For $D=d$ and no congruence, put $u_r=j_r-j_{r+1}$ with $j_{d+1}=0$. The cone at fixed $a$ becomes $u_r\ge0$, $\sum_{r=2}^d(r+1)u_r\le a$. Integration up to $a=1$ gives volume $2/(d!(d+1)!)$. Hence for uniform $k=2,3,4,5$ the first-row densities are respectively $1,1/3,1/12,1/60$, or $2/k!$.

## 5. Checks

[profile.py](profile.py) checks the formal residue maps, small collisions and direct inverse counts of completed uniform words. The [recorded output](profile.txt) gives reproducible finite diagnostics. The proof of the limiting density does not use any numerical extrapolation.
