# Crossing constraints and concentration for ordered histories

**Rudik Rompich · proof draft for review**

Use the [two random orderings](../round14/orders.md) from the previous round. In particular there is a fixed nonempty initial prefix $P_0=z^2+z^3$, the first block has length $7n/8$, the second $n/8$, each has prescribed letter multiplicities within $n^{2/3}$ of its expected numbers, and a common suffix consists of ordinary letters. Write $P=H+Du+Eu^2+\cdots$ for the output, $z=(1-u)^{-1}$.

**Theorem.** Uniformly in the prescribed multiplicities and in the length and shifts of the common ordinary suffix,
$$
 \sup_{b,c}\Pr\{H=b,\ D\equiv c\pmod b\}=O(n^{-3}). \tag{1}
$$
The maximum probability at any fixed $H$ alone is $O(n^{-3/2})$. For an all-ordinary random block of length $n$ over a bounded alphabet containing two shifts each used at least $\epsilon n$ times, with any fixed nonempty starting prefix and any common ordinary ending, the maximum probability of any normalized order-$k$ class is
$$
 O_{k,\epsilon}(n^{-3(k+1)/2})\qquad(k\ge1), \tag{2}
$$
with constants also depending on the fixed alphabet and prefix. These bounds apply to the matching probability of two independent samples by conditioning on the first sample. They are polynomial. The [sufficient condition for power growth](../round14/orders.md#1-a-precise-sufficient-condition) asks for exponential decay.

## 1. A crossing constraint allowing arbitrary mode strings

Consider two paths after the same nonempty prefix, with the same mode at every position and equal sums of shifts. Put $d_j$ equal to the difference of cumulative shifts through position $j$. If the paths are distinct and have the same **exact** $H,D$, the list of $d_j$ has at least two sign changes after zeros are deleted. Equality of $H$ alone requires at least one change.

Work with $F=P/z$ and regard it as a series in $u$. Each update is
$$
 T_{s,e}F=\frac{A_{s,e}F-F(0)}u,\qquad
 A_{s,e}=z^{s+1}K^e,\qquad K=1+u^2z.
$$
Here $F(0)$ denotes the constant in $u$. We temporarily permit the ordinary shift one in intermediate paths. All resulting states are nonnegative combinations of positive powers of $z$, by the monomial formula in [rigidity.md](rigidity.md).

For positive coefficient sequences $f,g$ write $f\prec g$ if $g_j/f_j$ is strictly increasing, and $f\preceq g$ for weak increase. A positive linear combination of sequences below $g$ stays below $g$, also in the strict case, by adding the adjacent cross-product inequalities. Every update preserves both relations. Indeed the coefficients of $A_{s,e}$ are log-concave by [the convolution argument](../round11/collisions.md#3-a-log-concavity-bound-for-arbitrary-paths), which applies also at the temporary shift. Thus its lower triangular convolution matrix has nonnegative two-row minors. The two-column Cauchy–Binet identity gives the output inequalities, strictly when the inputs are strictly ordered because the minor on rows $j+1,j+2$ and the same columns is one. Dropping the first coefficient preserves the conclusion. Also $z\preceq F$ for any nonzero nonnegative combination of positive powers of $z$, with strictness if any exponent exceeds one. In particular $z\prec T_{s,e}z$ for every letter.

Moving one unit of shift one position earlier gives the exact difference
$$
 T_{b,e} T_{a+1,f} F - T_{b+1,e} T_{a,f} F
   =F(0) T_{b,e}z . \tag{3}
$$
This follows by cancellation of the common product and $z-1=uz$. For any common suffix the difference stays strictly positive coefficientwise. Moreover the pulse $T_{b,e}z$ is strictly below $T_{b,e} T_{a+1,f}z$ in the relation $\prec$. Thus after the remaining common suffix the difference is still strictly below the output of the earlier-shift path on input $z$. With input $z$ this proves that moving one unit earlier **decreases the output in ratio order**, since the earlier-shift output minus the lower-ratio pulse is the later-shift output.

Let $U,L$ denote two blocks with the same modes and total shift, with $U$ having the larger or equal cumulative shift at every position and at least one strict inequality. One can transform $L$ to $U$ by moves (3). From right to left across edge $j,j+1$ transfer the required surplus $d_j\ge0$, one unit at a time. The shift left at position $j+1$ is its final value, so legal lower bounds on the shifts are respected. By the preceding monotonicity all intermediate outputs from input $z$ are at most $T_L z$ in ratio order. Here $T_L$ applies the block in chronological order. Summing the successive differences for any admissible input $F$ gives
$$
 0<T_U F-T_L F\prec T_L z . \tag{4}
$$
The inequality on the left is coefficientwise strict. Also $z\prec T_U F-T_L F$, since each difference is a positive multiple of a nonempty sequence of updates of $z$.

If the cumulative difference has only one nonzero sign, (4) separates the counts. Suppose it changes sign once. Name the paths $P,Q$ so $P$ is first above $Q$, and let $j$ be the first index at which $P$ is strictly below $Q$. Let $L$ have the pointwise minimum of the two cumulative sums. It agrees with $Q$ through $j-1$ and with $P$ strictly after $j$. The intervening shift equals $s_j(P)+d_{j-1}$, between the two shifts at $j$, so it is allowed under the temporary convention. Write $V$ for the tail of $L$ after $j$.

* The positive difference $T_PF-T_LF$ is strictly above $T_V z$ in ratio order. Indeed at time $j$ the two cumulative sums agree and (4) shows the difference strictly above $z$.
* To compare $Q$ with $L$, perform the transfers from $L$ to $Q$ on edges $j$ and later. At every intermediate path the output from $z$ of its tail after $j$ is at most $T_Vz$ in ratio order. Moves strictly within the tail have this monotonicity by (3). A move across edge $j$ just decreases the first tail shift by one. This also decreases ratio order weakly, since for a log-concave sequence $f$ one has $f\preceq zf$ by summing the nondecreasing ratios $f_{i-r}/f_i$ for fixed offsets $r\ge0$ (use zero before the start). Apply this to $A_{s,e}z$ before dropping its first coefficient. For each move strictly inside the tail, its pulse is strictly below the new tail output from $z$ by the proof of (4). For each move across edge $j$, its pulse is a positive multiple of the new tail output from $z$ by (3). Thus $T_QF-T_LF\preceq T_Vz$.

Consequently the two positive differences cannot agree in their first two coefficients. These coefficients for a state $F$ are $H,D-H$, proving the crossing constraint even if the cumulative difference jumps across zero.

## 2. Bounding the number of integer alignments

In either probability model with shifts bounded by $S\ge2$ before the common ending, there are at most $O_S(1)$ possible **exact** values of $D$ for each fixed $H,D\bmod H$. Constants may also depend on the initial polynomial. Here the ending itself can use arbitrarily large ordinary shifts.

First bound all successive coefficient ratios of $F$ in the $u$ variable before the ending. They are nonincreasing by [log-concavity](../round11/collisions.md#3-a-log-concavity-bound-for-arbitrary-paths). Put $A=z^{S+1}K$ and take a fixed $C$ so large that $A(2/C)\le2$ and the initial coefficient ratios are at most $C/2$. Define the formal series $B=1/(A-Cu)$. Then $T_{S,1}B=CB$, and $B_0=1$, $B_j\ge(C/2)B_{j-1}$. For induction the recurrence
$$
 B_j=CB_{j-1}-\sum_{v=1}^j [u^v]A\cdot B_{j-v}
$$
subtracts at most $(C/2)(A(2/C)-1)B_{j-1}$. Thus the initial state is below $B$ in ratio order. Given $F\preceq B$, we have
$$
 T_{s,e} F\preceq T_{S,1}F\preceq CB.
$$
For the first comparison multiply $A_{s,e}F$ by $z^{S-s}K^{1-e}$, whose coefficients are nonnegative. The ratio argument for $f\preceq zf$ applies with these weights since $A_{s,e}F$ is log-concave. Every ratio is therefore bounded by $C$.

For an ordinary common ending each update consists of convolutions by $z$ followed by dropping the first coefficient. Both are nonexpansive in the supremum distance between the sequences of successive ratios. Indeed writing $r_j=f_j/f_{j-1}$ and $b_j=(zf)_j/(zf)_{j-1}$,
$$
 b_1=1+r_1,\qquad b_j=1+r_j(1-1/b_{j-1})\quad(j\ge2).
$$
Also $b_{j-1}\ge r_j$ by log-concavity and the preceding comparison. If two inputs have ratio distance at most $D_*$, then inductively
$$
 |b_j-b'_j|\le D_*(1-1/b_{j-1})
 +\frac{r'_jD_*}{b_{j-1}b'_{j-1}}\le D_*.
$$
All intermediate sequences are log-concave. Hence $D/H=1+[u]F/F(0)$ ranges over an interval of length at most $C$ even after the ending. At a fixed residue this leaves at most $1+\lfloor C\rfloor$ integer alignments. Exact $H,D$ together with a normalized class determine all its exact coefficients through the prescribed order.

## 3. A chain bound for binary orderings

Choose $m$ positions among $N$ uniformly, with $\epsilon N\le m\le(1-\epsilon)N$. Under componentwise comparison of their increasing lists, the subsets can be partitioned into chains numbering at most
$$
 O_\epsilon\!\left(\binom Nm N^{-3/2}\right). \tag{5}
$$
This comparison orders the running counts of the chosen positions in reverse.

Here is a self-contained proof. Grade by the sum of the positions minus $m(m+1)/2$. On an orthonormal basis $v_1,\ldots,v_N$ let
$$
 Uv_j=\sqrt{j(N-j)}v_{j+1}
$$
with last value zero, and set $L=U^*$. Act on the exterior power of order $m$ by summing the action in each coordinate. The standard ordered wedges are orthonormal, and $L$ is still adjoint to $U$. On rank $r$ one has
$$
 LU-UL=(m(N-m)-2r)I .
$$
Indeed the one-coordinate commutator is $N+1-2j$ on $v_j$ and distinct coordinates commute. Thus $U$ is injective below the middle rank by taking inner products, and $L$ is injective above it. The nonzero entries only move one position to an unoccupied neighboring position. The support of a full column rank matrix matches its columns to distinct rows, by expanding a nonsingular minor. Use such matchings to link each adjacent pair of ranks towards the middle, choosing one perfect matching if two middle ranks tie. The resulting chains each meet a middle rank.

To bound each rank size, let $X_j$ be independent Bernoulli variables of parameter $m/N$. By Fourier inversion the probability of any specified pair $(\sum X_j,\sum j X_j)$ is at most
$$
 \int_{[-1/2,1/2]^2}
 \exp\!\left(-c_\epsilon\sum_{j=1}^N\|x+jy\|^2\right)\,dx\,dy ,
$$
where the norm denotes distance to the nearest integer. This follows by integrating the product of the characteristic functions, using $|1-p+p e^{2\pi i t}|^2=1-4p(1-p)\sin^2(\pi t)$. For $|y|\ge1/N$ the geometric sum of $e^{2\pi i jy}$ has magnitude at most $1/(2|y|)\le N/2$. Taking real parts after rotation by $x$ bounds the sum of squared distances below by a constant times $N$, using $1-\cos(2\pi t)\le2\pi^2\|t\|^2$.

Otherwise reduce $x'=x+(N+1)y/2$ to $[-1/2,1/2]$. If $|x'|\le1/4$, take the central indices $|j-(N+1)/2|\le N/4$ so no wrap occurs. Squaring and adding gives a lower bound of order $N(x')^2+N^3y^2$ by symmetry. For $|x'|>1/4$ take the central indices within $N/8$ to get a lower bound of order $N$. The integral is therefore $O_\epsilon(N^{-2})$. Conditioning on $\sum X_j=m$ costs $O_\epsilon(\sqrt N)$ by Stirling's formula. This proves (5).

## 4. From chains to the probability bounds

In the first ordering block mark all slots containing either $(0,0)$ or $(2,0)$. There are $\asymp n$ copies of both by the prescribed multiplicities. Condition on the marked locations, all other letters and the second block. The remaining assignment is a uniform binary ordering. For an all-ordinary sample use any two shifts occurring with the stated frequencies. Let $r=1$ for count alone, $r=2$ for exact $H,D$ with arbitrary modes, and $r=k+1$ for exact coefficients through degree $k$ in the all-ordinary case.

Divide the marked slots chronologically into $r$ groups as equal in size as possible. Condition also on the number of each kind in each group. Except with probability $O(\exp(-c n))$ each group contains a positive proportion of each kind. Indeed realize the marked ordering as independent Bernoulli variables of the observed overall density conditioned on their total. The conditioning costs $O(\sqrt n)$, and the ordinary exponential binomial tail bound applies to each group before conditioning. The group assignments given their totals are independent.

Partition each group into chains by (5). In a product of $r$ chains, two different assignments give cumulative shift differences having at most $r-1$ sign changes. Each group has equal totals and its cumulative differences have one weak sign, including any intervening fixed letters. Thus at most one assignment in a product of chains gives the specified exact coefficients. For $r\le2$ use Section 1, and otherwise use [the ordinary sign argument](rigidity.md#2-ordinary-continuations). Dividing the number of products by the number of assignments proves $O(n^{-3r/2})$. Section 2 then gives (1) and (2).

## Verification

Run `python3 -B rigidity.py` for [the exact checks](rigidity.txt) of both notes. They test the mixed-mode expansion, the ordinary sign condition with integral translations, the mixed crossing condition including jumps across zero, and the coefficient-ratio bound. They are finite diagnostics, with no claim of certifying the asymptotic probability estimates by enumeration.
