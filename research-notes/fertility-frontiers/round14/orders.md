# A collision test on two random orderings

The [projection method](../round11/projection.md) needs excess growth at some fixed order. We can confine the missing estimate to a finite alphabet with a common short ending and exact coefficients. In particular, for this target we can discard **every pair sharing its first seven eighths**, even at order one.

## 1. A precise sufficient condition

Start with $P_0=z^2+z^3$, $z=(1-u)^{-1}$. Take the [restricted alphabet](pressure.md#1-statement) through shift 96. At $u_0=1/16$ put
$$
 \sigma=287/250,\quad w_i=w_i(u_0),\quad
 Z=\sum_i w_i^{-\sigma},\quad p_i=w_i^{-\sigma}/Z,\quad
 \ell=\sum_i p_i\log w_i,\quad h=-\sum_i p_i\log p_i .
$$
The [integer certificate](../round11/sieve.py) gives $Z>1.0008$, so $h=\sigma\ell+\log Z>8\ell/7$.

Use $n$ divisible by eight. Make two consecutive blocks of sizes $7n/8,n/8$. Prescribe the multiplicity of each letter in each block within $n^{2/3}$ of its block size times $p_i$, with the correct totals. In each block order the prescribed multiset uniformly. Use the two blocks independently, then append a fixed list $T$ of $\lceil n^{1/4}\rceil$ ordinary steps of shifts between two and $2\lceil\exp(1000\log^2 n)\rceil$. Write $F=P/z$ after this ending.

**Open estimate.** For some fixed integer $k\ge1$ and $\eta>0$, two independent draws with the same prescriptions and ending satisfy, uniformly for all large $n$ and these choices,
$$
 \Pr\{\text{first blocks differ and }F_1\equiv F_2\bmod u^{k+1}\}
 \le \exp(-(1+\eta)n\ell). \tag{1}
$$

**Proposition.** Estimate (1) implies $W(y)\ge y^\delta$ for all sufficiently large $y$ and some fixed $\delta>0$. It is enough to establish (1) on a sequence of prescriptions and endings, one for each sufficiently large multiple of eight, for which at least an $\exp(-o(n))$ fraction of the histories end coprime.

**Proof.** By Stirling each space has $\exp(nh+o(n))$ histories uniformly. The probability of identical first blocks is $\exp(-7nh/8+o(n))$, already within the desired bound after decreasing $\eta$. This estimate includes the diagonal.

Draw instead $n$ independent letters with law $p_i$. Both blocks have the required multiplicities with probability tending to one by Chebyshev and the fixed alphabet size. The [prime-order estimate](../round11/sieve.md#3-iterating-the-two-bounds) simultaneously permits the [restoration suffix](../round11/sieve.md#4-restoration-lemma) with probability tending to one. Conditional on the two multiplicity lists the block orders are uniform. Choose lists where at least half are eligible. There are at most $\exp(O(n^{1/4}\log^2 n))$ possible endings, so one fixed ending produces coprime outputs on an $\exp(-o(n))$ fraction. On these paths the final counts are at most $\exp(n\ell+o(n))$ by evaluation up to step $n$ and the restoration bound. In fact even an arbitrary such ending has subexponential extra cost, since the degree is then $\exp(O(\log^2 n))$ and each step ratio is at most the current degree plus the shift.

The degree bound lets us retain a common value of $\lfloor D/H\rfloor$ at a further $\exp(o(n))$ cost. At this value two normalized order-$k$ classes agree exactly when the first $k+1$ coefficients of $F$ agree, since an aligning power of $z$ changes $D/H$ by its integer exponent. Thus on the retained subset the probability of a class collision is at most $\exp(-(1+\eta)n\ell+o(n))$ after shrinking $\eta$ as above. Cauchy gives at least $\exp((1+\eta)n\ell-o(n))$ distinct classes. All words are eligible for projection, including the length bound by the last spare root. For every large $y$ choose $n$ rounded down to a multiple of eight from $(1-\epsilon)\log y/\ell$ with fixed $\epsilon>0$ small enough that $(1-\epsilon)(1+\eta)>1$. This gives a superlinear power through cutoff $y$. Apply the [fixed-order reduction](../round11/projection.md#1-one-fewer-coefficient) and then the [typical-row criterion](../round10/residues.md#result).

## 2. What changing the order does

Let $A_i=z^{s_i+1}K^{d_i}$ and $T_iF=(A_iF-F(0))/u$. Exchanging two adjacent letters gives the exact identity
$$
 T_jT_iF-T_iT_jF=F(0)\frac{A_i-A_j-(s_i-s_j)u}{u^2}. \tag{2}
$$
Indeed the $A_iA_jF$ terms cancel, and $[u]A_i=s_i+1$. In increasing lexicographic order of $(s,d)$ every coefficient of $A_i$ from degree two onward strictly increases. At equal shift this follows from $K-1=u^2z$. Across consecutive shifts the closest case reduces to $z-K=u$, multiplied by a positive power of $z$. The effect of a swap therefore has strict sign in every coefficient. A common suffix preserves strict sign by the positive convolution rule. This rules out coincidences whenever all adjacent exchanges can be made in the same direction.

More generally write $m=n+|T|$ and $H_j$ for the count after step $j$. With $A_j$ now indexed by position, iteration gives
$$
 u^m F_m=F_0\prod_{j=1}^m A_j-
 \sum_{i=1}^m H_{i-1}u^{i-1}\prod_{j=i+1}^m A_j .
$$
The product term is identical for the two orderings. Thus (1) asks for a bound on equality of coefficients $m$ through $m+k$ in the two sums. The dependence of the earlier counts on the ordering is the main unresolved issue. The sign test alone allows many incomparable orderings.

## 3. Finite check

[The test](orders.py) uses three copies each of $(0,0),(1,1),(2,0)$ and two of $(2,1)$ in one block. Among [92,400 orderings](orders.txt), six unordered pairs agree in count before a final lift. None agree in both exact count and linear coefficient. With one extra ordinary shift of two, even the counts are distinct in this example. These checks illustrate (2) and the effect of a common suffix. They do not estimate the probability in (1).
