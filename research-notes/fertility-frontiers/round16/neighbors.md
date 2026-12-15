# A sufficient estimate involving only close input pairs

**Rudik Rompich · Round sixteen · conditional reduction**

The [one-stage proof](separation.md) uses the reciprocal sum over all competing inputs. But any collision has to start with unusually close low moments. The following sufficient condition for a constant denominator can be tested on the input family before choosing the new shifts. It bounds a weighted average and allows exceptional inputs.

## 1. The test

Take the starting products of [the logarithm proof](logarithm.md#1-stopping-the-initial-construction-just-before-the-lift), with parameters $k,L$ and mass $S$. At every step above a sufficiently large absolute stopping threshold use $q,b,D,d,K,\eta$ from [the separation argument](separation.md#1-setting-and-one-stage-claim). Change only the scale budget to
$$
 T=L/\log k,\qquad w=T/K,\qquad M=e^w,\qquad M_j=M^{(1+32/q)^{j-1}} .
$$
Use $\mathcal N(P)$ consisting of the other representatives $Q$ such that
$$
 d_{\lfloor q/2\rfloor}(P,Q)\le (H(P)+H(Q))e^{-qw/4},
$$
with the [integer-aligned moment distance](separation.md#1-setting-and-one-stage-claim).

**Sufficient condition.** Along the construction, at every step require
$$
 \frac1S\sum_P\frac1{H(P)}
       \sum_{Q\in\mathcal N(P)}\frac1{d_k(P,Q)}
 \ \le\ \exp(-L+T/2). \tag{1}
$$
Choose the simultaneous intervals as before, retain unit outputs, and remove all paths colliding at normalized order $q$. Thin to the mass cap $e^U+1$ as before. Set $L'=L+2T$ and $k'=q$. If there are choices meeting (1) for every sufficiently large $U$, then $W(y)\ge y^\delta$ for all sufficiently large $y$ for some $\delta>0$. It suffices to impose (1) only at stages with $k$ larger than any chosen fixed threshold.

## 2. Why only these pairs occur

The stage bounds $K r+K^9=o(T)$ and $r=o(w)$ hold with $r=L/k^{3/2}$, $L\ge k^{60}$. For an exact collision of different paths, position recovery gives common shifts except for the first, with $|h|\le e^{r+O(K^5)}$ and zero terminal alignment. Apply [the earlier moment bound](../round15/matrix.md#3-the-earlier-moments) to the entire list with support $e^r$. It gives
$$
 |[P-z^hQ]_v|\le(H(P)+H(Q))
 e^{O(K^8)}\exp(vr+(q+1-v)(r-w)).
$$
For $v\le q/2$ the logarithm of the multiplier is at most $-qw/4$ for large $k$. The same input with $h\ne0$ is excluded by the first moment, and $P=Q,h=0$ would be the identical path. Thus every possible collision appears in the directed neighbor sum.

Use [the signed estimate](balance.md#5-approximate-agreement-and-large-input-differences) with $Z=0$, $X=2e^L$ and $R=\exp(r+O(K^5))$. For each possible pair and offset it gives
$$
 pw\ge T-L+\log d_k(P,Q)-o(T)
$$
for the number $p$ of marked positions. The [local counting argument](local.md#4-conditional-counting) from the separation proof bounds the mass lost for the pair, summing over offsets, by
$$
 H(P)^{-1}e^{L-T+o(T)}/d_k(P,Q).
$$
The error is uniform since $kw=o(T)$ and $K r+K^9=o(T)$. By (1) the total loss is at most $Se^{-T/2+o(T)}$, negligible compared with the sieve fraction $\exp(-O(K^8+K\log L))$. The degree and count updates hold since $d\log(6K M_D)\le2T$ and $q^{3/2}\log(6K M_D)=o(L)$.

## 3. Consequence and missing input

The costs now satisfy $L'/L=1+2/\log k$. By the summability in [the iteration](logarithm.md#2-iteration), the final log size is $O(U)$ while the mass remains $e^{U-o(U)}$. Finish by boundedly many single steps and the [last determinant projection](../round15/products.md#4-projecting-the-remaining-coefficients), enlarging the final log bound to a sufficiently large fixed multiple of $U$. Only the mass conclusion of that projection is needed, so no divergent ratio of log size to $U$ is required. Taking $U$ a small fixed multiple of $\log y$ proves the assertion and the [typical-row criterion](../round10/residues.md#result) applies.

The test (1) is open. Even one neighbor at distance one makes its inner sum large. Conversely a large number of neighbors at distances comparable to $e^L$ can be tolerated. The proof of [the unconditional bound](logarithm.md) controls the unrestricted reciprocal sum, which includes many pairs with no chance of colliding. Its upper bound is too large for (1).
