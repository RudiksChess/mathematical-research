# Linear thresholds for one pair and uniform words

Research draft for Rudik Rompich, developed by OpenAI Codex. These corollaries combine the [linear permutation theorem](permutation-linear.md), the [one-pair identity](one-pair.md), and the [capacity construction](uniform.md). Pending independent review.

**Results.** Fix the modulus $m\ge2$ and the number of copies $b\ge2$. Use the weak-cut jets through degree $k$ and capacities of [the uniform theorem](uniform.md). The following thresholds hold with constants independent of $k$.

* At every length $n\ge C_m(k+1)$, every single jet occurs on a word with precisely one doubled label and all other labels single. The entire integer series is identical at all capacities.
* At every alphabet size $N\ge C_{b,m}(k+1)$, every vector of $b$ jets occurs at capacities $1,\ldots,b$ on a word with exactly $b$ copies per label.

Both statements allow all exact integer fertilities to be positive. The linear order is best possible. For every word of length $l$ and every capacity the polynomial counting cuts into nonempty pieces is monic of degree $l-1$. Hence the zero weak jet is impossible for $k\ge l-1$, since passage between weak and nonempty coefficients is invertible at each precision. Universal realization therefore requires $n\ge k+2$ and $N\ge\lceil(k+2)/b\rceil$, respectively.

## One repeated label

Put $z=(1-u)^{-1}$ and $L(F)=z(F-F(0))/u$. Appending a fresh maximum applies $L$. A join concatenates two words across a forced boundary and appends a fresh maximum. It multiplies their series and adds weights $w=|W|+1$. A pair has series $z^3$ and weight three. These rules hold at every capacity and preserve positivity.

For a target $Q$ with constant one, write $Q=E+uO$ by separating even and odd powers, so that $E,O$ are series in $u^2$. The two units
$$
 C=z^{-2}E,\qquad A=z^{-2}(1+u^2O/E)
$$
have only even powers modulo two when $m$ is even. The linear permutation theorem supplies odd-length permutations for $C$ through degree $k$ and $A$ through degree $k+1$ at any odd lengths above $O_m(k+1)$. Join the pair to $A$, lift, then join to $C$. This gives
$$
 C L(z^3 A)=C L\bigl(z(1+u^2 O/E)\bigr)=C z^2(1+uO/E)=Q.
$$
The weight is the sum of the two permutation weights plus four. We can therefore prescribe every sufficiently large even weight with a linear threshold. For general $Q$ use
$$
 L(1+u z^{-1}Q)=Q,\qquad L^2(1+u^2 z^{-2}Q)=Q
$$
for odd and even final weight, respectively. At most two additional coefficients are needed. All ingredients are diagonal across capacities over the integers and all joins can use disjoint alphabets.

## Every multiplicity and capacity

Here are the size details for applying Sections 2–5 of the uniform construction without a common period. Set
$$
 K=3b-4,\qquad s=2b+2,\qquad
 k'=k+(K+1)(b-1)+b+1.
$$
In the intermediate word $U$, write $A$ for the number of singleton labels and $D$ for the number of doubled labels besides the distinguished seed label of multiplicity $b$. Fix $D\in\{s,s+1\}$ so
$$
 A=N-D-K-2,\qquad c=(b-1)A+(b-2)D+K\quad\text{is odd}.
$$
Increasing $D$ by one decreases $c$ by one. These sizes determine the completion factor $z^c$ before any jet is chosen. Inverting the final run and the preceding $K$ runs as in the uniform construction requires the desired vector on $U$ through degree at most $k+(K+1)(b-1)$.

To recall the scalar count, the seed $12^b$ has weight $b+2$. Its normalization uses one scalar and a shift $\delta F=(F-F(0))/u$. The shifted seed vector and its first $b-1$ shifts form a basis because the first channel and successive channel differences have degrees $0,\ldots,b-1$ with unit leading coefficients. For a linear combination through basis index $r$ whose top scalar has constant one, divide the lower scalars by the top one. Multiply these quotients by $u$, add one to the coefficient at index $r-1$, realize the resulting combination, shift once, then multiply by the original top scalar. This induction uses $b$ scalars and $b-1$ shifts at $r=b-1$. To obtain any desired vector, first realize its product by $u$ plus the constant vector of the last basis element, then shift once more. Implement each shift by a lift and multiplication by $z^{-1}$. Thus $s$ diagonal blocks and $b+1$ lifts suffice, with scalar precision at most $k'$. If $D=s+1$ also include an identity block.

By the first result each of the $D$ scalar blocks is available at any weight at least $M=O_{b,m}(k+1)$ using just one pair. The total weight needed from these blocks is
$$
 W=(A+2D+b+1)-(b+2)-(b+1)=N+D-K-b-4.
$$
For $N\ge C_{b,m}(k+1)$ we can ensure $A\ge3$ and $W\ge DM$. Assign these weights, realize the scalar blocks, and use the uniform completion with its $K$ high labels, its odd completing word of length $c$, and its final fresh label. The alphabet size is $A+D+K+2=N$ exactly.

## Number of witnesses

For each vector let $\mathcal F$ denote its fiber on the prescribed uniform alphabet. Increasing the threshold constant if necessary,
$$
 bN\log N-O_{b,m}\bigl(N+(k+1)\log N\bigr)
 \ \le\ \log|\mathcal F|\ \le\ bN\log N+O_b(N).
$$
Indeed reserve the largest even $T\le W-DM$ for a separate tight permutation of weight $T$ in $U$. Divide the required intermediate vector by $z^T$ before constructing the scalars. The $D$ block weights can now be $M$ or $M+1$ totaling $W-T$. The reserved permutation has $T-1=N-O_{b,m}(k+1)$ labels. The other $b-1$ tight permutations in the completion each have $N-O_b(1)$ labels. Their label sets and positions can be fixed, and each permits at least $l!/C^l$ choices on its $l$ labels by the [balanced split count](universal.md#6-quantitative-consequences). The choices are independent and recoverable from the final word. The upper bound follows by counting all uniform words.

Consequently $\log|\mathcal F|\sim bN\log N$ uniformly for $k=o(N)$. For $k=O(N/\log N)$ the logarithmic deficit compared with all uniform words is at most linear in $N$.
