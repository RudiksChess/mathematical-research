# Several offsets at one prime, and a ceiling for the same construction

**Research draft for Rudik Rompich · prepared with OpenAI Codex**

The [two-seed sample](tree.md) gave only one hit per occupied prime. Here is a family with repeated hits above the proposed five-sixths threshold, together with a reason to stop enlarging the experiment in this exact grammar.

## The experiment

Use the [cut polynomial conventions](letters.md). Start at any $B_i$ with $2\le i\le8$. At an internal node form $P$ from one child or the product of two children. Use
$$
 \mathcal L(z^s A^a P),\qquad
 (s,a)\in\{(0,0),(1,1)\}\cup\{2,3,4,5\}\times\{0,1\}.
$$
Here the last Cartesian product applies only to the four larger shifts. Use a separated join on descending alphabets before lifting two children. It multiplies their records, uses a fresh maximum and preserves positivity for both maps. Children are unordered, with repetitions allowed. Even when the words differ, swapping children has no effect on the cut record.

For $X$ in the table, [mixed.py](mixed.py) enumerates these constructions of count $h\le X/4$. Every unary parent has count at least twice its child's. A binary parent has count at least four times the product. Thus processing by increasing count and pairing the current child with each previous child and itself visits every combination once. The program emits large parents early when they can have no descendants within the budget. The first count includes all histories, even if different histories give the same polynomial.

Keep at least two binary nodes anywhere in the tree. Write the first three weak coefficients as $(h,d,e)$. Allow a final tight shift $r=0$ or $r\ge2$. A trial requires $X<p=d+rh\le2X$, $h^6>p^5$ and $(h,d)=1$ before primality testing. Deduplicate by $(h,K,d\bmod h,p)$ with $K=2he-d(d+h)$. The same tuple forces the same offset at a prime by $2hE\equiv K\bmod p$. Test primality by sieving the full interval. Drop zero offsets.

| $X$ | Histories | At least two forks | Trials | Keys $(h,K)$ | Reduced trials | Distinct prime–offset pairs | Occupied primes | Largest offset set |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 65,536 | 333,875 | 79,864 | 2,439 | 2,429 | 2,431 | 389 | 372 | 2 |
| 131,072 | 899,098 | 278,455 | 24,549 | 23,610 | 24,463 | 3,859 | 3,168 | 5 |
| 262,144 | 2,425,085 | 926,588 | 159,385 | 139,486 | 158,745 | 22,675 | 13,652 | 7 |

After reduction the second moment over prime–offset pairs equals the hit count in each interval. At the largest scale 6,214 primes have at least two distinct offsets, including five with seven. In particular the direct inverse recursion verifies
$$
 \{42717,60849,79660,131724,205598,266683,283316\}\subseteq S_{345329}.
$$
It checks the shortest-index maximizing prime in each interval, one word per offset. The [transcript](mixed.txt) gives the prefix counts and lengths. No test excludes other witnesses of lower count for these offsets. The three scales cover a rapidly changing admissible range for $p/h$, so a fitted exponent would be misleading.

## A rigorous stopping rule for this family

**Claim.** Even with arbitrarily many levels, no limit on the number of forks, all admissible final shifts and no experimental cutoff $X/4$, this grammar contributes $O(y^{22/25})$ to $U(y)$.

For a polynomial $P$ put $g=P'(1)/P(1)$. Means add under products. Leaves have means $r_i=(i+3)/2\ge5/2$. For an ordinary lift on $f=z^sP$ the mean of the output is the weighted mean of $(j+3)/2$ with weights $j[z^j]f$. Size bias increases the mean by the variance divided by the original mean. A corrected lift only moves one term per monomial up by one degree, with unchanged count. Hence every internal mean is at least $\lambda=11/4$. Its count is $(s+g(P))P(1)$, at least five.

Weight each tree by $h^{-\sigma}$ for $\sigma=47/25$, and put
$$
 W(t)=t^{-\sigma}+(t+1)^{-\sigma}+2\sum_{s=2}^5(t+s)^{-\sigma},\qquad w_i=i^{-\sigma}.
$$
If the total weight of internal trees through depth $m$ is $x$, their sum of squared weights is at most $5^{-\sigma}x$. The total weight through depth $m+1$ is bounded by $a x^2+b x+c$ where
$$
\begin{aligned}
 a&=W(2\lambda)/2,\\
 b&=W(\lambda)+5^{-\sigma}a+\sum_i w_i W(\lambda+r_i),\\
 c&=\sum_i w_i\left(W(r_i)+\sum_{j\ge i}w_j W(r_i+r_j)\right).
\end{aligned}
$$
Both indices range from 2 to 8. Two internal children contribute half the ordered sum plus half its diagonal. One internal child either stands alone or is paired with a leaf. The last line counts parents with leaves only. The [integer certificate](mixed_bound.py) gives $4a+2b+c<1.99$. Starting at zero, induction bounds the total internal weight by two. This step does not assume the unrestricted tree inventory in the five-sixths argument.

On a prime interval $(X,2X]$ each tree contributes at most $O(1/h)$ by counting integers in its progression, since $p\ge2h$. The sum is $O(X^{\sigma-1})$ by the finite total weight, including the seven leaves. Summing geometrically proves the claim. Even allowing an arbitrary finite multiset of such trees to be joined before the final shift leaves the same power bound. Indeed the multiset inventory has weight $\prod_T(1-h_T^{-\sigma})^{-1}<\infty$ since every factor uses $h_T\ge2$ and the sum of the individual weights converges.

The next family should first survive a weight test near $\sigma=2$. A natural change is to allow the extra corrections of [the larger alphabet](letters.md) with growing side branches. Divergence alone would give no lower bound on distinct records. Test normalized keys before spending time on prime placement.
