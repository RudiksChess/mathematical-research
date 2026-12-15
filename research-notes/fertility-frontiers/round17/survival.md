# Controlling prime orders with a large initial shift

**Rudik Rompich · proof draft for review**

This adapts the [prime-order argument for side factors](../round11/survival.md) to the regularity assumptions in the [separation lemma](separation.md). Two changes matter. The seed degree is now proportional to the entire length. Also, the random letters must respect local restrictions while leaving randomness at every step where a prime could acquire a high order.

## 1. A distribution on fixed length blocks

Use the notation of the separation lemma. Let $p$ be a fixed finite law on letters $(s,d,R)$ with the following properties.

* Its mean shift is greater than three. Conditional on each occurring pair $(d,R)$, the shift has at least two atoms and mean greater than three.
* For every prime $p'$ the mean of $e_{p'}(R)=\operatorname{ord}_{z=1}(R\bmod p')$ is strictly below one. For $B_l$ this order is $p'^{\nu_{p'}(l)}-1$ by factoring $z^l-1$ in that characteristic. Orders add in products, and all primes above 24 have order zero.

Include all feedback and reserved shifts below in the available alphabet. This enlargement by finitely many legal letters does not change $p$. For any required tolerance $\eta>0$ we construct independent blocks of fixed length $b$ with the following properties for all sufficiently large $b$.

1. Every concatenation satisfies (2) of the separation lemma, with $C=O(b)$, and the drift inequality
$$
 \sum_{i\in I}(1-e_{p'}(R_i))\ge \gamma |I|-C'
 \tag{1}
$$
for every interval and prime, for some $0<\gamma<1$ and $C'=O(b)$.
2. The entropy of a block divided by $b$ can be made as close from below to $\mathcal H(p)$ as desired.
3. Given the entire list of pairs $(d,R)$, each individual shift, conditionally on all earlier shifts, has largest atom at most a fixed $\rho<1$. The sum in any future interval of length $h$ has conditional largest atom $O_b(h^{-1/2})$ given everything before the interval.

Indeed prescribe the numbers of each pair up to rounding with total $b$, then take a uniform permutation. Given these pairs, draw shifts in order according to their conditional laws, until the cumulative deviation from the sum of the conditional means exceeds $\eta b/4$ in absolute value. After this first crossing, use feedback for the remaining positions of the block except the last. If the running deviation is nonnegative, choose uniformly between $\lfloor\mu\rfloor-1,\lfloor\mu\rfloor$ for the current conditional mean $\mu$. Otherwise choose uniformly between $\lceil\mu\rceil,\lceil\mu\rceil+1$. Include these shifts in the alphabet at the outset. Reserve the last position of every block for an independent fair choice between 2 and 3. All fallback shifts are at least two. The feedback gives final absolute deviation at most $\eta b/4+O(1)$, including overshoot and the last choice. Rounding the pair totals costs $O(1)$ per block. Full blocks therefore give the required bounds and two partial blocks cost $O(b)$. The order drift depends just on the pairs.

The probability of ever switching before the last position tends to zero with $b$, by the maximal inequality for the centered independent draws of the original conditional laws, with total variance $O(b)$. Thus the chain rule for entropy gives the original conditional entropy per position up to $o(1)$, and the random permutation supplies the pair entropy up to $o(1)$ by Stirling. Given the pairs, the reserved coins are independent of all the other draws since feedback resets between blocks. The number in a long interval is at least $h/b-1$, proving the sum estimate by the central binomial bound. Independent ordinary letters of shifts 0 and 2 with equal probabilities appended to these blocks preserve (1) and both bounds in property 3, also on intervals crossing the junction.

## 2. The initial shift

Let $n$ tend to infinity through multiples of $b$, put $k_0=\lceil n^{1/4}\rceil$, and choose $a\sim cn$ divisible by the smallest power of two at least $4k_0$. Starting at $B_2$ apply an ordinary lift of shift $a-2$, giving
$$
 P_0=z^2\frac{z^a(1+z)-2}{z-1}.
$$
Then run $n$ regular letters and $\lfloor\epsilon n\rfloor$ independent ordinary small letters as above. Let $v_t$ denote the order of $P_t$ at $z=1$ modulo any prime $p'$. Each polynomial is monic. The following fact handles the early times for which a length bound on the starting degree is unavailable.

**Rational approximation.** Suppose $R\in\mathbb F_{p'}(z)$ of numerator and denominator degrees at most $D$ agrees with $z^a$ to order $K>4D+2$ at one, with $a$ any integer. Then $R$ is a monomial $z^h$.

Indeed $zR'-aR$ vanishes to order at least $K-1$, and after clearing the squared denominator its numerator has degree at most $2D$. Hence it is identically zero. Put $h=\operatorname{ord}_0 R$, so $h\equiv a\bmod p'$ by the leading term. Every zero and pole away from zero and infinity has order divisible by $p'$ by the logarithmic derivative. Factoring the numerator and denominator thus gives $R=z^h S^{p'}$ with $S$ of degrees at most $\lfloor D/p'\rfloor$ after stripping the powers of $z$. The new approximation to $z^{(a-h)/p'}$ has order at least $\lceil K/p'\rceil$. After $j$ descents the order is at least $\lceil K/(p')^j\rceil$, the degree is at most $D_j=\lfloor D/(p')^j\rfloor$. Whenever $D_j\ge1$ this is greater than $4D_j$, hence greater than $2D_j+1$. At degree zero the constant is one by evaluation.

Let $D_0$ bound $\deg M_i$ over all letters, and $C_0=1000(D_0+5)$. For large $k\le k_0$, no $t\le\lfloor k/C_0\rfloor$ has $v_t\ge k$. To prove this write $a_0=(z-1)/z^2$ and $h_i=R_i(1)P_{i-1}(1)$. Reversal from time $t$ to $l$ gives
$$
 P_l=\sum_{i=l+1}^t\frac{h_i a_0^{i-l-1}}{\prod_{j=l+1}^i M_j}
       +\frac{a_0^{t-l}P_t}{\prod_{j=l+1}^t M_j}. \tag{2}
$$
At $l=0$ let $S$ be the sum. It has numerator and denominator degrees at most $(D_0+3)t$ and is bounded at infinity. The remainder has order at least $k-D_0t$. Thus $z^a(1+z)$ agrees with $2+a_0 S$ to order at least $k-D_0t+1$. In odd characteristic divide by $1+z$ and apply the monomial conclusion with $D=(D_0+3)t+4$. This would make $2+a_0 S=(1+z)z^h$, impossible since the left side tends to two at infinity. In characteristic two, $z^a$ agrees with one through the required orders by the chosen divisibility. Hence $1+z$ agrees with $a_0 S$ to order greater than the degree after clearing denominators, forcing equality, again impossible at infinity. This includes $t=0$.

## 3. All later orders

Condition on the list of modes and side factors. Call a step active for the prime if $h_i$ is nonzero modulo it. This is known before the shift. At every inactive step $v_i=v_{i-1}+e_{p'}(R_i)-1$, so the next active index is predictable given the current state and the fixed list. We give the details to specify where conditional randomness enters.

For any target $k$ used below put $J=\lfloor k/C_0\rfloor$. At a fixed prefix through $l$, if $t-l\le2J$ and $v_t\ge k$, the sum in (2) is unique as a rational function even with $t$ unspecified. Its degrees are at most $2J(D_0+3)$ and the remainder vanishes to order at least $k-2JD_0$. Cross multiplication proves uniqueness. The degree at infinity of its first nonzero summand is
$$
 -(i-l-1)-\sum_{j=l+1}^i(s_j+d_j+\deg R_j),
$$
and all subsequent degrees are strictly smaller. Thus the sum of shifts through the first active step is forced. Subtracting the revealed terms and restarting, a prescribed window containing at least $B$ active steps and ending with high order has probability at most $\rho^B$ for this prime. Each next required shift is determined before it is drawn.

In a window of length $J$ the candidate primes come from a set of size $O(n)$ measurable before the window. Multiply (2) by
$$
 Q=z^{(D_0+2)J}\prod_{i=l+1}^{l+J}(z^2-z+1)^{d_i}R_i .
$$
It clears the denominators, the sum becomes polynomial of degree below $k/2$, and the cleared remainder has order at least $k$. Thus the prime divides the coefficient of $(z-1)^{\lfloor k/2\rfloor}$ in $QP_l$. This integer is positive, since $\deg P_l\ge a$ and every factor has positive coefficients throughout its range after translation by one. Its size is $\exp(O(n))$ by the degree and count bounds. These follow by evaluating at any fixed $0<u<1$ and bounding each step by its weight.

Put $B=\lceil\log^2 n\rceil$ and for $0\le j<40$ take
$$
 J_j=\lfloor k_j/C_0\rfloor,\qquad H_j=\lfloor J_j/(2B)\rfloor,
 \qquad k_{j+1}=\lfloor\gamma H_j/2\rfloor .
$$
All scales are $n^{1/4-o(1)}$. For every active step $t$ with $v_t\ge k_j$, the last $J_j$ steps exist by Section 2. The probability of any such window containing at least $B$ active steps is $O(n^2\rho^B)=o(1)$ by the candidate bound and a union bound over levels and endpoints. Otherwise some active step $g$ in the window follows at least $H_j$ consecutive inactive steps there. Choose $i$ as the last active step before $g$, allowing the intervening inactive run to start before the window. Such an $i$ exists since $v_0$ is bounded by Section 2 (apply it at a fixed sufficiently large $k$), and (1) forbids an initial run that long. Also $v_i\ge\gamma H_j-C'\ge k_{j+1}$ by (1), and $t$ ranks among the next $B$ active steps after $i$.

To count chains forwards, fix a starting index at level 40 and one of the $O(n)$ primes from its candidate list. Given the history through a link's first endpoint $i$, the next active step $g$ is known. If the run is sufficiently long, expose through $l=g-H_j-1$. The possible terminal time $t$ is within $2J_j$ of $l$. The forced sum through $g$ thus gives conditional probability $O_b(H_j^{-1/2})$ by property 3, including the case of several possible endpoints. For any specified rank the endpoint is a stopping time, so iterating the conditional bounds and summing over ranks costs at most
$$
 O(n^2) B^{40}\prod_{j=0}^{39} O_b(H_j^{-1/2})
 = n^{-3+o(1)} .
$$
No conditioning on future failures is used. Hence with probability $1-o(1)$ there is no active step with order at least $k_0$ at any prime. An inactive run adds at most $C'$ by (1). The terminal orders are therefore at most $2k_0$ simultaneously.

The [elementary restoration lemma](../round11/sieve.md#4-restoration-lemma) now gives $2k_0$ ordinary steps with shifts in $[M,2M]$, $M=\lceil\exp(1000\log^2 n)\rceil$, making the count coprime to the linear term. Its proof works unchanged with twice the length, since $k_0\log M=o(n)$, the initial degree and log count are $O(n)$ and the variance is positive. The number of lists of such shifts, the count overhead and the final degree are all $\exp(o(n))$.
