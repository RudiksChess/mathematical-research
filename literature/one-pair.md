# One doubled label removes the permutation restriction

Research draft for Rudik Rompich, developed with OpenAI Codex. The argument uses the [quadratic permutation theorem](permutation-quadratic.md) and the construction for [all stack capacities](uniform.md). These are proof candidates pending independent review.

See [the linear refinement](linear-corollaries.md) for the stronger size bound.

## The diagonal theorem

Fix $m\ge2$. There is a constant $C_m$ such that for every $k\ge0$ and every length
$$
 n\ge C_m(k+1)^2
$$
each jet in $(\mathbb Z/m\mathbb Z)[u]/(u^{k+1})$ occurs **simultaneously and identically at all capacities** on a word of length $n$ with exactly one doubled label and $n-2$ singleton labels. The exact integer fertilities can all be positive. In fact the construction gives identical integer series across capacities.

Thus for even $m$, a single repeated letter suffices to remove the [parity restriction on permutations](permutation-jets.md). It is necessary for universality at each fixed length when $k\ge1$ and $m$ is even, by that same restriction. For odd $m$ permutations already suffice.

Write $z=(1-u)^{-1}$ and $L(F)=z(F-F(0))/u$. As in the capacity construction, a separated join multiplies series and adds weights $w=|W|+1$. A lift appends a fresh maximum, applies $L$ and adds one to the weight. Each operation preserves positivity. Permutations and an equal pair are diagonal as integer series, so the constructions here remain diagonal.

First take a jet $Q$ of constant one. Decompose it into its even and odd parts,
$$
 Q=E+uO,\qquad E,O\in(\mathbb Z/m\mathbb Z)[[u^2]],\quad E(0)=1,
$$
by extending unspecified coefficients by zero. Define
$$
 C=z^{-2}E,\qquad A=z^{-2}(1+u^2 O/E).
$$
Both have constant one. If $m$ is even, both reduce to series with only even powers modulo two, since $(1-u)^2\equiv1+u^2$. Therefore the quadratic permutation theorem supplies positive permutations of **any sufficiently large odd lengths** with jets $C,A$ through degrees $k,k+1$, respectively. The length requirements are $O_m((k+1)^2)$.

A pair has series $z^3$. Join it to the permutation for $A$, lift, and join to the permutation for $C$. This uses exactly one pair and gives
$$
 C\,L(z^3A)=C\,L\bigl(z(1+u^2O/E)\bigr)=Cz^2(1+uO/E)=Q.
$$
The total weight is the sum of the two even permutation weights plus four. Hence every sufficiently large even weight works.

For arbitrary $Q$ use the identities
$$
 L(1+u z^{-1}Q)=Q,\qquad L^2(1+u^2 z^{-2}Q)=Q.
$$
The first supplies odd weight and the second even weight. They cost at most two extra degrees of precision and two fresh singleton labels. This proves the theorem at every large length. Joining a second block with identity jet and fixed sufficiently large even weight similarly gives exactly two pairs if desired.

## Quadratic threshold for simultaneous prescription

For fixed $b\ge2$ and $m\ge2$ the [uniform theorem](uniform.md) holds at every alphabet size
$$
 N\ge C_{b,m}(k+1)^2.
$$
This includes simultaneous prescription of hare and tortoise jets on double-occurrence words. The argument here selects the sizes first, without using any large common period.

Use the notation of Sections 2–5 of the uniform theorem and set $K=3b-4$. The intermediate word $U$ contains one seed label of multiplicity $b$, $A$ singleton labels and $D$ further doubled labels. The seed label is counted separately even when $b=2$.

The construction of $U$ has a fixed number of scalar multiplications. Implement each shift $\delta$ by one lift and multiplication by $z^{-1}$. The normalization of $12^b$ takes one scalar multiplication and one shift. The induction of Section 3 through $r=b-1$ takes $b$ scalar multiplications and $b-1$ shifts. The final shift adds one more. Thus there are $b+1$ lifts and $s=2b+2$ diagonal blocks including the shift multipliers. Each scalar target is needed to degree at most
$$
 k+b-1+K(b-1)+b+1,
$$
by counting the lifts after the runs have been inverted. Each is therefore available at **any** weight at least $M=O_{b,m}((k+1)^2)$ with one doubled label, using the diagonal theorem.

Choose $D$ to be $s$ or $s+1$ so that
$$
 A=N-D-K-2,\qquad (b-1)A+(b-2)D+K\equiv1\pmod2.
$$
Increasing $D$ by one decreases the latter expression by one, so exactly one choice works. If $D=s+1$ include an extra diagonal identity block. The necessary total weight of the $D$ blocks is
$$
 W=A+2D-b-2=N+D-K-b-4.
$$
Indeed the seed has weight $b+2$, the $b+1$ lifts add $b+1$, and $w(U)=A+2D+b+1$. For large enough $C_{b,m}$ we have $A\ge3$ and $W\ge DM$. Assign the weights at least $M$ with sum $W$.

All sizes are now fixed, including the length
$$
 |C_{\rm end}|=(b-1)A+(b-2)D+K
$$
of the completing word of Section 5. Use its actual multiplier $z^{|C_{\rm end}|}$ when solving backwards for the target vector on $U$. The scalar targets then follow from Section 3. Realize them at the assigned weights and complete the word. The lists have the prescribed parity, and $A+D+K+2=N$. This proves the bound.

## Growing precision and fiber sizes

The same method quantifies the number of witnesses even when $k$ varies. Write $\mathcal F$ for the fiber of any target in the uniform theorem. Throughout the preceding range, increasing $C_{b,m}$ if needed,
$$
 bN\log N-O_{b,m}\bigl(N+(k+1)^2\log N\bigr)
 \ \le\ \log|\mathcal F|\ \le\ bN\log N+O_b(N).
$$
In particular $\log|\mathcal F|\sim bN\log N$ uniformly for $k=o(\sqrt N)$. At $k=O(\sqrt{N/\log N})$ the deficit from the logarithm of all uniform words is at most linear in $N$.

For the lower bound reserve an even weight $T$ equal to the largest even integer at most $W-DM$. Use $D$ scalar blocks at weights $M$ or $M+1$ totaling $W-T$, and a final tight permutation of weight $T$ joined to the provisional $U$. Predivide the required vector on $U$ by $z^T$ before constructing the scalar blocks. The preset sizes stay unchanged. Thus one may vary a tight permutation on $T-1=N-O_{b,m}((k+1)^2)$ singleton labels. Independently vary the $b-1$ tight permutations in the completion, each on $N-O_b(1)$ labels. Each uses a fixed label set and occupies a known segment, so all resulting words are distinct. The [balanced split bound](universal.md#6-quantitative-consequences) gives at least $q!/c^q$ tight permutations on $q$ odd labels for an absolute $c$. Summing logarithms gives the claimed estimate. The upper bound follows from counting all uniform words.

## Checks

The [script](one_pair.py) checks the exact jet identities, parity, the weight and list bookkeeping, and the reserved permutation allowance. It works with truncated series and sizes. It does not construct the permutations of the quadratic theorem. See [the transcript](one_pair.txt).

    python3 -EB one_pair.py | diff -u one_pair.txt -
