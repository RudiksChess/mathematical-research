# Fixed-endpoint classification audit

25 December 2026 · Rudik Rompich · Working notes developed with OpenAI Codex and parallel agents

For a 3-uniform word on $K$ letters fix the numbers of preimages at capacities one and three to be $1$ and $h$. Among words with the same two complete cut records, how many **different** preimage counts at capacity two are possible? Write $A_h(K)$ for the maximum over the common records. The [classification](../../literature/middle-classification.md) predicts eventual emptiness for primes, and for composites either eventual middle count zero or growth with exponent $2c(h)-1$.

**Assessment.** No counterexample to the classification emerged. The proof remains a research draft. The finite optimization and the numerical implications of the proposed word decompositions now have Lean proofs. Two combinatorial arguments are still required to turn those implications into an unconditional formal classification.

## What was challenged

| Risk | Evidence | Limits |
|---|---|---|
| A cut crosses a repeated maximum in a way the recurrence misses | [Forward enumeration](../../literature/endpoint_attack.txt) covered 174,221 rank words, including 1,773 nonzero crossing cases. A separate test used all 369,600 four-letter 3-uniform inputs per capacity. | All rank words of multiplicity at most three through length seven. At lengths eight and nine the alphabet has size at most four. |
| A gap with positive tortoise order breaks the construction | [Direct preimage tests](../../literature/priority_gap_check.py) checked 37 unmodified and two modified blocks. The modified linear coefficients were 18 and 21. | Small blocks, tested independently of the inverse recurrence. |
| Padding preserves only the first few coefficients | [Completion tests](../../literature/completion_attack.txt) compared both entire endpoint vectors for 143 words in 11 families through degree 188. These include $(16,1)$ and $(57,2)$, with zero and positive slack in the budget. | The interval tables recompute counts independently of the builder but share the mathematics of the inverse identities. The lists need not be maximizing. |
| Coincidences among the products remove a power of $K$ | [Formal counting proof](../../formalizations/modular-cuts/EndpointLower.lean) recovers the raw parameter and each pair using divisor ranks, then bounds the ranks uniformly. | Requires the block formula and membership of the outputs in one endpoint class. |

The [reproduction instructions](README.md#reproduction) run these checks. A finite test cannot establish eventual behavior or priority.

## The Lean result

[WordSpectrum.lean](../../formalizations/modular-cuts/WordSpectrum.lean) defines $A_h(K)$ using actual stack preimages, equality at **all** degrees and finite sets of distinct middle values. Its main implications use the following inputs.

1. **Upper decomposition.** Every eligible word supplies an [upper trace](../../formalizations/modular-cuts/EndpointUpper.lean) and the normalized prefix data in [Supports](../../formalizations/modular-cuts/EndpointCount.lean), with a uniform local bound $L=L(h)>0$. The trace records local inequalities and the inheritance of orders. Proving this for arbitrary words requires the inverse slot identities, the forced and crossing splits, and bounds for short pieces.
2. **Realization.** In the zero case one needs an eligible word for each large $K$. In the positive case one needs a word whose class contains the [parametric family](../../formalizations/modular-cuts/EndpointLower.lean) with $k$ choices per odd parameter and $3K\le Rk$ for fixed $R$. Proving this requires constructing the blocks, realizing the schedule, balancing the letters and proving both endpoint identities. The family definition requires no injectivity or lower bound for the number of distinct outputs.

Given the upper input, the prime case has no words. In the zero case, given nonemptiness, $A_h(K)=1$ and all middle values vanish once $3K$ exceeds the explicit bound. For $c(h)>0$ put $n=3K$, $d=2c(h)-1$. For each positive integer $s$ the formal result with both inputs yields
$$
 A_h(K)\le 81(2L)^{2\Omega(h)-2}n^d+1,\qquad
 n^{ds}\le C(h,L,R,s)\,A_h(K)^s n.
$$
Thus at fixed $s$ the lower exponent is $d-1/s$. Taking arbitrarily large fixed $s$ recovers the stated exponent. This last asymptotic interpretation is in prose. The [Lean index](../../formalizations/modular-cuts/README.md) distinguishes the unconditional lemmas from the remaining hypotheses.

## New findings and attribution

The [binomial envelope draft](../../literature/middle-envelope.md) predicts the order of the maximum of every middle coefficient at once. For fixed index $j$ with $2c(h)-1+j\ge0$, the order is $K^{2c(h)-1+j}$. This concerns coefficient size. The count of distinct values in the classification is a separate assertion. The draft also proposes reducing the search cutoff from $2p+3$ to $\lfloor(3p-5)/2\rfloor$. The certified enumerator retains the original cutoff.

The [reversed coefficient note](../../literature/middle-audit.md) includes a candidate refinement near the top degree and a counterexample to a smaller uniform constant. Both extensions need further scrutiny.

The [literature comparison](../../literature/middle-priority.md) identifies earlier results on the maps, their forward decomposition, and endpoint pairs. No equivalent classification was found in the sources inspected. The unavailable He preprint and incomplete citation indexing leave priority unresolved.
