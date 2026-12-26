# Fixed-endpoint classification audit

25 December 2026 · Rudik Rompich · Working notes developed with OpenAI Codex and parallel agents

For a 3-uniform word on $K$ letters fix the numbers of preimages at capacities one and three to be $1$ and $h$. Among words with the same two complete cut records, how many **different** preimage counts at capacity two are possible? Write $A_h(K)$ for the maximum over the common records. The [classification](../../literature/middle-classification.md) predicts eventual emptiness for primes, and for composites either eventual middle count zero or growth with exponent $2c(h)-1$.

**Assessment.** No counterexample to the classification emerged. The proof remains a research draft. Both word-level obligations from the initial audit are now proved in Lean. This covers the classification in finite power form. The extensions below remain research drafts.

## What was challenged

| Risk | Evidence | Limits |
|---|---|---|
| A cut crosses a repeated maximum in a way the recurrence misses | [Forward enumeration](../../literature/endpoint_attack.txt) covered 174,221 rank words, including 1,773 nonzero crossing cases. A separate test used all 369,600 four-letter 3-uniform inputs per capacity. | All rank words of multiplicity at most three through length seven. At lengths eight and nine the alphabet has size at most four. |
| A gap with positive tortoise order breaks the construction | [Direct preimage tests](../../literature/priority_gap_check.py) checked 37 unmodified and two modified blocks. The modified linear coefficients were 18 and 21. | Small blocks, tested independently of the inverse recurrence. |
| Padding preserves only the first few coefficients | [Completion tests](../../literature/completion_attack.txt) compared both entire endpoint vectors for 143 words in 11 families through degree 188. These include $(16,1)$ and $(57,2)$, with zero and positive slack in the budget. | The interval tables recompute counts independently of the builder but share the mathematics of the inverse identities. The lists need not be maximizing. |
| Coincidences among the products remove a power of $K$ | [Formal counting proof](../../formalizations/modular-cuts/EndpointLower.lean) recovers the raw parameter and each pair using divisor ranks, then bounds the ranks uniformly. | Requires the block formula and membership of the outputs in one endpoint class. |

The [reproduction instructions](README.md#reproduction) run these checks. A finite test cannot establish eventual behavior or priority.

## The Lean result

[WordSpectrum.lean](../../formalizations/modular-cuts/WordSpectrum.lean) defines $A_h(K)$ using actual stack preimages, equality at **all** degrees and finite sets of distinct middle values. The intermediate theorem has two inputs, now supplied by the following proofs.

1. **Upper decomposition.** Every eligible word supplies an [upper trace](../../formalizations/modular-cuts/EndpointUpper.lean) and the normalized prefix data in [Supports](../../formalizations/modular-cuts/EndpointCount.lean), with a uniform local bound $L=L(h)>0$. The trace records local inequalities and the inheritance of orders. The [exact recurrence](../../formalizations/modular-cuts/WordMiddleExact.lean) includes the crossing contribution. Evaluating the middle record at $1/n$, multiplying by $n^{v_H}$ and dividing by $(1+1/n)^{3|w|}$ gives the [normalized weight](../../formalizations/modular-cuts/WordNormalize.lean). [WordOverall.upper](../../formalizations/modular-cuts/WordOverall.lean) supplies the trace when $K\ge2$ and $h<2K$.
2. **Realization.** In the zero case one needs an eligible word for each large $K$. In the positive case one needs a word whose class contains the [parametric family](../../formalizations/modular-cuts/EndpointLower.lean) with $k$ choices per odd parameter and $3K\le Rk$ for fixed $R$. [WordLower.all_local](../../formalizations/modular-cuts/WordLowerIndependent.lean) establishes the block, scheduling and completion identities used by [the family](../../formalizations/modular-cuts/WordLowerFamily.lean), including equality of the complete records. The family definition requires no injectivity or lower bound for the number of distinct outputs.

[WordSharp.prime_empty](../../formalizations/modular-cuts/WordSharp.lean) excludes primes for $h<2K+5$. For composite $h$ with $c(h)=0$, [WordLower.zero_eventually](../../formalizations/modular-cuts/WordLowerSpectrum.lean) gives $A_h(K)=1$ and middle count zero for every sufficiently large $K$. The same file gives the exact finite reduction and proves that the union over all alphabet sizes is infinite precisely when $\Omega(h)\ge2$ and $c(h)>0$ for $h>0$. The composite condition matters because the natural-number implementation of the optimizer also allows a positive value at three.

For composite $h$ with $c(h)>0$ put $n=3K$, $d=2c(h)-1$. [WordOverall.growth](../../formalizations/modular-cuts/WordOverall.lean) supplies $L>0$ and $K_0$ such that for every positive integer $s$ there exists a constant independent of $K$ and for all $K\ge K_0$
$$
 A_h(K)\le 81(2L)^{2\Omega(h)-2}n^d+1,\qquad
 n^{ds}\le C(h,L,R,s)\,A_h(K)^s n.
$$
Thus at fixed $s$ the lower exponent is $d-1/s$. Taking arbitrarily large fixed $s$ recovers the stated exponent. Equivalently, take logarithms and divide by $\log K$, take the lower limit with $s$ fixed, then let $s$ grow. The upper limit is at most $d$ by the first inequality. This last real-limit argument is in prose. See the [Lean index](../../formalizations/modular-cuts/README.md) for the proof dependencies.

## New findings and attribution

The [binomial envelope draft](../../literature/middle-envelope.md) predicts the order of the maximum of every middle coefficient at once. For fixed index $j$ with $2c(h)-1+j\ge0$, the order is $K^{2c(h)-1+j}$. This concerns coefficient size. The count of distinct values in the classification is a separate assertion. The draft also proposes reducing the search cutoff from $2p+3$ to $\lfloor(3p-5)/2\rfloor$. The original enumerator remains the specification. [WordSmallGap.quick_spec](../../formalizations/modular-cuts/WordSmallGap.lean) proves an equivalent test. Below ten the only retained pairs are $(3,0),(6,0)$. At ten the cutoff is three, and for $p\ge11$ it is $\lfloor(3p-23)/2\rfloor$. See the [envelope review](../../literature/envelope-review.md) for the separate all-degree tests.

The [reversed coefficient note](../../literature/middle-audit.md) includes a candidate refinement near the top degree and a counterexample to a smaller uniform constant. Both extensions need further scrutiny.

The [literature comparison](../../literature/middle-priority.md) identifies earlier results on the maps, their forward decomposition, and endpoint pairs. No equivalent classification was found in the sources inspected. The unavailable He preprint and incomplete citation indexing leave priority unresolved.
