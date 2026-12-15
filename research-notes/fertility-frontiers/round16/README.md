# Recovering shifts across runs of equal counts

**Rudik Rompich · Round sixteen · research notes for review**

These are proposed proofs developed with Codex and three agents, with internal cross-checking. External review, priority, submission and publication remain separate questions. The formal and computational checks cover the limited statements listed below.

[Defant and Kravitz](https://arxiv.org/abs/1809.09158) introduced hare and tortoise on words. We write $H,T$ for the two preimage counts. The double-occurrence row $\mathcal J_m$ is the set of possible $T$ when $H=m$ and each letter occurs twice. Here the focus is on how many large values occur together.

## Main draft

Let $n(X)=\log^* X$ count the natural logarithms needed to reach at most one. Put
$$
 R(X)=(\log X)^2/\log\log X,\qquad \ell(X)=\log(2+n(X)).
$$
The [main proof](logarithm.md) gives the following proposed bound for each fixed $B>0$. Apart from $O_B(X/(\log X)^B)$ integers $m\le X$, the row contains at least
$$
 \exp\!\big(c_B R(X)/\ell(X)\big)
$$
distinct values each at least this large. In particular this holds on a density-one set of primes. The [previous denominator](../round15/subpower.md) was $\exp(A(1+\log\log(n(X)+3))^2)$ for $A>1/(2\log 2)$. The improvement is asymptotic. The new denominator still tends to infinity.

For the associated [inventory](../round14/growth.md), each distinct usable unit residue of the linear cut coefficient modulo count $H$ contributes $1/H$. We get $\log W(y)\gg\log y/\ell(y)$, even using only common-series labels of counts in $(y/2,y]$. A fixed positive power of $y$ would remove the remaining loss through the [typical-row criterion](../round10/residues.md#result).

## Why an equal-count run matters

The construction keeps a polynomial $P$ for each word with coinciding cut series, with $H=P(1)$. A normalized order-$k$ record keeps its Taylor coefficients at one through degree $k$, up to an integral power of $z$. A shift by $s$ and an ordinary lift replace $P$ by $z^2(z^sP-H)/(z-1)$. The aim is to retain many distinct records while reducing the number of coefficients needed to tell them apart.

When two paths collide, their counts can differ through much of the path and coincide throughout the final steps. The old argument paid separately for many possible locations of this final run. The new proof puts a quantitative bound on the total number of positions at which the signed difference is too small to recover a shift. This includes every zero. A long run is still possible for exceptionally close input pairs.

| Step | Where to review it |
|---|---|
| Fix the incoming difference and compare possible completions in each block, even when the later shifts vary. | [Local comparison](local.md) |
| Recover positions from approximate moment agreement. This is needed when passing to the next stage. | [Robust comparison](robust.md) |
| Bound each intermediate difference from earlier shifts in the high moments and later shifts in the low moments. This controls weak positions without choosing a critical suffix. | [Two-sided bound](balance.md), especially [the run constraint](balance.md#6-an-explicit-constraint-on-a-final-run-of-equality) |
| Discard paths with too little separation and sum the reciprocals of the remaining moment distances. | [One-stage estimate](separation.md) |
| Reduce $k$ to approximately $\sqrt k(\log k)^4$ at a cost approaching a factor two in log size after initialization. | [Iteration and prime rows](logarithm.md) |

## What would eliminate the loss?

[The schedule bound](barrier.md#1-the-schedule) shows that changing block lengths alone, while keeping the current minimum scale and gap requirements, cannot improve the order of $\ell(X)$. This is a limitation on the proof. It leaves two concrete open tests.

1. [Close input pairs](neighbors.md) asks for a weighted count restricted to competitors already close in the lower moments. An estimate on these pairs would allow summable scale costs.
2. [Common integer roots](barrier.md#2-a-test-that-would-bypass-both-charges) asks for a bound on pairs whose three count-difference polynomials vanish together. It avoids the position recovery requirements entirely.

The current argument uses specially chosen intervals of large shifts. The [fixed-alphabet random ordering problem](../round14/orders.md) remains open.

## Further results

* [Growth by order](growth.md) gives a fixed superlinear power at order $\lceil(\log^*Y)^\epsilon\rceil$ for each fixed $\epsilon>0$. [Restricted histories](orders.md) retain their full exponent $\alpha$ in distinct coprime records already at order $C\log Y$, improving the quadratic order in $\log Y$.
* [Third centered moments](skew.md) separate every two-step restricted history from all deeper ones starting at the empty prefix. The extension after a nonempty prefix applies when the longer parent count ratio is at least 400. Normalized order two, including two against three, remains unresolved.
* [Prime frequency](logarithm.md#4-consequences-at-fixed-coefficients) inherits the new loss. [Products of prime offsets](energy.md) give conditional sufficient tests for the limiting quarter. No such bound is proved for the actual offsets.
* [Mixed spectra](profile.md) give rational leading constants and, in particular, positive rational limiting densities for every uniform row of the reversed-maximum model. In this model only the largest letter changes from first to last maximum. The first-row densities at uniform multiplicities $2,3,4,5$ are $1,1/3,1/12,1/60$. These densities concern a different pair of rules from the ordinary hare and tortoise problem.

## Reproducing the checks

Run `bash verify.sh` here with Python 3.9 or newer. Use `bash verify.sh --lean` with Elan and Lean 4.29.0 to include the formal checks. The [runner](verify.sh) compares all seven scripts with stored outputs.

* [Local](local.txt) and [global](balance.txt) tests check signed Laurent identities, perturbed terminal terms, scale inequalities, and the determinant normalization. They include 46,086 two-sided moment identities.
* [Schedule and polynomial tests](barrier.txt) and [independent root tests](roots.txt) include examples with prescribed common roots. The schedule samples use floating point. The polynomial tests use exact arithmetic.
* [Skew](skew.txt) includes 2,247 fourth-moment bounds and 36,078 finite equal-count comparisons. [Prime offsets](energy.txt) checks the rational thresholds and finite character orthogonality. [Mixed spectra](profile.txt) checks substitutions, recovered collisions and uniform constructions.
* [Balance.lean](Balance.lean) proves five integer inequalities for the maximizing row, comparisons on either side of a cut, absorption and the rearranged gain. The [audit](verify-lean.sh) checks the axioms of all five. The Lean file does not formalize the analytic estimates, the interval construction, the sieve, or the main asymptotic theorem.
