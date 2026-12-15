# From cut polynomials to prime rows

Round ten of the joint fertility research notes for Rudik Rompich. Prepared with Codex and three parallel agents. The arguments below are proposed proofs for review. Only the specified finite construction has been checked in Lean.

Fix a double-occurrence target, with hare and tortoise preimage counts $H,T$. At $H=p$ prime let $\mathcal J_p$ be the set of all possible $T$ and $M(p)=\max\mathcal J_p$. Normalize the logarithms of both statistics by $R(p)=(\log p)^2/\log\log p$.

**Both main problems remain open.** The [previous round](../round9/README.md) gives the proposed limsup interval $[221/900,1/4]$, using [Chen, Gupta and Li v2](https://arxiv.org/abs/2507.08296v2) at the lower end. The typical lower bound still loses a factor $\exp(O(\log^*p))$. This round gives a way to separate two obstacles.

## 1. Removing the loss on typical rows

A word of multiplicity at most two has a weak hare cut series $H+Du+Eu^2+\cdots$. Here $D$ sums the products of hare counts over all two-piece cuts, including empty pieces. The useful local data are the count $H=b$ and the residue of $D$ modulo $b$, with $\gcd(b,D)=1$.

* [A growth criterion](residues.md) reduces a constant-times-$R$ lower bound on almost all prime rows to finding a fixed power of growth in the sum of $1/b$ over distinct local records. Even and composite counts are allowed. The converse applies to constructions with many independently variable factors of polylogarithmic size.
* [Decoding full polynomials](polynomials.md) gives at least order $y^{7/5}$ **distinct cut series** with $H\le y$ from words of length $O(\log y)$. The proof reads the steps backwards using roots of unity. Two different histories already agree at $(H,D\bmod H)=(27677,11341)$. The missing estimate is how often this happens and how many records survive the coprimality restriction.
* [Finite data](residues.txt) give 970,671 distinct unit records through $H=16384$ in a restricted family. These are lower counts for the word problem. Neither the count nor the fitted behavior of a short range proves a power law.

## 2. The quarter and its frequency

* [An equivalence for abundant near equality](abundance.md) characterizes attainment within vanishing error on $X^{1-o(1)}$ primes in $[X,2X]$. It is equivalent to exponent one for a weighted local count restricted to prime hare counts and available final maxima. Both the subsequence and all-scale versions are proved. This is stronger than the limsup problem. Such a prime set may still have density zero.
* [Three analytic tests](analytic.md) target the limsup alone. For instance, realizable local probability distributions with every nonprincipal multiplicative character average at most $a^{-6/65}$ in magnitude on a sufficiently large pool of primes $a$ would suffice. We have no construction satisfying that hypothesis.
* [An upper bound for restricted trees](entropy.md) shows that near equality witnessed with at most $0.001\log p$ nonconstant doubled-maximum nodes in the designated seeds occurs on at most $X^{0.98+0.007\log 10+o(1)}$ primes. This allows arbitrary tree depth. It leaves both more complicated trees and sparse exceptional sequences open.

## 3. Formal verification

[Transfer.lean](Transfer.lean) proves that assigned local words, repair data, a congruence and a budget suffice to realize both counts on the **same** double-occurrence word. The [guide](lean.md) specifies the extra padding in this version and the boundary of verification. The inverse theorem, prime estimates, and polynomial counts remain written proofs.

## Next problem

For the family in [the decoding proof](polynomials.md), let $N$ count series of hare count at most $y$ surviving the coprimality test, and let $n_i$ be their multiplicities after projection to the local data. Prove
$$
 \sum_i n_i^2 \le N^2/y^{1+\delta}
$$
for some fixed $\delta>0$ and all sufficiently large $y$, with $N>0$. Cauchy then gives $y^{1+\delta}$ distinct records and the growth criterion removes the iterated-logarithm loss. A separate objective for the quarter is to control character sums over the records at prime $H$. Either approach needs information about the projection.

## Reproduction

Run `bash verify.sh` from this directory with Python 3.9 or newer to compare the four finite checks to the saved outputs. Use `bash verify.sh --lean` to include the clean Lean build and 13 axiom audits, with the two local Git dependencies described in [the guide](lean.md). The [polynomial certificate](polynomials.txt) and [entropy certificate](entropy.txt) use directed rational bounds. The [analytic checks](analytic.txt) sample the formulas on a rational mesh and do not replace the continuous estimates.

## Extended collision experiment

The [follow-up note](testable.md) isolates two conjectures in a smaller family. The [interactive plot](growth.html) and [data](growth.csv) cover cutoffs through 131,072. Open the HTML locally. Run `bash verify-growth.sh` with Clang and Python 3 to reproduce the path enumeration and rational bound.
