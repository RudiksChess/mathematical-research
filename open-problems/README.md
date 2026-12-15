# Research questions

## Q1 · Joint fertility of uniform words

For a fixed k ≥ 2, which pairs of positive integers (a,b) occur as the hare and tortoise preimage counts of **the same** k-uniform word? A word is k-uniform if each letter that appears occurs exactly k times.

- **Starting point.** The [preprint](https://github.com/RudiksChess/stack-sorting-fertility) handles the two projections separately. Corollary 6 gives the coordinate axes by a written proof.
- **First case.** For k = 2, the [joint paper](https://doi.org/10.5281/zenodo.25224601) realizes every composite diagonal value. The [fourth review packet](../research-notes/fertility-frontiers/round4/) gives Lean certificates for primes 223, 233 and 283, a proposed exclusion of all smaller primes including 5, and a proposed density-one theorem. Does every sufficiently large prime occur?
- **Next test.** The [fifth review packet](../research-notes/fertility-frontiers/round5/) gives a Lean proof for the full progression $283+130j$. If [prime rows are finite](../research-notes/fertility-frontiers/round5/finite.md), what is the growth of their maximum and cardinality?

## Q2 · Shortest witnesses

Fix a map, multiplicity k ≥ 2 and fertility f. What is the minimum alphabet size for a nonempty k-uniform target attaining f? Section 5 of the preprint supplies an upper bound. The [new hare construction](../research-notes/fertility-frontiers/round5/RATE_HARE.md) proposes the bound $\exp(O_k((\log f)^{3/4}))$ at each fixed multiplicity. Can the length be logarithmic? The [finite enumeration](../experiments/) supplies small cases.

These are questions for this project. Their status in the wider literature needs a separate review.
