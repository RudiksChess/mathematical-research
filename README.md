# Mathematical research · Rudik Rompich

[Portfolio](https://research.rudiks.com/) · [ORCID iD](https://orcid.org/0009-0000-0506-5493) · [Academic contact](mailto:rom19857@uvg.edu.gt) · [Preprints](publications/) · [Proof index](formalizations/) · [Research questions](open-problems/)

I work on combinatorics, mathematical logic and verified algorithms. This repository collects my research notes, computational experiments and links to formal proofs. The [verification guide](publications/verification.md) connects each manuscript to its Lean proofs, computational checks and remaining written arguments.

## Preprints

- [Simultaneous preimage counts for stack sorting with bounded repetition](https://research.rudiks.com/papers/simultaneous-preimage-counts/) · [Zenodo](https://doi.org/10.5281/zenodo.25645597) · [Manuscript and checks](research-notes/simultaneous/) · [Lean 4](formalizations/modular-cuts/). How much do the first and last stack capacities tell us about the middle one? With three copies of each letter, endpoint counts 1 and 9 allow every middle count from 9 onward. A finite test classifies the unbounded cases.
- [Sharp thresholds for a product and a Laurent sum modulo m](publications/branch/) · [Zenodo](https://doi.org/10.5281/zenodo.25434745) · [Lean 4](formalizations/branch/). How many units can prescribe both a product and a Laurent sum? The sharp length falls from eleven to eight and then to seven as the correction budget grows. One correction count must work across all prime powers.
- [The sharp quarter for prime rows of joint stack-sorting fertility](research-notes/fertility-frontiers/quarter/) · [Zenodo](https://doi.org/10.5281/zenodo.25266600). How large can a prime row be? For both the number of distinct tortoise counts and the largest such count, the normalized logarithm has upper limit 1/4 over the primes.
- [Prime and composite rows in the joint stack-sorting spectrum](publications/prime-rows/) · [Zenodo](https://doi.org/10.5281/zenodo.25266561). Fix a hare count of at least two. The set of tortoise counts on the same double-occurrence targets is finite exactly when the hare count is prime. Every composite row contains all sufficiently large counts.
- [Joint stack-sorting fertilities of double-occurrence words](https://research.rudiks.com/papers/joint-fertility/) · [Zenodo](https://doi.org/10.5281/zenodo.25224601) · [Lean 4](https://github.com/RudiksChess/joint-fertility). A single word realizes any prescribed positive pair of counts scaled by four. This factor is optimal, and the set of attainable pairs has density one.
- [Stack-sorting fertilities of uniform words](https://research.rudiks.com/papers/stack-sorting-fertility/) · [Zenodo](https://doi.org/10.5281/zenodo.25224505) · [Lean 4](https://github.com/RudiksChess/stack-sorting-fertility). Each map separately realizes every nonnegative count for each fixed multiplicity of at least two.

[Download the BibTeX file for all six papers](docs/rompich.bib). The [joint counts experiment](research-notes/equal-counts.md) motivates the question of whether both counts can equal five.

## Selected projects

| Project | Scope |
| --- | --- |
| [Thesis formalizations](https://github.com/RudiksChess/lean_execution) | Kalmár-style propositional completeness and correctness of Quicksort |
| [Riemann hypothesis in Lean 4](https://research.rudiks.com/#riemann) | [Project coverage in *Science*](https://www.science.org/content/article/inside-global-effort-make-sense-ai-s-massive-riemann-proof) · [Merged pull requests](https://github.com/leanprover-community/riemann-hypothesis/pulls?q=is%3Apr+is%3Amerged+author%3ARudiksChess) · [Selected proof changes](formalizations/#community-contributions) |
| [Lean para matemáticos](https://tesis.rudiks.com/) | Interactive introduction to Lean 4 in Spanish |

## Research workspace

The [binomial envelope](literature/envelope-review.md), [middle coefficient windows](literature/middle-windows.md) and [linear coefficient at six](literature/middle-edge-six.md) are follow-up drafts for independent review.

The [large side branches investigation](research-notes/fertility-frontiers/typical-quarter/branches/) tests new bounds for typical rows and includes a certified example with 53,248 offsets at one prime. The [arithmetic recovery lemmas](research-notes/fertility-frontiers/typical-quarter/branches/Cube.lean) are verified in Lean. The new asymptotic proofs remain research drafts.

The [prior branching and typical-row drafts](research-notes/fertility-frontiers/typical-quarter/frontiers/) include a proposed five-sixths obstruction, a mixed-tree census and a finite degree-five cover for every sufficiently large prime. The typical quarter remains open.

The [multiplicity and growth draft](research-notes/fertility-frontiers/typical-quarter/next/) studies the effect of growing multiplicity. The [literature review](literature/where-to-go-next.md) gives proposed improvements and a new [intermediate-capacity question](literature/capacity-fibers.md).

The [typical quarter conjecture](research-notes/fertility-frontiers/typical-quarter/) remains open. The sharp-quarter preprint establishes the extremal limits over the primes. The [high-frequency investigation](research-notes/fertility-frontiers/typical-quarter/large/high/) concerns a possible route to typical behavior.

The [stack-sorting review packet](research-notes/fertility-frontiers/round5/) includes a Lean proof of the full diagonal progression $283+130j$. The classification is now checked in [Rows.lean](formalizations/prime-quarter/Rows.lean). The arguments about large products and witness length await independent review.

- [Open questions](open-problems/) and [conjectures](conjectures/) separate questions under investigation from precise proposed statements.
- [Literature](literature/) records source questions and related work.
- [Experiments](experiments/) contains executable searches and their data. [Research notes](research-notes/equal-counts.md) explain what the computations establish.
- [Project template](templates/project.md) and [arXiv checklist](publications/arxiv.md) support new work.

The [website](docs/) runs directly from this repository. Preview it locally with `python3 -m http.server 8080 --directory docs`. The static page uses no external scripts. OpenAI Codex assisted with the portfolio, experiment and notes. All six preprints disclose their use of AI. The PDFs in `docs/papers/` are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
