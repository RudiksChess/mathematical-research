# Branching, typical rows and three related problems

**Rudik Rompich · 19 December 2026 · research drafts prepared with OpenAI Codex**

The [typical quarter](../README.md) remains open. The earlier [formal limsup result](../../../../formalizations/prime-quarter/full/RESULTS.md) concerns extremes. This round asks how many different offsets can be realized across a whole interval of primes. None of the new asymptotic arguments here has been checked in Lean or independently refereed.

## What changed

| Line | Result proposed here | Limitation |
|---|---|---|
| [Unrestricted branching](tree.md) | Prefix counts $h\le p^{5/6}$ contribute a power saving, improving $4/5$. This includes all branching depths. | Uses the structural description and balance estimates of the earlier inventory. The numerical supersolution is checked separately. |
| [Mixed trees](mixed.md) | Seven offsets at one prime above the cutoff, directly checked. A separate weight argument caps this entire grammar at $O(y^{0.88})$. | A finite sample of distinct hits cannot override the ceiling. |
| [Typical lower bound](letters.md) | Up to twelve corrections per step give a proposed coefficient $0.01426$ in place of $0.01298$ for log width and log height. | Requires the projection, prime placement and transfer arguments. The certificate verifies numerical bounds and selected realizations only. |
| [Six-factor Fourier test](six.md) | A new test at $h\asymp X^{0.846}$ leaves signed close pairs at five and six active primes. | Their cancellation is open. This family alone has insufficient total mass. |
| [Every sufficiently large prime](cover.md) | A finite congruence cover upgrades degree four to five for the polynomial width lower bound. | Uses the earlier word construction and product estimate. This fixed degree gives zero on the quarter scale. |
| [Growing multiplicity](sieve.md) | A smallest-factor weight raises the proposed two-factor range from $0.08$ to $0.09$. | Includes semiprimes. Depends on the cited sieve estimates. |
| [Intermediate capacity](middle.md) | Many distinct middle counts with common endpoints for words of multiplicity three. The proposed lower bound is $\exp(c(\log h\log\log h)^{1/3})$ along a sequence. | The common tortoise count can vary with $h$. At $T=1$ the separate lower bound is quadratic in $\log h$. |

## What to try next

For a prefix with weak cut coefficients $(h,d,e)$ let $K=2he-d(d+h)$. Tight padding of size $r$ changes $d$ to $p=d+rh$ and keeps $K$ fixed. A prime hit therefore yields offset $K/(2h)\bmod p$. Multiple ways of assembling the same record may be discarded for counting offsets, provided one keeps track of admissible shifts.

1. **Eliminate small families before searching.** Seek a tree family with large side branches and several correction modes. Try to bound its total weight $\sum h^{-\sigma}$ for some $\sigma<2$. Convergence would rule it out as the only source of the desired mass by the [mixed-tree argument](mixed.md). Failure of one proposed bound proves nothing about divergence.
2. **Measure arithmetic diversity.** After deleting the small-prefix witnesses, look for a block $p\asymp X$, $h\asymp X^\beta$ with $\beta\ge5/6$ supplying $X^{1-o(1)}$ reciprocal mass. It needs $X^{1+\beta-o(1)}$ distinct $(h,K)$ by the [unit-root count](../../../../literature/where-to-go-next.md). In particular, if every fixed $(h,d\bmod h)$ supports at most $X^\nu$ values of $K$, there are at most $O(X^{2\beta+\nu})$ keys, forcing $\nu\ge1-\beta-o(1)$. Near $\beta=1$ this last test becomes weak. For the cumulative target one can choose a contributing dyadic block at scale $X=y^{1-o(1)}$ by pigeonholing over $O(\log^2 y)$ blocks and using the trivial $O(X)$ bound. A single poor dyadic interval does not disprove the conjecture.
3. **Separate prime supply from collisions.** For reduced hit multiplicities $m_{p,a}$ track $T=\sum m_{p,a}$ and $E_2=\sum m_{p,a}^2$. A sufficient target is $T^2/E_2\ge X^{2-o(1)}$ at the required scales, by Cauchy. In the [mixed census](mixed.txt) even the largest sample has $T=E_2=22675$. Improving collision estimates alone cannot increase the number of hits there.

For a paper with a shorter verification path, start with the [degree-five cover](cover.md). Independently regenerate the donor table and validate the finite cover with a different implementation before relying on it for publication.

## Reproduce

From this directory run `bash verify.sh` with Python 3.9 or later and a C++17 compiler such as Clang or GCC. Allow roughly a GiB of memory for the cover and several minutes for the full run. The [driver](verify.sh) compares the [inventory](treebound.txt), [two-seed census](treesample.txt), [mixed census](mixed.txt), [mixed bound](mixed_bound.txt) and [cover](cover.txt) against recorded outputs. It runs the entropy calculation, schedule, word, sieve, capacity and Fourier checks with assertions enabled. The [combined log](verification.txt) includes the direct verification of 3,420 donated offsets. These checks rely on other files in this repository. Run them in a full checkout.
