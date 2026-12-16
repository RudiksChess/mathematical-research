# Three rounds on the typical quarter

**Rudik Rompich · 15 December 2026 · internal research review**

The [typical quarter](../README.md) remains open. We tried to falsify the $0.0111$ lower bound, strengthened its proposed coefficient to $0.01265$ and found an obstruction to reaching $1/4$ with the current prime placement method. This is a set of proof drafts with finite certificates. Independent review and an end-to-end formalization remain outstanding.

## Round 1. Stress-test the lower bound

The [projection audit](projection.md) rechecks the conditioning on a line, estimates mixed differences with finite rectangles and bounds the information lost at the first bad prefix. It gives a proposed quantitative estimate including equality in the entropy threshold. The subsequent calculations require only the strict version from the [discrete proof](../discrete.md).

The [input review](inputs.md) shortens the route through earlier results and checks the numerical slack. A concrete failure of injectivity occurs for two different normalized inputs at prime 59, residue 30. The existing pair estimate pays for such collisions. The relevant error is measured relative to the mass before merging. The [transfer audit](transfer.md) checks the diagonal at equal auxiliary primes, exact cancellation in the second moment and completion to double-occurrence words.

No fatal flaw emerged. The argument still depends on earlier unformalized work on the finite alphabet, arithmetic separation, private primes and the growing-order descent. The analytic input is the full uniform error estimate in [the pinned Lean project](../../../../formalizations/prime-quarter/full/Complete.lean). The asymptotic estimates here have no useful numerical starting point.

## Round 2. Recover more information and build branching witnesses

At a fixed shift, the output confines the input to a line. The mass and variance of possible inputs already lie in narrow intervals. Given the grandparent record these constrain the preceding two shifts. The third central moment recovers enough of the third shift to improve the bound again.

| Draft | Exponent of $U(2y)-U(y)$ | Typical coefficient |
|---|---:|---:|
| [Reviewed starting point](inputs.md) | 0.04445 | 0.01110 |
| [Two previous lifts](schedule.md) | 0.05008 | 0.01250 |
| [Three previous lifts](three.md) | 0.05063 | 0.01265 |

Subject to these proofs, all but $O(X^{1-\kappa})$ integers in $(X,2X]$ have at least $\exp(0.01265 R(X))$ distinct entries in their row, each at least this large, for some $\kappa>0$. Here $R(X)=(\log X)^2/\log\log X$ with natural logs. This implies relative density one among primes. The coefficient is 5.06% of the conjectured value. This ratio does not measure proof completion.

The [first balanced construction](balanced.md) restores coprimality after joining identical branches. The [second construction](distinct.md) gives coprime, distinct siblings at every split. Both retain the numerical exponents specified in their notes after adding a balanced subtree. The [second calculation](distinct.txt) checks actual words through depth three and truncated series through depth thirteen. Existence of a branched witness leaves open whether the same residue has a simpler witness.

## Round 3. Test the unrestricted argument

**Two necessary conditions now hold simultaneously in the proposed reduction.** For each fixed $r$, if the offset weight $U(y)=y^{1-o(1)}$, then $y^{1-o(1)}$ weight must remain after removing every pair having even one witness of either kind below.

1. A witness with prefix count $b=H(Y)\le p^{3/5}$. The [first bound](capacity.md) and [sharper catalogue estimate](sharp.md) give a power saving for these even with unrestricted branching. Here $V=Yv$ ends in a fresh maximum, and $D(Y)=p$. The prefix count is the modulus in the final placement of that prime.
2. A witness with at most $c_r\log p$ deep branching vertices after deleting groups of identical siblings. The [repetition argument](twins.md) sums the full cost of those groups by a convergent second moment. Depth is measured after deletion, ignoring the last $r$ layers of branching.

This follows by adding the two power-saving bounds. The constants may depend on $r$. Every representation of a remaining offset must have both large prefix count and many deep branch vertices. The [unrestricted pressure calculation](pressure.md) rules out a tempting way to bound this remainder. For every constant weight parameter the formal catalogue sum diverges even with no repeated large siblings and at most two large children. This statement allows ineligible codes and collisions, so it does not contradict either of the preceding estimates.

## A finite test of the prefix restriction

For each prime and residue store the least $H(Y)$ in the packed enumeration. Count the residue just once and classify it by comparing $H(Y)^5$ with $p^3$ in integers. The [results](prefix.txt) report the proportion of **reciprocal weight** in each interval $(y/2,y]$ with minimum above $p^{3/5}$. This differs from a fraction of primes or an unweighted fraction of pairs.

| $y$ | All pairs in interval | Above threshold | Share of weight |
|---:|---:|---:|---:|
| 4,096 | 52,733 | 26,777 | 50.21% |
| 8,192 | 174,183 | 102,940 | 58.68% |
| 16,384 | 603,219 | 400,506 | 66.00% |
| 32,768 | 2,063,182 | 1,497,118 | 72.25% |
| 65,536 | 7,206,153 | 5,598,989 | 77.43% |

The 10,122,108 pairs through 65,536 reproduce the original sorted residue digest after dropping the prefix field. The [two-state enumeration](../census.cpp) independently agrees with every packed minimum on the 75,371 pairs through 4,096. The interpretation as true minima still depends on the [packing argument](../structure.md). No prime in this sample can have two disjoint large spare subtrees at the threshold 1,024. Thus it tests only the first of the two necessary conditions and cannot establish the limiting exponent.

## Decision

Stop optimizing the current shift schedule as a route to the quarter. The last placement uses $b<\sqrt p$, and even a collision-free construction there has a power saving by the first condition. Prioritize independent review of the lower proof and the separate prefix-count obstruction. Continue the conjecture only with a method that controls the remaining large moduli and genuinely different branches. A specific next test is to group the first spare children by their coprime counts and count distinct congruence classes of their products after imposing the exact defect condition. Any attempted uniform bound that sums over every formal code encounters the divergence above.

## Reproduction

From the parent typical-quarter directory run `bash audit/verify.sh --lean` for this packet, `bash verify.sh --lean` for both packets or `bash audit/prefix.sh` for the C++ enumeration with minimum counts. The complete replay is `bash verify.sh --full`. The prefix run uses several GB of memory and writes its raw output in a temporary directory. The [balanced identities](Balanced.lean) and [weak cut inequalities](Ratios.lean) supply eight additional Lean results. Their [first](balanced-lean.txt) and [second](ratios-lean.txt) axiom reports contain only standard Lean axioms. The numerical certificates, the asymptotic analytic arguments and their connection to the word operations are outside these eight declarations.

OpenAI Codex and its agents assisted with proofs, code and review. The agent reviews are internal. No external endorsement, novelty or publication claim is made.
