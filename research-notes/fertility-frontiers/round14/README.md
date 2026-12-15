# Coprimality, collisions and the frequency of large fertility rows

**Rudik Rompich · Round fourteen · research notes for review**

These proof drafts were developed with Codex and three agents. The formulas for the growth exponents, the prime-row criteria and the operator classifications are written arguments. The formal checks below cover specific discrete lemmas. No external review or priority claim is implied.

[Defant and Kravitz](https://arxiv.org/abs/1809.09158) introduced hare and tortoise on words and studied their preimages. Here $H,T$ count preimages under the two maps and $D$ is the binary hare cut sum. A double-occurrence row $\mathcal J_p$ consists of the attainable $T$ at fixed $H=p$ when each letter occurs twice. We study both its largest element $M(p)$ and its size. Different construction histories can give the same arithmetic information.

## 1. How much does coprimality cost?

[The restricted histories](../round10/testable.md) are sequences of ordinary or doubled lifts with padding. A history survives if $\gcd(H,D)=1$. The central distinction is between counting histories and counting distinct records $(H,D\bmod H)$.

| Family through $H\le Y$ | All histories | Coprime histories |
|---|---|---|
| [Restricted paths](pressure.md) | $Y^{\alpha+o(1)}$ | $Y^{\alpha+o(1)}$ |
| [Paths with a specified set of side factors](side.md) | $\gg Y^{106/75}$ | Between $\gg Y^{134/95}$ and $Y^{127/90+o(1)}$ |

The [one-variable equation](pressure.md#1-statement) characterizes $\alpha$ uniquely, with $147/128<\alpha<263/229$. A monotone choice of evaluation points gives the matching upper bound, uniformly over starting prefixes. The coprime lower bound uses the [prime-order and restoration proof](../round11/sieve.md). This establishes the weaker survival target $U(Y)\ge R(Y)Y^{-o(1)}$ from round ten, where $R$ counts all restricted histories. A positive limiting proportion remains open.

For the side factors, excess vanishing at one modulo two can accumulate faster than a lift removes it. Even the best possible survival proportion in this family is at most $Y^{-1/450+o(1)}$. These are different families and the conclusions are compatible.

## 2. Which collisions still matter?

For $G=H+Du+Eu^2+\cdots$, a normalized class of order $k$ records the coefficients through degree $k$ up to an integral shift by a power of $z=(1-u)^{-1}$. Order two records $(H,D\bmod H,2HE-D(D+H))$.

* [Bounded multiplicity](long.md) covers any fixed shorter continuation length $d$ against arbitrary length at order $9d^2-4d-1$. The number of matching pairs is at most $Y^{\alpha+o(1)}$. Four against arbitrary length requires order 127 by this argument. The [round thirteen estimates](../round13/README.md) use order two in more restricted ranges.
* [Two orderings of the same letters](orders.md) gives a different sufficient condition at **any fixed order**. One can use a finite alphabet, two blocks of prescribed multiplicities, a common restoration suffix and exact coefficient equality. Pairs with identical first blocks are already negligible. Among [92,400 test orderings](orders.txt) six pairs matched in count and none matched in both count and exact linear coefficient. The asymptotic estimate for the other pairs is open.

Neither argument proves rigidity of three coefficients, even for two steps against three after an arbitrary shared prefix. For the restricted family, an exponent strictly below $2\alpha-1$ on **all** matching coprime triple pairs would suffice for positive power growth of the residue inventory by [projection](../round11/projection.md).

## 3. What would remove the loss?

Let $W(y)$ sum the numbers of distinct usable unit residues at each count $b\le y$, weighted by $1/b$. The [precise definition and converse](growth.md) apply to arbitrary witnesses. Set $R_*(p)=\log^2p/\log\log p$.

* If $W(y)$ grows at least as a fixed positive power along a sequence, the [sufficient criterion](../round10/residues.md) produces a positive constant times $R_*(p)$ for both log height and log cardinality on almost all primes along a sequence of intervals.
* Conversely, if $W(y)=y^{o(1)}$, for every $c>0$ at most $O_c(X^{1-\epsilon_c})$ primes in $(X,2X]$ can reach $cR_*(p)$ in either statistic. The proof allows unrestricted depth by charging the repair of nonpositive subtrees to a global count of available lifts.

This gives an equivalence along sequences. The stronger every-scale lower bound for $W$ and the removal of the [remaining iterated-logarithm factor](../round12/typical.md) are open.

[Frequency near a quarter](quarter.md) gives a separate criterion. Let $\gamma$ measure how many local offsets are available on a pool of $y^{1-o(1)}$ primes near $y$. The exponent for the number of prime rows approaching the quarter is at most $(1+\gamma)/2$ and equals it if $\gamma\ge2/3$. No proof of that hypothesis is known here. The unconditional quarter remains open even along sparse sequences.

## 4. Operator classifications

* [Reversing selected letters](mixed.md) gives a finite bound in terms of excess occurrences and prime factors, plus two cofinite constructions. The [checks](mixed.txt) include 203,604 assignments and 500 constructed targets.
* [Reversing only the top above common tortoise rules](profile.md) gives an eventually exact finite list of polynomial sequences. When a repeated lower letter is allowed and the top has multiplicity $k\ge3$, every positive row is infinite with density zero. At $k=2$ the eventual residue classes are computable. The [distinct-letter case](profile.md#5-distinct-lower-letters) has a parity restriction. See the [catalogue tests](profile.txt).

## 5. Review and reproduction

Run the following in this directory with Python 3.9+ and, for the second command, elan with Lean 4.29.0 installed.

~~~sh
bash verify.sh
bash verify.sh --lean
~~~

The [runner](verify.sh) compares seven Python outputs. Only the two numerical brackets in [pressure.py](pressure.py) and [side.py](side.py) rely on computational certificates in the new proofs. The remaining enumerations test identities and examples. Earlier results used as lemmas have their own verification instructions.

[Paths.lean](Paths.lean) proves the prefix characterization of nonnegative walks ending at zero, a forced zero tail including a partially forced crossing letter, and the cumulative order budget assuming the single-step inequality. The [clean build](verify-lean.sh) checks [five declarations](lean.txt). The probabilistic estimates, analytic arguments and classifications remain outside this formalization.

For review as separate papers, the most self-contained result is the polynomial classification in Section 4, using the [cut recurrences](../round7/mixed.md). A paper on the two growth regimes in Section 1 should include the earlier prime-order lemma and decoding proof. The converse in Section 3 requires the earlier tree and interval estimates and should be reviewed alongside those dependencies. The immediate collision target is [estimate (1) for random orderings](orders.md#1-a-precise-sufficient-condition).
