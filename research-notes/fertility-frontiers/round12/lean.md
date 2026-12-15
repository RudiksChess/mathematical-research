# Projection, recovery and the quartic in Lean

[Projection.lean](Projection.lean) verifies the finite projection argument in [round 11](../round11/projection.md) in the namespace `Threshold.Projection`. It uses the actual weak cut series from [Series.lean](../round7/Series.lean) and the arithmetic lemmas of [Collision.lean](../round11/Collision.lean).

## Comparing truncations

Write $f=b+Du+Eu^2+Fu^3+\cdots$ and $z=(1-u)^{-1}$. The function `pad s f` takes $s$ successive prefix sums, which multiplies the series by $z^s$. The relation `Aligned k f g` asks for two nonnegative shifts that make the coefficients agree through order $k$. Allowing a shift on either side covers both signs of the relative shift.

For $b>0$ and any order $k\ge1$, `normalize` eliminates the search. Shift each series by the integer quotient of the other series' linear coefficient by its constant coefficient. Check equality through order $k$.

Theorems `one_class`, `two_signed` and `three_class` give complete tests at the first three orders. Start with $(b,D\bmod b)$, add $N$ at the second order, and add $M$ at the third, where
$$
 N=2bE-D(D+b),\qquad
 M=b^2(6F-6E+D)-3bD(2E-D)+2D^3.
$$
Both are signed integers invariant under shifts. In the polynomial setting $M$ is $b^2$ times the sum of cubed deviations of the exponents from their mean, with polynomial coefficients as weights.

## Lifting actual words

For $s=0$ or $s\ge2$, `build_child` starts with any nonempty word of multiplicities at most two. It builds a padded word by joining higher singletons or equal pairs and adding a new maximum at each join. One last fresh maximum gives the child. Under **each** sorting rule the padded and child series are
$$
 z^s f,\qquad z(z^s f-b)/u .
$$
The length increases by $s+1$, multiplicities stay at most two, and deleting the final letter restores the two original scores. The construction and series equality are checked at every coefficient.

Theorem `realize` takes a parent satisfying the score, length and positivity hypotheses of the residue family. For every $a\ge D+2b$ with $a\equiv D\pmod b$ and $\gcd(a,|N|)=1$, it produces a positive child of hare count $a$, length below $2a$, with a unit binary residue and a nonempty positive prefix below the unique final maximum. No parity assumption is needed. The key equality from `Child.gcd` is $\gcd(a,2bD')=\gcd(a,|N|)$.

## Rigidity and counting

For two parents with positive counts $b,c$, unit binary residues and invariants $N_1,N_2$, let $\Delta=cN_1-bN_2$. Suppose their ordinary children of common positive count $a$ align through order $k\ge1$.

* If $\Delta=0$, `recover` gives exact equality of the padded parent coefficients through order $k+1$.
* If the original parents represent different classes through order $k+1$, `descent` and its word version `word_descent` give $\Delta\ne0$ and $a\gcd(b,c)\mid |\Delta|$.
* Under the latter hypothesis `divisor_bound` bounds the length of every duplicate-free list of colliding shift pairs by the number of positive divisors of $|\Delta|$. This uses uniqueness of each shift at a fixed $a$. When the determinant is zero, the divisor list in Lean is empty and there can be no such pair.

## Quartic identity

For final mode $d$ put $N_d=N+2db^2$. Theorem `quartic_raw` starts with the constant, linear and quadratic update formulas and proves
$$
 12b^2 N'=a^4-a^2 b^2+6a^2 N_d+4a M-3N_d^2.
$$
Theorem `Child.quartic` proves the ordinary case $d=0$ on the word construction under either sorting rule. The doubled case uses the supplied coefficient updates. The file does not derive that doubled operation on words, establish depth-two injectivity, or count the total collisions over all parent pairs.

## Reproduction

Run `bash verify-lean.sh` in this directory. The [script](verify-lean.sh) extracts [joint-fertility at 978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77) and [stack-sorting-fertility at ef4b10c](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580) from local Git objects. Defaults are the sibling `joint-fertility` checkout and its `.lake/packages/uniform_fertility` dependency. Override these with `JOINT_ROOT` and `UNIFORM_ROOT`.

The [Lean 4.29.0 run](lean.txt) builds in a fresh directory with warnings treated as errors. It checks a sporadic collision at $a=25$ and a persistent pair of shifted series. It audits 28 projection theorems for axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
