# Finite collision bounds in Lean

[Collision.lean](Collision.lean) verifies two parts of the [restricted-path problem](../round10/testable.md) in the namespace `Threshold.Collision`.

## From histories to unit records

Give `word_criterion` one word per history, allowing repetitions. Each word must have multiplicity at most two, $2\le H\le y$, $T>0$ and length at most $2H$. Lean uses the pinned definitions of both scores and the binary cut sum $D$. It retains the $U$ entries with $\gcd(H,D)=1$ and produces a duplicate-free list of their distinct records $x=(h,r)=(H,D\bmod H)$. Each record comes with a witness in the [residue family](../round10/residues.md).

Let $f_x$ count occurrences, $C$ count unordered colliding pairs of positions, and $W_0=\sum_x1/h$ over these distinct records. Thus $W_0\le W(y)$. The theorems `loss`, `histogram` and `finite_criterion` give
$$
\sum_x f_x^2=U+2C,\qquad
\max(U-C,0)\le yW_0,\qquad
U^2\le W_0\sum_x h f_x^2\le yW_0(U+2C).
$$
The weighted bound follows from `cauchy` and the score cap. All inequalities use natural numbers with a common denominator, chosen as $y!$ for words. Empty lists are allowed. The second-moment bound still gives information when $C\ge U$.

## Testing a final step

For parent coefficients $b,D,E$ in powers of $u$, shift $s$ and mode $d$ (ordinary 0, doubled 1), the arithmetic input is
$$
a=D+sb,\qquad D'=a+E+sD+b\binom{s+1}{2}+db.
$$
Put $N=2b(E+db)-D(D+b)$. Theorem `last_identity` gives $2bD'=a(a+3b)+N$. Theorem `last_gcd_scaled` gives $\gcd(a,2bD')=\gcd(a,|N|)$, and `last_gcd` removes $2b$ when $\gcd(a,2b)=1$.

For another parent of count $c$ and invariant $M$ reaching the same $a$, set $\Delta=cN-bM$. For $b,c>0$, `collision_iff` proves that the final residues agree exactly when
$$
2bca\mid |(c-b)a^2+\Delta|.
$$
Independently, `collision_gcd_dvd` proves that a collision requires $a\gcd(b,c)\mid |\Delta|$. Neither test assumes that $a$ is odd or prime. The file represents absolute differences by adding the two truncated differences.

The arithmetic theorems start with the displayed step formulas. Deriving these formulas from word operations, proving the path counts, and bounding collisions asymptotically remain outside this formalization.

## Reproduction

Run `bash verify-lean.sh` here. The [verifier](verify-lean.sh) extracts [joint-fertility at 978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77) and [stack-sorting-fertility at ef4b10c](https://github.com/RudiksChess/stack-sorting-fertility/tree/ef4b10c9fc8605f5471339567969b3abc9f3d580) from local Git objects. Defaults are the sibling `joint-fertility` checkout and its `.lake/packages/uniform_fertility` dependency. Override with `JOINT_ROOT` and `UNIFORM_ROOT`.

The [Lean 4.29.0 run](lean.txt) builds in a fresh directory with warnings treated as errors. It checks three concrete examples and audits 12 theorems for axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
