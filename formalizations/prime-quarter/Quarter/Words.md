# Audit of the finite word arguments

I checked the following points against the preimage counts defined by the
two sorting maps. The checks yielded no counterexample.

## Can repeated wrapping corrupt the lower encoding?

The old maximum changes from one copy to two, so treating the new prefix
as an ordinary separated join for both maps would be invalid. The proof
in [Words.lean](Words.lean) uses two different recurrences. For the hare,
a factor that copies the old maximum across the intervening word has score
zero. For the tortoise, its score can be positive. This contributes
$2T(v)$ to the binary cut count of the truncated word. The invariant
$T(v)=2$ therefore matters at *every* step. See `fresh_wrap`, `t_wrap`
and `factor`.

I also checked the initial cost without using formal series. Starting
from two increasing letters at $h=3$, joining a higher singleton adds
two to $h$ and joining a higher equal pair adds three. This yields both
parities from $h=5$ onward. Hence `Words.encode` applies even to
repeated odd labels at least nine. Completion uses `Joint.realize_middle`
on the assembled word. Both preimage cardinalities refer to the same
nonempty double-occurrence target. The finite result for a row, with
its collision bound, is [`Quarter.realized_family`](Family.lean).

## Can a full node conceal a crossing positive interval?

The proof in [Overlap.lean](Overlap.lean) works for both maps and does
not restrict multiplicities. For a positive decomposition into two
parts whose union has zero hare score, any crossing positive factor
would force the entire concatenation positive by applying overlap twice.
The three-part case also needs to exclude intervals touching all three
blocks. See `separate3` and `extract` in [Hare.lean](Hare.lean).
The latter derives all node cases from nonemptiness, multiplicity at
most two, and positive hare score.

## Are the coefficient shifts and path valid at the boundaries?

[Decomposition.lean](Decomposition.lean) verifies the shift formulas
coefficient by coefficient, including degree zero. It proves monotonicity
before using natural subtraction to normalize the series. In the full
three-child case the prefactor is represented as $z+u^2 z^2$, which
equals $1+uz^2$. [HareBounds.lean](HareBounds.lean) obtains the
length and balance bounds from the actual word. In [Path.lean](Path.lean),
a full binary root is excluded by the double-occurrence assumption.
The ternary root contributes a strict balance drop, whereas subsequent
full nodes need only a weak drop. Following the prime child preserves
the obstruction at the left boundary for every nonempty prefix of the
child. The case of the original word being spare is stated separately
in `prime_path`.
