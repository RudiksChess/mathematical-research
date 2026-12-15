# Lean proof of the arithmetic progression

[Progression.lean](Progression.lean) proves that for every natural number $j$, one nonempty double-occurrence target has both hare and tortoise fertility $283+130j$. The assertion is unconditional and uses the existing `Joint.Realizes` definition. A stronger theorem gives two independently variable parameters.

```lean
Joint.Progression.family (k f : Nat) (hf : 2 ≤ f) :
  Joint.Realizes (143 + 20*k + 10*f) (153 + 26*k)

Joint.Progression.diagonal (j : Nat) :
  Joint.Realizes (283 + 130*j) (283 + 130*j)
```

The proof specializes the family at $k=5+5j$ and $f=4+3j$. The parameter $k$ counts wrappers around the second seed. The parameter $f$ gives the binary cut count of the final tight block.

The reusable identities are `strictJoin` for both maps across a forced descent, `sharedJoin` for hare across the same separated maximum, and `tortoiseJoin` for the corresponding binary cut sum of tortoise. The concrete seed calculations are included as individual equalities checked by the kernel. The proof uses `Joint.block` and `Joint.realize_middle` to finish the construction. It proves existence and the two counts. Witness lengths, Dirichlet’s theorem, density assertions and the exclusions from finite search are outside its scope.

## Replay

Use [joint-fertility at commit 978bf0b](https://github.com/RudiksChess/joint-fertility/tree/978bf0b1ac057af844fc65b995aac45eac16ad77) with its pinned Lean 4.29.0 toolchain. From the root of that project, build `Joint.Reduction` if needed and run the following command with the actual absolute file path.

```sh
lake env lean /absolute/path/to/Progression.lean
```

Both final declarations report exactly `[propext, Classical.choice, Quot.sound]`. No external computation is trusted.
