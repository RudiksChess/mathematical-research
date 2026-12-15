# Equal positive counts for the two maps

**Rudik Rompich · Computational note · December 2026**

The [preprint](https://github.com/RudiksChess/stack-sorting-fertility) constructs a target for each map separately. Can a single target have the same positive number of preimages under both maps?

For a fixed alphabet of size q, take the words containing two copies of each letter from 1 through q. There are (2q)! / 2ᑫ such words. Any other ordered choice of q letters gives the same counts after increasing relabeling, since every comparison is preserved.

| q | Targets examined | Distinct ordered count pairs | Targets with equal positive counts |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 6 | 4 | 0 |
| 3 | 90 | 15 | 0 |
| 4 | 2,520 | 80 | 0 |
| 5 | 113,400 | 518 | 9 |

Among the nine targets in the final row, four have pair (4,4) and five have pair (8,8). The first examples in lexicographic order are **2124143355** and **1434212355**, respectively. These are finite computations. Larger alphabets may exhibit other values.

The [joint preprint](https://doi.org/10.5281/zenodo.25224601) later gave a construction for every composite diagonal value. The [fourth review packet](fertility-frontiers/round4/) gives Lean certificates for 223, 233 and 283. The complete set of prime values is still unknown.

## How to check the observation

1. Generate each rearrangement exactly once by tracking remaining copies.
2. Apply both stack rules directly to each input and increment the corresponding output counts.
3. Traverse every possible target, including those absent from one or both output tables, and group by the ordered pair of counts.
4. Check both the total number of targets and the two separate sums of preimage counts against the multinomial count.

The [program](../experiments/joint.py) and [data](../experiments/joint.csv) reproduce the table. A separate calculation using the [binary inverse recursion](https://github.com/RudiksChess/stack-sorting-fertility/blob/ef4b10c9fc8605f5471339567969b3abc9f3d580/scripts/witness.py) agreed on every pair frequency for all seven parameter sets in the CSV. These computations are outside the Lean proof.

[Next question](../open-problems/) · [Sources](../literature/)
