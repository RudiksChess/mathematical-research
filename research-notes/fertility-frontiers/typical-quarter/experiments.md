# How the offset census works

**Rudik Rompich · computation accompanying a proposed proof**

The target at prime $p$ is the set of nonzero residues $[u^2]G_Y\bmod p$ of eligible words with $[u]G_Y=p$. We store a residue once, regardless of how many descriptions yield it. All claims of completeness for the large census depend on the [rearrangement theorem](structure.md).

## Two ways to enumerate

1. [census.cpp](census.cpp) joins two records at a time. Its original mode implements the [old lower and upper tests](inventory.md). In default mode it also resets the incoming state at a spare and permits a donation only when the prefix of the donating spare passes the zero-input test. These are necessary conditions in [the structural argument](structure.md). The lower construction is unchanged.
2. [packing.cpp](packing.cpp) forms unordered multisets of spare atoms, handles constant leaves by an integer exponent and evaluates the minimum defect in one step. It never constructs the two-state matrices. The two programs use the same mathematical identities for cut coefficients. Agreement tests the implementations and the new structural criterion jointly, with that common dependency.

[Comparison of actual sets](comparison.txt) through 4,096 gives 75,371 pairs with exact agreement between the tightened upper test and the packing formula. The old upper test accepts 49 additional pairs, beginning at $(701,335)$. The old lower construction misses 13, beginning at $(1583,278)$. [Three explicit words](structure_check.txt) verify that a gap can arise from the lower construction. The direct word tests also include all 18,355 normalized hare-positive words of length at most eight. Those finite tests address different questions from the large census.

## Padding, score and precision

Use $z=(1-u)^{-1}$, $C=1-u+u^2$, $L(F)=z(F-F(0))/u$. For a product $A$ of $m$ nonconstant spare atoms write $H=[u^0]A$, $D_0=[u]A$. With $x$ singleton and $t$ doubled leaves, set $s=2x+3t$. A region with $j$ ternary joins, $R$ roots and $b=m+x+t-2j-R\ge0$ binary joins has reduced series
$$
 P=A z^s C^j,\qquad D=[u]P=D_0+H(s-j),\qquad E=[u^2]P .
$$
The actual forest series is $(u/z)^{R-1}P$. Replacing two doubled leaves by three singleton leaves keeps $s$ and increases both the supply of unique ends and the number of binary joins. The [feasibility inequality](Loss.lean) is preserved. Thus the least defect can use $t=s\bmod 2$ and $x=(s-3t)/2$, excluding $s=1$.

For one root, defect zero and prime $D$ suffice to record $E\bmod D$ when nonzero. Regardless of defect the one-root region can be closed by a spare of type $(1,1)$ or $(2,1)$, producing $L(P)$ or $L(C L(P))$. For two roots the only closure is $(2,2)$, producing $L(CP)$. The three resulting scores are respectively $D+E$, $D+E+[u^3]P$ and $E$. Closing a spare reduces positive defect by one. Only the first type has a unique terminal maximum and it is a donor exactly when its input has defect zero.

For one root $E\ge D$ by appending an empty cut slot. For two roots write $P=G_1G_2$. Then $E\ge D+D_1D_2\ge2D$, using $D_i\ge2H_i$ on each block. Every spare closure therefore at least doubles the score and consumes at most two coefficient orders. Full joins never decrease the score of any child. For instance, in a ternary product the other two logarithmic derivatives each contribute at least two before the correction subtracts one. At cutoff $N$ this proves the sufficiency of retaining
$$
 3+2\lfloor\log_2(N/D)\rfloor
$$
coefficients at score $D$, including the constant term. Two-root products can be treated as auxiliary full binary joins for this comparison. Equal truncated series with the same defect and flags need only one representative.

## Why the searches stop

* With $d=m+x+t$ we have $2d\le D_0/H+s$ and $2j<d$. Hence $D\ge 3(D_0+Hs)/4$. The program skips products whose raw derivative exceeds $4N/3$. The factors have constant at least two and are drawn in order of nonincreasing score, breaking ties by index and allowing repeats. Extending a partial product at least doubles its derivative, and the lower estimate using constant two increases with the candidate's score.
* A spare atom of positive defect $e$ and score $D$ can reach defect zero only if $e\le\lfloor\log_2(N/D)\rfloor$. At any subsequent region each unit of repair of a remaining positive defect requires another donor or a spare closure. Each donor is a different atom with constant at least two. The score of the product is at least the score of the marked atom times all other constants, even after ternary corrections, by the full-join inequalities above. Each closure supplies a further factor two. Applying this until the defect first reaches zero proves the pruning rule.
* Even allowing one imminent closure, a region must have total atom defect plus $j$ at most the donor count plus $1+\lfloor\log_2(N/D)\rfloor$. The code uses this weaker preliminary test before the exact matching number. If $E>N$, no closure is relevant, but a one-root hit at prime $D$ is still tested.
* Arithmetic on coefficients uses unsigned 128-bit integers. Clang's undefined-behavior and unsigned-overflow checks are enabled, and the assertions must stay on. The runs give finite checks for the cutoffs actually tested. A larger cutoff needs a new precision and resource check.

## Reproduction

Run from this directory using Python 3, Bash and Clang with C++17. The Lean checks use the existing prime-quarter Lake project and its pinned dependencies.

| Command | What it checks |
|---|---|
| `bash verify.sh` | Arithmetic, certificates and small word tests, including the Python inventory at 512 |
| `bash verify.sh --lean` | Also builds the Lean dependencies, checks both new files and compares their axiom reports |
| `bash census.sh` | Both matrix modes at 1,024 and the packed counts at 4,096 |
| `bash verify.sh --full` | All preceding families of tests with matrices at 4,096 and packing at 131,072, including the residue digest |

The large run uses several GB of RAM. [counts.csv](counts.csv) contains one row per prime. [distribution.txt](distribution.txt) reports the SHA-256 of the complete ordered residue file, partial sums $U(y)$, local exponents $\log_2(U(y)/U(y/2))$, and per-prime minimum, upper median, maximum and mean fraction of available nonzero residues on $(y/2,y]$. To keep a raw copy outside Git, use the following commands in the same directory.

```bash
out=../../../output/typical-quarter
mkdir -p "$out"
clang++ -O3 -std=c++17 -fsanitize=undefined,unsigned-integer-overflow \
  -fno-sanitize-recover=all packing.cpp -o "$out/packing"
"$out/packing" 131072 > "$out/offsets-131072.csv"
python3 -B summarize.py "$out/offsets-131072.csv" 131072 "$out/counts.csv" \
  | diff -u distribution.txt -
diff -u counts.csv "$out/counts.csv"
```
