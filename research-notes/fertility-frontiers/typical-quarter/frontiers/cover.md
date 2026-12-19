# A fifth independent factor in the double-occurrence spectrum

**Research draft for Rudik Rompich.** The input is the word calculus in [the quartic construction](../next/typical.md) and the fixed-progression deduction in [the literature review, Section 2](../../../../literature/where-to-go-next.md). The new calculation is a finite Chinese remainder certificate.

**Proposition.** Put $M=922334673882737115$, the product of $9$ and all the primes from $5$ through $47$. There exist absolute constants $0<c<C$ such that every sufficiently large $n$ coprime to $2M$ satisfies
$$
 |\mathcal J_n\cap[c n^5,C n^5]|\gg
 \frac{n^5}{(\log n)^{\delta_5}(\log\log n)^{3/2}},
 \qquad \delta_5=h\log h-h+1,\quad h=4/\log5.
$$
In particular this includes **every sufficiently large prime**. Here $\mathcal J_n$ is the set of tortoise fertilities attained at hare fertility $n$ by targets with each letter occurring twice. The proof also gives these values in the binary cut family $\mathcal B_n$ in the quartic draft. This improves the previous polynomial degree from four to five. It does not estimate the typical-quarter coefficient.

## Five-factor criterion

Let $S_a$ be the generated set of unit offsets for an odd donor of hare count $a$. We require four pairwise coprime odd labels $a_i$ with product $A$, for which the unit $r=n/2$ satisfies
$$
 r\bmod a_i\in (A/a_i) S_{a_i} \pmod {a_i} \qquad (1\le i\le4).
$$
Here $n/2$ denotes division by two in each odd residue ring. The additional donor $12$ has hare count two and binary cut sum five. Thus with $A'=2A$ and $D_*=\sum_{i=1}^5 (A'/a_i)D(V_i)$ we have $n\equiv D_*\pmod{A'}$ for odd $n$, by CRT. The quartet may depend on $n$.

Fix one donor word per generated label. Independently wrap all five up to $L=\lfloor n/(40A')\rfloor$ times apiece. The remaining tight exponent $(n-D_*)/A'-2\sum_i k_i$ is at least $2$ for sufficiently large $n$ because the donor pool is finite. As in the quartic construction, by joining the five words with the tight padding and applying the double-occurrence completion, the entire box of products $\prod_{i=1}^5(t_i+b_i k_i)$ lies in $\mathcal J_n$ where $0\le k_i\le L$ and $t_i,b_i$ are fixed positive integers for each choice of donors.

In particular the elementary prime-marker method gives $\gg n^5/(\log n)^4$ distinct values of order $n^5$. Use four primes between $L/4$ and $L/2$ to determine the first four factors uniquely in the intervals from the quartic proof, and leave $L/2<k_5\le L$ free. Each product has at most five prime factors above $L/4$ for large $L$, counted with repetitions, so at most $5^4$ choices lead to the same product. With the fixed-progression estimate of the literature review, applied separately to the finitely many possible boxes, this proves the displayed lower bound above.

## Base cover

The base period is $P=9\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29=9704539845$. We reuse [the original generator](../next/uniform_labels.py) at the unchanged cutoff 1000 and select the moduli dividing the relevant periods. The period variable filters only the output, leaving all reachable vectors unchanged.

There are 88 eligible base moduli and 20,138 admissible unordered quartets. For each quartet, the code enumerates the permitted residues on each of its four factors. In each touched prime power $p$ of $P$, an allowed value modulo $a_i$ prescribes a unit modulo $\gcd(a_i,p)$. All unit lifts to $p$ are included, and the untouched prime powers are free. Disjointness of the four prime supports lets the code add mixed-radix positions, with the last coordinate modulo $29$ stored as a bit mask. Merging equal positions by bitwise union is lossless. The table unions all quartets.

Of $\varphi(P)=3,065,610,240$ units, exactly $3,046,462,063$ are covered. The first missed unit in this coordinate order is $8,923,714,801$. This only detects a failure of the restricted base pool. The $19,148,177$ uncovered units are the input for the second stage.

## Auxiliary-prime extension

For each surviving base unit $x$, seek **one** auxiliary prime $p$ among $31,37,41,43,47$ for which *every* nonzero value of $r\bmod p$ can be covered when $r\equiv x\bmod P$. This suffices because $M$ is the product of $P$ and these five primes. We never multiply together quartets from different tests. In particular no extra cross-multipliers can disrupt their congruences.

The admissible new quartets have three ordered base labels $a<b<c$ and one label $d=ep$ where $e\mid P$, all four pairwise coprime. The three base tests are
$$
 x\bmod a\in bcd S_a,\qquad
 x\bmod b\in acd S_b,\qquad
 x\bmod c\in abd S_c.
$$
For each passing quartet, retain the set
$$
 R_{a,b,c,d}(x)=\{abc\ell\bmod p:\ell\in S_d,\ abc\ell\equiv x\pmod e\}.
$$
The check modulo $e$ and the value modulo $p$ use the **same** $\ell$, including when $e=1$. Their conjunction is exactly the fourth local condition by CRT. Discard $x$ only if the union of these sets equals the full set of units modulo $p$. Inductively, a discarded $x$ certifies a quartet for every lift of $x$ to a unit of $M$, even when the quartet used depends on that lift. A retained $x$ can safely be passed to the next test because it makes no assumption about any other auxiliary coordinate.

| Auxiliary prime | Quartets tested for that prime | Base units remaining |
|---:|---:|---:|
| 31 | 44,857 | 97,839 |
| 37 | 40,716 | 5,230 |
| 41 | 40,716 | 437 |
| 43 | 40,716 | 28 |
| 47 | 36,728 | 0 |

Thus the finite cover is complete. The code indexes candidate quartets by the first two tests, uses a Boolean array for the third and retrieves the final set by $x\bmod e$. All decisions are exact integer operations. The largest four-label product is at most $1000^4$. Three labels multiply to at most $10^9$, and all scale products with offsets use 64 bits. Auxiliary masks need only 47 bits. The base table has $109,486,080$ cells. Its indices fit in 32 bits, and the much larger period $M$ does not appear as a table length.

## Reproduction and limitations

Run from this directory with Python 3.9+ and a C++17 compiler supporting the GCC or Clang integer bit builtins.

    bash cover.sh --audit

The [wrapper](cover.sh) regenerates the [label pool](cover_labels.py), builds the [integer certificate](cover.cpp), and compares the run with the [recorded counts](cover.txt). The optional audit uses the prior [word reconstruction](../next/diagonals.py) with the enlarged output filter to compute the actual inverse counts of a witness for every retained label, including labels unused by the cover. The verification found 3,420 offsets over 148 odd moduli, with longest reconstructed prefix 495. It also checks the first missed base class independently by modular inversion. None of the base quartets works there, and all 30 unit extensions modulo 31 are covered. The certificate requires around one GiB of memory. The C++ stage took around one minute in the development environment. No independent Lean verification is claimed.

A [separate inversion check](last28.py) uses the 28 surviving units extracted immediately after the scan at 43. To obtain the same list, print each element of the C++ vector `live` just after `live.resize(j)` when `p==43`, then sort numerically. This second check enumerates unordered quartets directly and tests each label by modular inversion. For each surviving unit it tests every lift individually. The earlier primes fail at least one lift each, whereas 47 covers all $28\cdot46=1288$ unit lifts. It shares the label generator and takes the survivor list as input, so it only cross-checks this last part of the calculation. Reproduce the [output](last28.txt) separately with

    python3 -B last28.py | diff -u last28.txt -

A degree-six attempt would require a fifth coprime odd label. The present auxiliary trick alone does not give one. In particular omitting one congruence and then trying to append its label to a successful quartet changes the multipliers in all four old congruences. For the typical question, even a higher fixed degree has normalized log width tending to zero in this family.
