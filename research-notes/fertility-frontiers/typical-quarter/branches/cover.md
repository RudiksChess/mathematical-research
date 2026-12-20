# Five donors without the primes 37, 41, 43 or 47

**Computational proof candidate for Rudik Rompich, prepared with OpenAI Codex.**

The [degree-five draft](../frontiers/cover.md) fixes the even donor at hare count two. Allowing an even composite donor, or choosing all five odd, preserves the degree and removes four primes from the coprimality assumption.

**Proposition.** Put $P=9704539845=9\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29$ and $M=15\cdot31P=4512611027925$. For all sufficiently large $n$ with no prime divisor at most 31,
$$
 |\mathcal J_n\cap[c n^5,C n^5]|
 \gg \frac{n^5}{(\log n)^{\delta_5}(\log\log n)^{3/2}},
 \quad \delta_5=h\log h-h+1,\quad h=4/\log5
$$
for some absolute $0<c<C$. In particular this covers all sufficiently large primes. The extension relative to the earlier statement concerns composite indices. The exponent is unchanged.

## Five independent congruences

Use [the donor construction](../next/typical.md) with offsets $S_a$ restricted to units. Generate labels at every modulus $a\mid 2M$ with $2\le a\le1000$. Select any five pairwise coprime counts $a_i$ with $A=\prod_i a_i$ and require
$$
 n\bmod a_i\in (A/a_i) S_{a_i}\pmod {a_i}\qquad(1\le i\le5).
$$
At most one modulus is even. When $a_i=2b$, $b$ odd, the condition modulo two holds automatically since $n$, each admissible offset and $A/a_i$ are odd. It suffices to test the condition modulo $b$, retaining the multiplier $A/a_i$ unchanged. When all five are odd there is no condition at two. In either case CRT gives $n\equiv\sum_i (A/a_i)D(V_i)\bmod A$ for the chosen donors $V_i$.

This is the exact congruence needed to perform five independent wraps. Fix one witness for each label. With $0\le k_i\le\lfloor n/(40A)\rfloor$ the remaining exponent of tight padding is
$$
 \frac{n-\sum_i(A/a_i)D(V_i)}{A}-2\sum_i k_i
 \ge \frac{3n}{4A}-\sum_i D(V_i)/a_i.
$$
It is at least two uniformly for large $n$ by finiteness. The [quartic construction and completion](../next/typical.md#from-a-cover-to-quartic-growth) give the whole box of products of five fixed progressions. Use the [fixed progression estimate](../../../../literature/where-to-go-next.md) as in the degree-five draft to conclude. The elementary prime-marker proof there also gives $\gg n^5/(\log n)^4$ without that estimate. The fact that wrapped words may cease to be donors in the original sense does not invalidate iteration. The unique final maximum and positive tortoise prefix are preserved, which suffice for the next wrap.

## Finite computation

First run the [existing base scan](../frontiers/cover.cpp) and its auxiliary test at 31. In its coordinates $x=n/2\bmod P$, this leaves 97,839 base units. Every discarded unit is handled by the donor of count two and four odd donors, uniformly over all nonzero residues at 31. The [driver](cover.sh) copies that program to a temporary file and replaces its loop exit with output of the surviving values of $2x\bmod P$ and an immediate return. This conversion to $n$ is necessary because the new patterns no longer reserve the factor two.

The [new solver](cover.cpp) works with residues of $n$ at the indicated base $B$. With auxiliary flag one it tries every eligible five-tuple of divisors of $2B$ omitting count two. Omitting that count can only leave extra survivors. With auxiliary flag 31 it tries all eligible five-tuples of divisors of $2B\cdot31$ whose product is divisible by 31, including tuples with count two. Sort that unique factor last. For the first four factors test membership directly modulo $\gcd(a_i,B)$. For the fifth record a bit at $(A/a_5)d\bmod31$ for every $d\in S_{a_5}$ passing $n\equiv (A/a_5)d\bmod\gcd(a_5,B)$. This retains the same offset for both tests. The union over tuples must contain all thirty nonzero residues to discharge a base class. Partial masks are discarded between stages, which can only weaken the cover.

| Base | Auxiliary | Classes entering | Tuples | Classes remaining |
|---|---:|---:|---:|---:|
| $P$ | 1 | 97,839 | 63,640 | 13,715 |
| $P$ | 31 | 13,715 | 335,475 | 39 |
| $3P$ | 1 | 117 | 92,983 | 51 |
| $3P$ | 31 | 51 | 460,815 | 1 |
| $15P$ | 1 | 5 | 168,056 | 0 |

The extensions multiply the base by an existing prime $k\in\{3,5\}$. Every surviving $x\bmod B$ has exactly the $k$ unit lifts $x+jB$ for $0\le j<k$. The last five all pass without any additional prime. All pattern products, scaled offsets and periods fit signed 64-bit integers. At most 460,815 patterns occur in any pass, so even four tables of 1000 entries per pattern fit signed 32-bit indexing.

## Checks and limits

From this directory run the following with Python 3.9+ and C++17. Allow around one GiB of memory for the first stage. The [transcript](cover.txt) records the cover. The optional audit reconstructs one actual word per label and checks both inverse recurrences, giving 3,584 offsets over 212 moduli with longest prefix 487.

    set -o pipefail
    bash cover.sh | diff -u cover.txt -
    python3 -B cover_labels.py --audit

An independent [base calculation](cover_base.cpp) uses integer coordinates rather than mixed-radix ranks. It represents a unit by its residue modulo $P/29$ and a bit modulo 29. For every quintet it merges local conditions by ordinary successive CRT and marks the resulting arithmetic progression. The full set of 83,778 quintets at $2P$ leaves 2,650,327 of 3,065,610,240 units uncovered, compared with 19,148,177 for the restricted base calculation. This check uses about 1.3 GiB and shares the label generator. It measures the enlargement of the base cover independently of the auxiliary stages.

    work=$(mktemp -d)
    c++ -O3 -std=c++17 cover_base.cpp -o "$work/direct"
    python3 -B cover_labels.py | "$work/direct"

The proof still imports the first two stages of the earlier scan. The separate base calculation does not independently validate those auxiliary masks. Neither computation estimates the typical quarter or establishes degree six.
