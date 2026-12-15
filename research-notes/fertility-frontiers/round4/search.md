# A finite search for the first prime on the diagonal

**Result conditional on the written reductions and the finite computation.**
Through 283 the only prime values of $H=T$ on double-occurrence targets
are 223, 233 and 283. The [explicit witnesses](targets.py) have separate
Lean certificates. These establish existence without using any search
bound. The exclusions below remain a computational proof for review.

## Bounding the search length

Use the [prime reduction](../round3/prime.md) for the three-block case. For each prime $p$ it suffices
to search the following nonempty words of length $n$.

* **Middle.** Multiplicities at most two, $H(U)>0$ and $D_H(U)=T(U)=p$.
* **Root.** A double-occurrence word $X$ with at most two maximal
  hare-positive blocks and $H(Xmm)=T(Xmm)=p$ for a fresh maximum $m$.

The reduction sends the three-block case to the middle test.
Write $\delta$ for strict ascents minus strict descents. We show that both tests require
$$p\ge 8n-4.$$

For a nonempty hare-positive word $W$ of multiplicities at most two, put
$e=|W|-1+\delta(W)$, $R=e-3\delta(W)/2=|W|-1-\delta(W)/2\ge0$.
Let $b(W)$ count interior binary cuts with weight the product of the
two hare counts. We claim
$$ b(W)\ge 2^{\delta(W)}R(W). \tag{1} $$
The [balance bound](../round3/BalanceBound.lean) also gives
$H(W)\ge2^{\delta(W)}$ (trivial for negative balance).

Induct on length. Constant words satisfy equality. Write the remaining
words as $W=Zm^a$, $a=1,2$, with $Z$ nonempty below $m$. Let $B_i$
be the $r$ maximal positive blocks of $Z$, $h_i=H(B_i)$, $P=\prod_i h_i$,
$\Delta=\sum_i\delta(B_i)$ and $S=\sum_i R(B_i)$. The
[canonical partition](../round2/overlap-cut.md) forces every positive
decomposition to refine these blocks. Hence the weighted nonempty
cut counts satisfy
$$ N_r(Z)=P\ge2^\Delta,\qquad
 N_{r+1}(Z)=\sum_i b(B_i)P/h_i\ge2^\Delta S.$$
All block boundaries descend. Thus $\delta(W)=\Delta+2-r$ and
$R(W)=S+a+1-3(2-r)/2$. The cut identities of the prime reduction give
$b(Zm)=N_1+2N_2+N_3$ and $b(Zmm)=3N_1+4N_2+3N_3+N_4$.
Keeping just the two displayed terms proves (1) in all possible cases.

| $a$ | $r$ | lower bound on $b(W)/2^\Delta$ | required |
|---:|---:|---:|---:|
| 1 | 1 | $1+2S$ | $1+2S$ |
| 1 | 2 | $2+S$ | $2+S$ |
| 2 | 1 | $3+4S$ | $3+2S$ |
| 2 | 2 | $4+3S$ | $3+S$ |
| 2 | 3 | $3+S$ | $(4.5+S)/2$ |

For the middle test, $D_H(U)=2H(U)+b(U)\ge2^\delta(n+1-\delta/2)$.
For two root blocks $A,B$, put $\delta=\delta(Xmm)=\delta(A)+\delta(B)$.
Then $p=3H(A)H(B)+b(A)H(B)+H(A)b(B)$ gives the same lower bound.
For one root block put $d=\delta(X)=\delta(Xmm)-1$. Then
$p\ge3H(X)+3b(X)\ge3\cdot2^d(n-d/2)$.

In all cases the [tortoise bound](balance-three.md) rules out balance
zero and gives $p\le m$ at balance one and $p\le2m$ at balance two,
where $m$ here denotes target length. For the middle or two-block
test the hare bounds at these balances are $2n+1$ and $4n$.
They contradict the tortoise bounds since the middle length is $n$
and the two-block length is $n+2$ with $n\ge4$ (a doubled pair alone
has one block). In the one-block root case the corresponding bounds
are $3n$ and $6n-3$, again impossible since $n\ge2$.

Thus the target balance is at least three. For the middle and two-block
tests $2^\delta(n+1-\delta/2)$ increases with $\delta$ up to $n$ and
is at least $8n-4$. For one root block $d\ge2$ gives at least
$12(n-1)\ge8n-4$ since $d\le n-1$.

Thus $p\le283$ needs only $n\le35$. This bound is on the reduced word,
not necessarily the length after completion.

## Recording exactly the information needed

For either map use $G=\sum_{j\ge0}C_j t^j$ counting weak cuts into
$j+1$ pieces. Put $z=(1-t)^{-1}$ and store $B=(1-t)G$. For a nonempty
word, $B$ forbids trailing empty slots. Its coefficient of $t^j$ is
$\sum_{r\ge1}\binom{j}{r-1}N_r$ by choosing slots for all but the last
nonempty piece. Its valuation $v$ is the minimum number of positive
pieces minus one. From $v$ onward its entries are positive and
nondecreasing. Prefix sums recover $C_j$. A singleton has $B=z$,
a constant pair $B=z^2$.

Use the [hare](../SHORT_HARE.md) and [tortoise](../TORTOISE.md) cut
identities, separately on the respective components of a pair of series.

* A single fresh maximum appended to $A$ gives $S(A)$ with entry
  $C_{j+1}(A)$ at $j$. Set $S(\epsilon)=z$.
* Two consecutive fresh maxima appended to nonempty $A$ give hare
  entries $C_{j+2}(A)+\sum_{i=1}^j C_i(A)$ and tortoise series $zS(A)$.
* For $AmDm$ with $D$ nonempty and $A,D$ below $m$, the hare series is
  $t S(A)S(D)$, since no positive piece can cross the first maximum
  into $D$. Tortoise gives $z S(A)B(D)$ by the separated-maximum identity.
* If a nonempty suffix follows the last maximum, both series are $t$
  times the product for the two parts. A piece crossing the boundary
  would end below its maximum.

These rules exhaust the decomposition at the global maximum. All
letters below that maximum may be relabeled by separate increasing
injections in the two parts. For parts with $i,j$ eligible singleton
letters, identify any $u$ pairs in increasing order, $0\le u\le\min(i,j)$.
Interleave unmatched letters in each intervening gap. This realizes
exactly the possible counts $i+j-2u$ of remaining singletons, without
changing either series. No already doubled letter may be identified.
For a head ending at the global maximum reserve this maximum until after
the suffix join, adding one singleton back exactly when it was unique.
The mask stores all possible counts as bits, with bit zero indicating
a double-occurrence realization. Any future join can use any recorded
count, so union of these masks loses no relevant information.

## Safe truncation

Fix cap $L$ and search depth $D$. Store the valuation and at most $L$
positive entries, stopping before the first entry above $L$. A discarded
large entry cannot become small under any operation, since products
have positive leading factors and all sums are nonnegative. Beyond
$L$ positive entries, the first prefix sum, convolution or multiplication
by $z$ already exceeds $L$. The tests also query prefix sums only.
The following necessary conditions permit further pruning.

1. The sum of the first two positive hare entries is at most $L$.
   The middle test needs $C_1$ at valuation zero, the root test $C_2$
   at valuation at most one. Each operation preserves or increases
   both positive entries relative to their starting position, by
   prefix sums or convolution with a positive leading coefficient.
2. The leading tortoise entry is one, prime, or its sum with the next
   entry is at most $L$. Indeed a composite leading entry remains a
   multiple of itself until a single lift at valuation zero replaces
   it by at least the sum of the first two entries. A prime answer
   requires such a change, since the tortoise target is $C_0$ or
   $C_1$, the latter itself either leading or a sum of two entries.
3. Either valuation on a word of length $n$ is at most $D-n+1$.
   It must end at most one, and can decrease by at most one per added
   letter. In particular a double lift spends two letters. The
   separated-maximum join uses a valuation offset of one for hare and
   zero for tortoise after lifting the parts indicated above.

[The C++ program](search.cpp) caches series by index, applying these
bounds also before expensive products. The sorted inner loop stops
when even the first hare operand's two-entry sum times the second
operand's leading entry is too large. The other product tests use the
first two terms of convolution, including the additional leading
term when multiplying by $z$. The code permits $2\le L\le1000$ and
$1\le D\le60$ for integer and mask safety.

## Results and verification

Run the [replay](verify.sh). The [log](search-results.txt) gives length,
number of retained series pairs, middle hits and root hits. The extra
lines give test, length, prime, leading hare entry and singleton mask.
Hits count states, not words. The middle hits are $(23,223),(24,233)$
and $(29,283)$. The sole root hit is $(24,233)$.

[Direct checks](check_series.py) build the two forward histograms of
every normalized input of multiplicity at most two through length
seven. They compare both series and every mask with the [Python
enumerator](series.py), with and without the numerical filters, and
check (1) directly. The replay also compares Python and C++ state
totals at cap 53 through length 13. These checks support the algorithm.
Only the three affirmative examples have Lean certificates.
