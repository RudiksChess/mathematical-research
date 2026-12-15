# A finite congruence cover for tortoise alone

**Computer-assisted claim.** For every integer $N\ge222576559$ coprime
to $15437822400$, in particular for every prime above that threshold,
there is a word of multiplicity at most two with tortoise count $N$ and
length at most $N/200+7459$. A double-occurrence target of tortoise
count $N$ therefore has length at most $N/100+14924$.

This is a uniform constant-factor improvement for this construction,
not a sublinear bound. It does not control the hare count.

## Recipes

Write $C_j(W)$ for the tortoise count summed multiplicatively over
weak cuts into $j+1$ words. Thus $C_0=T$ and $C_1=D_T$. Write
$G_W=\sum C_j(W)t^j$ and $z=(1-t)^{-1}$. All recipe outputs have a
unique terminal maximum.

1. A singleton has series $z^2$.
2. Given two words $A,B$, relabel separately so every letter of $A$
   exceeds every letter of $B$, and append a fresh maximum to $AB$.
   This multiplies the series. Every positive factor must separate
   at $A|B$ because an interval crossing the boundary would end below
   its maximum. Separating after the final nonempty left factor gives
   $G_{AB}=(t/z)G_A G_B$. Appending the fresh maximum uses the lift
   formula below and cancels $t/z$.
3. A shift of size $k\ge0$ followed by a lift takes $G$ to
   $z(z^kG-G(0))/t$. Each pair of shift positions is a wrapper $xWy$
   with $x<y$ above $W$, using rule 2 with singleton $x$. For an odd
   shift, first repeat the unique terminal maximum, which multiplies
   the tortoise series by $z$. Indeed if the repeated maxima lie together
   the last nonempty factor has the same count as on deleting the last
   maximum. If separate, the last factor is a singleton. Splitting
   according as this last singleton is separate gives the multiplier
   $1+tz=z$. Finally append a fresh maximum. Removing it from the
   last nonempty factor and using the inverse recurrence adds one weak
   cut, with arbitrary trailing empty factors. The lift formula follows.

The repetition identity can also be read from $G_{AvBv}=G_{Av}G_B$
for $B$ empty. Explicitly, for $k+1$ slots the cuts where both maxima
share a slot correspond to the $k+1$-slot cuts before repetition. The
cuts where the second maximum alone occupies a later slot correspond
to all cuts before repetition with $1$ through $k$ slots, with the
additional slot holding just the second maximum and the remaining
slots empty.

## The finite check

The program finite_cover.py generates recipe trees. Only the following
certificate matters. For every recipe retained in the final table,
recompute from the leaves its length $n$, $q=T$ and $d=D_T$.
Check that
$$
 200\le q\le30000,\quad q\mid15437822400,\quad
 d\le222576559,\quad n+1-\lfloor d/q\rfloor\le7459.
$$
The recomputation uses the degree-$i$ coefficient of the shifted lift
$$
 \sum_{j=0}^{i+1}\binom{k+i+1-j}{k}C_j(W)-C_0(W),
$$
directly, without relying on the precision or pruning of the generator.
The resulting table contains 43,880 distinct pairs $(q,d\bmod q)$ on
789 moduli. No claim of exhaustive generation is needed.

Check coverage of the reduced residues by introducing successively
the pairwise coprime factors $64,81,25,49,11,13,17$. Starting at
modulus one with residue zero, extend each survivor modulo $m$ to
the residues $x+jm$ modulo $ma$ for $0\le j<a$. Keep only units
and remove those satisfying $x+jm\equiv d\pmod q$ for a row whose
modulus $q$ divides $ma$ but did not divide $m$. The earlier exclusions
persist under extension, so this induction is exhaustive.

| Modulus | Survivors |
|---:|---:|
| 64 | 32 |
| 5184 | 1210 |
| 129600 | 6324 |
| 6350400 | 7577 |
| 69854400 | 832 |
| 908107200 | 6 |
| 15437822400 | 0 |

For $N$ as in the claim, select a covering row and use
$k=(N-d)/q\ge0$ in rule 3. The count becomes $d+kq=N$ and the
length is $n+1+k\le N/200+7459$. The standard completion
$xWxCyy$ with tight $C$ carrying the missing singletons and an
optional extra doubled minimum has tortoise count $T(W)$ and at
most $2|W|+6$ positions, by the separated-maximum and forced-cut
rules.

## Arbitrary integers

For unrestricted $N$, write $N=uv$ with $u$ supported on the prime
divisors of $15437822400$ and $v$ coprime to that modulus. Build $v$
as above if large. For smaller $v$ use a tight word of length $v-1$
followed by a fresh maximum, or a singleton for $v=1$. For each prime
factor of $u$ with multiplicity, join its corresponding tight-lift
word by rule 2. The added length is $O(\log N)$ since the primes are
bounded by 17. Thus for every positive integer $N$ the resulting
double-occurrence length is at most $N/100+O(\log(2N))$.

Run `python3 finite_cover.py` with assertions enabled. The final test
also constructs 30 examples from the table and verifies their counts
by direct inverse cuts before and after completion.
