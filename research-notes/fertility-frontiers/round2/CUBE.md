# Cubic construction for hare

**Claim.** For each fixed $k\ge2$, every positive integer $f$ admits a $k$-uniform hare witness of length $O_k(f^{1/3})$. This written argument depends on the cut-series identities in [the square-root note](../SHORT_HARE.md) and on the original uniformization theorem. Independent review and novelty checks remain open.

## Three operations and two corrections

Write $z=1/(1-t)$. We use the following operations on a nonempty word of cut series $G$, each preserving the upper bound two on multiplicities by introducing fresh symbols.

1. Append a new maximum, replacing $G$ by $z(G-G(0))/t$.
2. Add $d$ symbols to multiply by $z^d$ whenever $d=0$ or $d\ge2$.
3. Add four symbols to multiply by $z^3(1+t^2z)$.

Fix an odd integer $q\ge5$. Start with a singleton of series $z^2$, apply operation 2 with $d=q-5$, and apply operation 3 once. This produces a word of length $q$ with series $z^q(1+t^2 z)$. After appending a maximum, the coefficients of $1,t,t^2$ are
$$
q,\qquad D=\frac{q(q+3)}2+1,\qquad E=\frac{q(q^2+6q+11)}6+q+2.
$$
Indeed, prior to appending the maximum the coefficients through degree three were $1,q,\binom{q+1}2+1,\binom{q+2}3+q+1$. In particular $D\equiv1\pmod q$.

Choose $h\ge0$, $b\ge 3h+2$, $c\ge2$. Use operation 2 with $d=b-3h$ and operation 3 exactly $h$ times. The multiplier is $z^b(1+t^2z)^h$. Append a maximum, multiply by $z^c$, and append one last maximum. The word has length $q+b+c+h+3$. Its fertility is the previous second coefficient plus $(1+c)$ times the previous first coefficient, where both are taken immediately after applying the multiplier. Thus the count equals
$$
E+(b+c+1)D+q\left(\frac{b(b+3)}2+bc+h\right)
=M(b+c)-q\frac{c(c+3)}2+qh,
$$
where $M(v)=E+(v+1)D+qv(v+3)/2$.

## Choosing the parameters

For $f\ge80^3$, take $q$ to be the largest odd integer at most $f^{1/3}/16$, hence $q\ge5$ and $q=\Theta(f^{1/3})$. Pick the least nonnegative integer $v$ satisfying
$$
v\equiv f-E-D\pmod q,\qquad M(v)\ge f .
$$
Then $M(v)-f$ is divisible by $q$. Since $M(80q)<4096q^3\le f$ we have $v>80q$. For the inequality one may use $E\le q^3$, $D\le q^2$ for $q\ge5$, which give $M(80q)\le(1+81+3200+24)q^3$. Conversely $M(v-q)<f$ implies $v<q+\sqrt{2f/q}=O(f^{1/3})$.

Set
$$
r=(M(v)-f)/q,\qquad
c=\min\{j\ge2:j(j+3)/2\ge r\},\qquad
h=c(c+3)/2-r,\qquad b=v-c.
$$
The previous congruent value gives
$$
0\le r<\frac{M(v)-M(v-q)}q=q(v+3)+1.
$$
Since $v>80q\ge400$, we have $2r<v^2/25$. Hence $c\le\sqrt{2r}+2<v/5+2$. If $c=2$ then $h\le5$. Otherwise $h\le c$ by minimality of $c$. Thus $b\ge3h+2$ in either case. These choices give exactly $f$ with length $O(f^{1/3})$. Any exceptional small $f$ has a seed by the earlier construction. Uniformization increases length by at most a constant factor depending on $k$.

The first correction ensures a free choice of residue class modulo $q$. The second fills the gap between consecutive quadratic values. The construction applies equally to prime and composite $f$.

Run `python3 cube.py` with the companion `short_hare.py` in the parent folder. The implementation first tries larger odd choices of $q$ for shorter practical witnesses, then the guaranteed choice. Use `python3 cube.py 100003 --count` to obtain an 89-letter seed and recompute its count independently. Large independent counts may exceed the recursion limit. This is an existence and size argument, with no claim of optimality or a comparable bound for tortoise.
