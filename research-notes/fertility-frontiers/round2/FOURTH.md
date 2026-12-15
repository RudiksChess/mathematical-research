# Fourth-root witnesses for hare

**Claim.** For fixed $k\ge2$ every sufficiently large $f$ occurs as the hare fertility of a $k$-uniform word of length $O_k(f^{1/4})$. The finite remaining cases are covered by the original uniform spectra theorem. This is a proposed written proof awaiting independent review and priority checks.

We use the transformations of [the square-root note](../SHORT_HARE.md) and the two final lifts from [the cubic construction](CUBE.md). The additional ingredient is elementary multiplicative coverage in a short interval of residues.

## Two small digits

For every sufficiently large prime $q$ and every $f$, there exist $a,b$ in $[0,(q-2)/3]$ with
$$ab\equiv f\pmod q,\qquad a+b\not\equiv0\pmod q.$$
If $q\mid f$, take $0,1$. Otherwise put $I=\{1,\dots,\lfloor(q-2)/3\rfloor\}$. We show $I$ meets the graph $xy=f$ in both coordinates by elementary Fourier analysis.

Write $e(t)=\exp(2\pi i t/q)$ and $K(r,s)=\sum_{x\ne 0}e(rx+s/x)$ over the field of $q$ elements. Orthogonality gives
$$
\sum_{r,s}|K(r,s)|^4=q^2\#\{(x,y,u,v):x+y=u+v,\ x^{-1}+y^{-1}=u^{-1}+v^{-1}\},
$$
with all four variables nonzero. A nonzero sum determines the common product $xy=uv$ by the second equation, giving at most two ordered pairs $(u,v)$ per $(x,y)$. The zero-sum case gives $(q-1)^2$ quadruples. Thus the moment is at most $3q^2(q-1)^2$. Every nonzero frequency pair has an orbit of $q-1$ pairs $(\lambda r,s/\lambda)$ with identical sum by substitution. Hence $|K(r,s)|=O(q^{3/4})$ away from $(0,0)$.

For $\widehat I(r)=\sum_{x\in I} e(-rx)$ the geometric sum gives $|\widehat I(r)|\le q/(2|r|)$ using symmetric nonzero residues, whence $\sum_r |\widehat I(r)|=O(q\log q)$. Fourier inversion therefore gives
$$
\sum_{x\ne 0}1_I(x)1_I(f/x)=q^{-2}\sum_{r,s}\widehat I(r)\widehat I(s) K(r,sf)
= (q-1)|I|^2/q^2+O(q^{3/4}\log^2 q).
$$
The main term is asymptotic to $q/9$, proving positivity eventually, uniformly in the nonzero residue. Such a pair has $0<a+b<q$.

## The construction

For $i=a,b$, start with series $z^{q-3i}$, use $i$ corrections to obtain $z^q(1+t^2z)^i$, then append a fresh maximum. The resulting word has length $q+i$, with first three coefficients
$$
q,\quad D_i= q(q+3)/2+i,\quad E_i=q(q^2+6q+11)/6+(q+2)i.
$$
Relabel the first word above the second preserving order internally, concatenate, and append a new maximum. The cut series becomes the product of their series by the separated boundary and single-maximum identities. Its first three coefficients are
$$
Q=q^2,\qquad D=q(D_a+D_b),\qquad E=q(E_a+E_b)+D_aD_b.
$$
In particular $E\equiv f\pmod q$ and $D/q\equiv a+b\not\equiv0\pmod q$.

Using the last two lifts of the cubic construction, multiply by $z^B(1+t^2z)^h$, append a maximum, multiply by $z^c$, and append a maximum. The length is $2q+a+b+B+h+c+3$. The count equals
$$
M(B+c)-Q\,c(c+3)/2+Qh,\qquad M(v)=E+(v+1)D+Qv(v+3)/2.
$$
We need $B\ge3h+2$ and $c\ge2$.

By Bertrand's postulate, for sufficiently large $f$ choose a prime $q\in[f^{1/4}/32,f^{1/4}/16]$. For example apply it to $\lfloor f^{1/4}/32\rfloor$ and use strict inequalities. Take the least nonnegative $v$ satisfying $M(v)\ge f$ and
$$
v+1\equiv ((f-E)/q)(D/q)^{-1}\pmod q.
$$
Then $M(v)\equiv f\pmod{Q}$. For $q\ge5$, $D_i\le q^2$, $E_i\le q^3$ directly, hence $D\le2q^3$ and $E\le3q^4$. Consequently $M(80q)<16^4 q^4\le f$, giving $v>80q$. Also $M(v-q)<f$ implies $v<q+\sqrt{2f/Q}=O(f^{1/4})$.

Take
$$
r=(M(v)-f)/Q,\qquad c=\min\{j\ge2:j(j+3)/2\ge r\},\qquad h=c(c+3)/2-r,\qquad B=v-c.
$$
We have
$$
0\le r<qD/Q+q(v+(3-q)/2)\le q(v+2q+2).
$$
Thus $2r<v^2/25$ and $c\le\sqrt{2r}+2<v/5+2$. By minimality $h\le c$ for $c>2$, and $h\le5$ otherwise. Therefore $B\ge3h+2$. This realizes exactly $f$ with all multiplicities at most two and length $O(f^{1/4})$. The original multiplicity-completion lemma yields the desired $k$-uniform witnesses.

Run `python3 fourth.py` with `cube.py` beside it and `short_hare.py` in the parent folder. The script also tries larger primes up to $f^{1/4}$ to shorten examples, and falls back to earlier constructions when no suitable parameters occur. Each accepted construction has the same asymptotic bound, since all smaller primes than the guaranteed one are tried later. Use `python3 fourth.py 10000019 --count` for a 200-letter seed. The independent counter is intended for small instances.
