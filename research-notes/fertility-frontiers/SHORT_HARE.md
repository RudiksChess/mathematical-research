# A square-root upper bound for hare witnesses

Research note, pending review and priority checks. We use the [uniform-word manuscript](https://github.com/RudiksChess/stack-sorting-fertility) for the definition of the hare map, the root identity, and the multiplicity-completion lemma.

**Claim.** For each fixed $k\ge 2$, every positive integer $f$ occurs as a hare fertility of a $k$-uniform word of length $O_k(\sqrt f)$. The construction below first produces a word of length $\tfrac32\sqrt f + O(f^{1/4})$ with each letter appearing at most twice. This improves the original linear upper bound for hare. The logarithmic-length question remains open.

## Cut series

Let $H$ be hare fertility and $C_j(W)$ the sum of products of $H$ over ordered factorizations into $j+1$ pieces, with empty pieces allowed. Write
$$G_W(t)=\sum_{j\ge0} C_j(W)t^j,\qquad z=(1-t)^{-1}.$$
All series are formal. For nonempty words $P,W$ with every letter of $P$ above every letter of $W$,
$$G_{PW}=t(1-t)G_P G_W.$$
Indeed no positive-weight piece crosses the boundary, as outputs end in a maximum. Place the boundary immediately after the last nonempty piece of $P$. The series for cuts of $P$ with no trailing empty pieces is $(1-t)G_P$, since unrestricted trailing empties contribute $z$. The next cut contributes $t$, and the factorization of $W$ may have leading empty pieces.

For a fresh maximum $m$, classify the last nonempty piece and then allow trailing empties. The root identities $H(Um)=C_1(U)$ and $H(Umm)=C_2(U)$ yield
$$
G_{Wm}=z\frac{G_W-C_0(W)}{t},\qquad
G_{Wmm}=z\frac{G_W-C_0(W)-t C_1(W)}{t^2}+tzG_{Wm}.
$$
More explicitly, if the final nonempty piece is $Um$ and has $i$ preceding pieces, combining those with the two factors of $U$ sums to $C_{i+1}(W)$. For $Umm$ this becomes $C_{i+2}(W)$. If the last two copies belong to distinct pieces, the final piece is the singleton $m$, and the preceding pieces factor $Wm$, giving the second term.

A run of $a$ equal letters has series $z^{a+1}$ by weak compositions. For $x<y$ both above $W$, the formulas give
$$
G_{x^a W y}=z^{a+1}G_W.
$$
Thus we may multiply by $z^b$ for any $b\ge2$ using $a=1,2$, at a cost of $b$ symbols. Fresh letters are used at each step.

For $x<y<m$ above $W$, put $Y=yxW$. Then $G_Y=t^2z^2G_W$ and $G_{Ym}=tz^3G_W$, so
$$
G_{yxWmm}=(z^3+t^2z^4)G_W=z^3(1+t^2z)G_W.
$$
This is the key correction term. The ternary cut at the doubled maximum makes this calculation specific to hare.

## Realizing a quadratic with a tunable remainder

For integers $s\ge0$ and $q\ge3s+2$, start with a word of series $z^{q-3s}$. This is possible by taking a singleton or a double letter and applying the $z^2$ operation repeatedly. Apply the correction operation $s$ times to produce $W$ of length $q+s-1$ with
$$
G_W=z^q(1+t^2z)^s,\qquad (C_0,C_1,C_2)(W)=\left(1,q,\tfrac{q(q+1)}2+s\right).
$$
Append a fresh maximum, multiply the resulting series by $z^b$ for $b\ge2$, and append another fresh maximum. The final word has length $q+s+b+1$ and fertility
$$
f=\frac{q(q+3)}{2}+bq+s.
$$

## Choosing the parameters

Take $N=\lceil\sqrt f\rceil+1$, $D=N^2-f$, and let $u$ be the least integer strictly above $\sqrt D$ with $N-u$ odd. Set
$$
q=N-u,\qquad s=u^2-D,\qquad b=N+u-(q+3)/2.
$$
These give $q(N+u)+s=f$. As $D<4N$ and $u\le\sqrt D+2$, we have $u=O(\sqrt N)$ and $0<s\le4\sqrt D+4=O(\sqrt N)$. Hence $q=N+O(\sqrt N)$, $b=N/2+O(\sqrt N)$, and both $q\ge3s+2$ and $b\ge2$ hold for all sufficiently large $f$. This proves the claimed asymptotic length. For any remaining $f\ge2$ a series $z^f$ followed by a fresh maximum suffices, and a singleton handles one.

For seed length $L$, the original multiplicity completion yields length at most $k(k+1)(L+1)$, since at most $L$ letters require completion. This proves the uniform bound.

## Reproduction

Run `python3 short_hare.py` for finite tests or `python3 short_hare.py 509 --count` to inspect an example. Add `-k 2` to request uniform completion. The optional independent count uses the binary first-maximum recurrence and is intended for small words. For small $f$ the script also tries alternate odd values of $q$ before using the linear fallback. No formal verification or novelty claim is made here.
