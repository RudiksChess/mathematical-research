# Separating the unique code of count two

**Rudik Rompich · strengthening for review**

With [the prefix-count notation](capacity.md), the proposed bound improves to
$$
 U_{\le B}(y)\ll(1+\log y) B^{5/3-\eta}
$$
for some absolute $\eta>0$. In particular, witnesses with $H(Y)\le p^{3/5}$ have a power saving. The proof changes only [the catalogue estimate](capacity.md#1-a-uniform-estimate-on-all-spare-codes).

## 1. Refine the local estimates

In the retained catalogue the unique code of count two is the ordinary lift of a singleton. Indeed the bound $5d/2+n-j$ is at least $5/2$ for $d>0$, and at least three when $d=0,n\ge3$. At $d=0,n=2$ the second mode is omitted as before.

All other spare codes have derivative ratio at least $14/5$. In type $(1,1)$ the input, unless a singleton, has $D/H\ge5/2$ by the earlier spare estimate, the double leaf ratio three and the full binary and ternary joins with ratios at least four and five. The nonempty cut expansion gives $E\ge3D-3H$, so the output ratio is $1+E/D\ge14/5$. For type $(2,1)$ the same expansion gives $D+F\ge2E$, hence output ratio at least three. For type $(2,2)$ the product of the two block series is $z^4\sum_{i\ge0}a_i(uz)^i$ with $a_i\ge0$. Thus $D-H=3a_0+a_1$ and $E=10a_0+5a_1+a_2$, giving output ratio at least $10/3$.

With $q$ copies of the count-two child among $d$ children put
$$
 m=\tfrac52 q+\tfrac{14}5(d-q)+n-j .
$$
A first lift costs at least $m$ times the product of child counts. When the second mode is allowed, the two-lift count divided by the first-lift count is $E/D$ on the input, with $D/H\ge m$. This ratio is at least $3-3/m$. Consequently it is at least $9/5$ if $d>0$ and at least two if $d=0$, since $n=2$ is excluded from this second mode. At $\tau=8/3$ we can therefore charge the second mode at most $0.21$ times the first-mode bound for $d>0$, and $0.16$ for $d=0$.

## 2. Sum by multiplicity

Induct on height with total activity bound $x=3/2$ for weights $H^{-\tau}$. At any nonempty height cutoff the unique count-two code is present. Its weight lies strictly between $0.157$ and $a=0.158$. The remaining sum is at most $z_0=1.343$, and each remaining activity is at most $3^{-\tau}<c=1/18$. Thus the total product weight of child multisets with parameters $d,q$ is bounded by
$$
 a^q [t^{d-q}]\,(1-ct)^{-z_0/c}
$$
by the logarithm comparison in [the first certificate](capacity.md). This also holds for an empty preceding list. Multiply by $m^{-\tau}$ and the sum of the allowed mode charges.

The [exact check](sharp.py) sums the resulting expression for $d<24$, $n<N=16385$. It rounds each inverse power upward in units of $10^{-14}$ by checking cubes against integer powers, using floating point only to suggest a starting integer. Prefix sums on each class of $10m$ modulo ten add all the allowed $j$. An unavailable second mode is removed at the last $j$ before charging. The [finite contribution](sharp.txt) is below $1.482268$.

For the tails return to the unsplit multiset bound $M_d=[t^d]\,(1-at)^{-x/a}$ on the actual child activities. The sums of $M_d,dM_d$ are bounded respectively by $S_0=(1-a)^{-10}$ and $S_1=xS_0/(1-a)$. As $1.21(4/3)^\tau<3$, $m\ge3n/4$, and $(N-1)^{-2/3}\le1/640$, integrating the decreasing powers of $n$ from $N-1$ bounds the $n\ge N$ tail by
$$
 \frac3{640}\left[(S_0+S_1/2)\frac3{5(N-1)}+\frac38 S_0\right]<0.009816 .
$$
For $d\ge24,n<N$ use $M_{24+i}\le M_{24}4^{-i}$ and $m^{-\tau}\le1$, yielding at most
$$
 1.21 N M_{24}\left[(1+12+N/4)\frac43+\frac29\right]<0.000129.
$$
The full majorant is below $1.492213<3/2$. This proves the induction. All activity and mode inequalities used for rounding have strict slack. As in the previous proof, the sum is continuous near $8/3$ by summable domination of both tails down to $5/2$ with the fixed multiset bounds. Thus the induction works at $8/3-\eta$ for some $\eta>0$. Applying [the prime-count argument](capacity.md#2-from-codes-to-primes) gives the stated bound and $O_\beta(y^{(5/3-\eta)\beta})$ at each moving cutoff $p^\beta$, $0<\beta\le3/5$.
