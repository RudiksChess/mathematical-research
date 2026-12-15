# Explicit subpolynomial growth when multiplicity may vary

This note refines [the general hare argument](GENERAL_HARE.md). Write $L_*(f)$ for the shortest length of a word of hare fertility $f$ uniform at **some** multiplicity at least two. Then, as $f$ tends to infinity,
$$
L_*(f)\le\exp\!\left(O\big((\log f)^{2/3}(\log\log f)^{1/3}\big)\right).
$$
One can choose the multiplicity of order $(\log f/\log\log f)^{1/3}$. The claim concerns a varying multiplicity. It does not improve the exponent at fixed multiplicity.

## Quantitative box

Use the notation and constructions of GENERAL_HARE.md. We maintain a box at stage $m$ with center coefficients $a_i$ satisfying
$$
1/i!\le a_i\le 2^i/i!,\qquad i a_i\le2a_{i-1},\qquad a_0=1,
$$
half-width $\eta_m N^i$ in component $i$, and $\eta_m\le1/m!$. The scale requirement is $N\ge C^m\eta_m^{-2}$, with a sufficiently large absolute constant $C$. For $m=1$ use $a_1=1,\eta_1=1/4$.

For $m\ge2$ put
$$
\delta=(10^4m^2)^{-1},\qquad \Delta=(10m^2)^{-1},\qquad
b_i=\delta^i a'_i\quad(0\le i<m),\qquad T(u)=\sum_{i<m}b_i u^i,
$$
where primes denote the preceding box. Take the new center to be $E=[e^u T]_{\le m}$. Its coefficients dominate $1/i!$. The coefficientwise inequality $T'\le 2\delta T$ gives $i a_i\le(1+2\delta)a_{i-1}$, as required. In particular $b_i\le2\delta b_{i-1}$.
Set
$$
\rho=\eta_{m-1}\delta^{m-1}/100,\qquad
\gamma=\rho/100,\qquad \eta_m=\gamma b_{m-1}/100.
$$
Then $b_i\ge b_{m-1}\ge100\rho$ and $\eta_m\le1/m!$. Also
$$
\eta_m\ge\eta_{m-1}\delta^{2(m-1)}/(10^6(m-1)!),
\qquad \log(1/\eta_m)=O(m^2\log(2m)).
$$
The stated scale requirement implies $\delta N\ge C^{m-1}\eta_{m-1}^{-2}$.

Let $H=A(u/N)$ for any target in this new box, let $B=xN$ and let $P$ be the first-stage multiplier with $0\le h_j\le N$. For $|x-1|\le2\gamma$, put $V=(A/P)(u/N)$. Through degree $m$, uniformly in these ranges,
$$
V=H e^{-xu}+O(1/N),
$$
where coefficient errors have an absolute constant. To see this, use the sum of absolute coefficients as norm, with truncation at degree $m$. At radius $1/4$ the nonnegative recurrence for $R_j$ gives $R_j(1/4)\le2$ by induction, as $z\sum_{a\ge1}t^{a+1}=1/9$ there. In fact $R_j(1/4)-1\le2/9$. Thus each $\log S_j$ has absolutely summable coefficients at that radius with uniformly bounded norm by the logarithm series. Since its order is $j$, the norm after replacing $t$ by $u/N$ is $O((4/N)^j)$. The logarithm of $1/P$ then differs from $-xu$ in norm by $O(1/N)$, and exponentiation preserves this error because the norms are bounded. The norm of $H$ is also bounded by $e^2+m\eta_m$.

In this range $V$ differs from $e^{(1-x)u}T$ in each coefficient by at most $e^2\eta_m+O(1/N)$, since the coefficients of $H-E$ are bounded by $\eta_m$. The lower coefficients $V_i$ for $i<m$ differ from $b_i$ by less than $\rho$ since the extra change from $e^{(1-x)u}$ is at most $e^{2\gamma}-1$. At $x=1\pm\gamma$ the coefficient of degree $m$ of $e^{(1-x)u}T$ is $\mp\gamma b_{m-1}$ with error at most $\gamma^2$ by the exponential series. Hence $V_m$ has opposite strict signs at those endpoints. The uniform $O(1/N)$ terms above can all be made smaller than $\eta_m$ by increasing $C$.

For rounding, in the original variable the residual $[t^m]A/P$ has derivative in $B$ equal to
$$
-N^{m-1}(V_{m-1}+O(1/N))
$$
and derivative in $h_j$ equal to
$$
-N^{m-j}(V_{m-j}+O(4^{j+1}/N)).
$$
These follow by multiplying by $\log(1-t)$ and $-\log S_j$ respectively, using the same radius bound after removal of the leading term. The magnitude in each case lies between half and twice $b_{m-j}N^{m-j}$, taking $j=1$ for $B$. Indeed the exponential factor $4^{j+1}$ is absorbed by $C^m$, and $b_{m-j}\ge100\rho$.

Initialize $h_j=\lfloor(m-j+1)\Delta N\rfloor$. Find a real root in $B$ and round it. As in the general box lemma, adjust each $h_j$ in order to the nearest integer to a root. The previous rounding leaves error at most $b_{m-j+1}N^{m-j+1}$, so the required displacement before rounding is at most
$$
2N b_{m-j+1}/b_{m-j}\le4\delta N<\Delta N/4.
$$
The rounded parameters stay within $\Delta N/3$ of their centers. The sign and range bounds hold throughout, all ordering and budget constraints hold, and the last step is exact. Multiplying $V$ by $1-u/N$ changes its coefficients by $O(1/N)$, so the normalized suffix coefficients are within $2\rho\le\eta_{m-1}\delta^i$ of $b_i$ for $i<m$. This gives the preceding box at scale $\delta N$. A multiplier uses at most $2B$ new symbols before the lift, so the total cost over the geometrically smaller scales is $O(N)$ with an absolute constant.

## Selecting the scale

In the encoding of GENERAL_HARE.md the residue lemma holds for all primes $q\ge C_1(m+1)$ for an absolute constant $C_1$. Indeed its Fourier estimate has absolute constants and gives at least $q/10$ candidates for every sufficiently large prime before excluding at most $2(m-1)$ pairs. For the product series $G$, there is an absolute $D>1$ such that
$$
g_i\le D^m q^{m+i}\qquad(0\le i\le m).
$$
Evaluate at $t=1/q$. Each series $z^q R_2^s$ with $s\le q/3$ is bounded by an absolute constant, and its lift is $O(q)$. Positivity then gives the estimate.

Take $J=D_1^m/\eta_m$ with a sufficiently large absolute $D_1$ and put $X=f^{1/(2m)}$. Choose $q\in[X/(2J),X/J]$ and $N=X^2/(q a_m^{1/m})$ as before. Since $1/m\le a_m^{1/m}\le2$, we have
$$
JX/2\le N\le2mJX,\qquad q/N\le 2/J^2.
$$
The first $m-1$ rounded coefficients therefore meet the box constraints, and $|A_j|\le 9N^j$ for $j<m$. The normalized discrepancy in degree $m$ is at most $9D^m\sum_{i=1}^m(q/N)^i\le \eta_m$ by enlarging $D_1$. All requirements on $N$ and $q$ thus hold whenever
$$
\log f\ge C_2 m^3\log(2m)
$$
for a sufficiently large absolute $C_2$. The seed uses $O(N+mq)$ symbols with absolute constant, and completion costs a factor $O(m^2)$. Consequently
$$
\log L_*(f)\le(\log f)/(2m)+O(m^2\log(2m)).
$$
Taking $m=\lfloor c(\log f/\log\log f)^{1/3}\rfloor$ with a sufficiently small fixed $c>0$ proves the claim.

## A shorter route without finite fields

For the varying-multiplicity conclusion alone, start from a singleton, whose series is $z^2$. Set $N=(f/a_m)^{1/m}$. Take $A_0=1$, choose $A_j$ nearest $a_jN^j$ for $1\le j<m$, and put
$$
A_m=f-\sum_{j=0}^{m-1}(m-j+1)A_j.
$$
Then $[t^m]A z^2=f$. For $N\ge2$ the normalized discrepancy in degree $m$ is at most $9\sum_{i=1}^m (i+1)N^{-i}=O(1/N)$ with absolute constant. The quantitative box therefore applies when $\log f\ge C_3 m^3\log(2m)$ for sufficiently large absolute $C_3$, since $f^{1/m}/2\le N\le m f^{1/m}$. Completion gives $\log L_*(f)\le(\log f)/m+O(\log(2m))$, yielding the same asymptotic order of the upper bound by the same choice of $m$. This argument is independent of the interval-product lemma.

Run `python3 variable_hare.py` alongside `general_hare.py`. Using exact rational arithmetic, the script checks the center and width inequalities through degree 20 and reconstructs three singleton-based examples with 89, 316, and 762 decimal digits in degrees two, three and four. The scales are chosen for finite tests. The arithmetic checks do not determine the absolute threshold constant in the asymptotic proof.
