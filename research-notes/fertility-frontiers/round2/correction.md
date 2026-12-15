# The logarithmic correction to agreement and a quantitative Poisson law

This proposed refinement uses the exact insertion recurrence and the entire majorant of the fixed-multiplicity agreement argument. It has not been refereed. All logarithms are natural except in the definition of $d$.

Fix $k\ge2$. For $n$ distinct letters each repeated $k$ times, write $P_{n,k}$ for the probability of equal outputs under the two maps on the same random input. Keep the notation
$$
d=\lceil\log_2 k\rceil,\qquad
t_*=kd+1-2^d,\qquad a=k-1+t_*,\qquad
B=\prod_{j=1}^{d-1}\binom{k-1}{2^j-1}.
$$
Set $F_j=kj+1-t_*$, $s_j=F_j/k$, $\lambda=k-1$, $A=\lambda^2/k$.
For $j\ge d$ let $u_{j,r}$ be the count of agreeing words with $t_*+r$ marks divided by the count with $t_*$ marks. Define
$$
 x=s_d-1+1/k>0,\qquad
 C_k=(s_d-1)(u_{d,1}-\lambda)
 +A\lim_{m\to\infty}\left(\sum_{h=0}^{m-1}\frac1{x+h}-\log m\right).
$$
The limit exists with error $O_k(1/m)$ by comparison with the integral, or telescoping $\log(1+1/h)$ for $h\ge1$. The limit equals $-\psi(x)$ in digamma notation.

**Claim.** The leading expression in the agreement theorem admits the refinement
$$
 P_{n,k}=\frac{e^\lambda B(k!)^d}{(2^d-k)!}
 \frac{(kn-a)!}{(kn)!}\left[
 1+\frac{A\log n+C_k-A/2}{n}
 +O_k\left(\frac{\log^2 n}{n^2}\right)\right].
$$
In particular the first relative correction is positive for sufficiently large $n$. For $k=2$, $A=1/2$ and $C_2=\log 2+\gamma/2$, obtained by separating the odd reciprocal terms in $\sum_{h<m}(h+1/2)^{-1}$.

## Proof

Let $U_j(z)=\sum_r u_{j,r} z^r$ and $W_j(z)=e^{-\lambda z} U_j(z)$. The summable majorant in the agreement proof is an entire power series with nonnegative coefficients. Therefore on every fixed complex disk, all fixed orders of derivatives of $U_j$ and $W_j$ are bounded uniformly in $j$.

In the insertion recurrence, a state of excess $r$ contributes to state $r+h$ with multiplier
$$
 \binom{k-1}h\binom{F-r}{k-h}/\binom Fk,
 \qquad F=F_j,\quad 0\le h<k.
$$
For $h=0,1,2$, respectively, the expansions through order two in $1/F$ are
$$
\begin{aligned}
 &1-kr/F + k\lambda r(r-1)/(2F^2),\\
 &k\lambda/F + k\lambda^2(1-r)/F^2,\\
 &k\lambda^2(k-2)/(2F^2).
\end{aligned}
$$
The third term is zero if $k=2$. All errors, and terms with $h\ge3$, are $O_k((1+r)^3/F^3)$ on the support $0\le r\le F$, by expanding the finite falling factorials. Multiplying by $u_{j,r}z^{r+h}$ and summing preserves the error order $O_{k,R}(F^{-3})$ on $|z|\le R$. Thus, writing $s=s_j$ and $U=U_j$,
$$
 U_{j+1}=U+\frac{\lambda zU-zU'}{s}+
 \frac{\lambda z^2 U''/(2k)+Az(U-zU')+A(k-2)z^2U/2}{s^2}
 +O_{k,R}(s^{-3}).
$$
After conjugating by the exponential and using Taylor's formula for $W=W_j$, this becomes
$$
 W_{j+1}(z)=W((1-1/s)z)
 +\frac{A(z-z^2/2)W(z)-z^2W''(z)/(2k)}{s^2}
 +O_{k,R}(s^{-3}).                                      \tag{1}
$$

The exact linear coefficient $w_j=W'_j(0)=u_{j,1}-\lambda$ satisfies
$$
 s_j w_{j+1}=(s_j-1)w_j+\frac A{s_j-1+1/k}.
$$
This follows from the two transitions contributing to $u_{j+1,1}$. Since $s_{j+1}=s_j+1$, summing gives
$$
 (s_n-1)w_n=(s_d-1)w_d+A\sum_{h=0}^{n-d-1}(x+h)^{-1},
 \quad w_n=\frac{A\log n+C_k}{n}+O_k(\log n/n^2).
$$

For completeness, let $R_j(z)=W_j(z)-1-w_jz$. The remainder after subtracting the constant and linear terms in (1) is
$$
 R_{j+1}(z)=R_j((1-1/s_j)z)+E_j(z).
$$
Here $E_j$ has a double zero at the origin and norm $O_{k,R}(s_j^{-2})$ on the disk. If a holomorphic function on the disk has a double zero at zero, replacing $z$ by $uz$ for $0\le u\le1$ decreases its supremum norm by at least a factor $u^2$ in the sense $\|f(u\cdot)\|\le u^2\|f\|$, by the maximum principle applied to $f(z)/z^2$. The accumulated dilation from step $j+1$ through $n$ is $s_j/(s_n-1)$. Unrolling from any fixed large starting index yields $\|R_n\|=O_{k,R}(1/n)$.

Hence $W_j-1=O_{k,R}(\log j/j)$ and $W_j''=O_{k,R}(1/j)$ by Cauchy's estimate on a slightly larger disk. Substituting into (1) gives
$$
 E_j(z)=-Az^2/(2s_j^2)+O_{k,R}(\log j/j^3),
$$
where the error still has a double zero. Subtracting the linear term preserves this bound by Cauchy's estimate. Unrolling again, each quadratic contribution equals $-Az^2/[2(s_n-1)^2]$. The error terms sum to $O_{k,R}(n^{-2}\sum_{j\le n}(\log j)/j)$. We conclude that
$$
 W_n(z)=1+\frac{(A\log n+C_k)z-Az^2/2}{n}
 +O_{k,R}(\log^2 n/n^2).                              \tag{2}
$$
The agreement probability is $B(k!)^d(kn-a)!/[(2^d-k)!(kn)!]$ times $U_n(1)$. Taking $z=1$ proves the claim.

## Fluctuations

Let $Y_n$ denote the excess marks conditioned on agreement. Its probability generating function is $U_n(z)/U_n(1)$, so (2) gives
$$
 \mathbb E z^{Y_n}=e^{\lambda(z-1)}
 \left[1+\frac{(A\log n+C_k)(z-1)-A(z^2-1)/2}{n}
 +O_{k,R}(\log^2 n/n^2)\right].
$$
The derivative at one gives mean $\lambda+(A\log n+C_k-A)/n+O_k(\log^2 n/n^2)$. On any disk of radius greater than one, Cauchy's coefficient bound also makes the absolute coefficient errors summable with the same order. For Poisson masses $p_r=e^{-\lambda}\lambda^r/r!$, extended by zero at negative indices, this gives
$$
 d_{\mathrm{TV}}(Y_n,\operatorname{Poisson}(\lambda))
 =\frac{A\log n}{n}\max_r p_r+O_k(1/n).
$$
Indeed the leading coefficient differences are $A(\log n)(p_{r-1}-p_r)/n$ and the sum of their absolute values is $2A(\log n)\max_r p_r/n$ by unimodality.
