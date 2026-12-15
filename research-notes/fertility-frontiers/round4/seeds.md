## Several seeds

The lower bound of density.md can be sharpened to $409/1280$.
In place of the seed $3321245$ take any length-seven seed $P_0$
of multiplicities at most two and a unique terminal maximum with
$T(P_0^-)=1$, $T(P_0)=7$, $H(P_0)=a$ and $D_H(P_0)=b$.
Direct inverse cuts give the following examples.

| Seed | $a$ | $b$ | $5b-a\pmod{5a}$ |
|---|---:|---:|---:|
| 3321245 | 2 | 15 | 3 |
| 2121334 | 11 | 49 | 14 |
| 4213356 | 16 | 69 | 9 |
| 2211334 | 21 | 83 | 79 |

For $s\ge7$ odd, use $(s-7)/2$ wrappers to get
$D_H(P)=b+a(s-7)$ and $T(P)=s$.
The common maximum join gives $H(V)=5a$ and
$$D_H(V)=a(5d-1)+5(b+a(s-7))\equiv 5b-a\pmod{5a}.$$
The expression for $T(V)=N$ is unchanged.
Use only primes $\ell\equiv13\pmod{20}$ with $\ell>5a$,
so $d=(\ell+1)/2$ is odd. For every sufficiently large odd
$N\equiv5b-a\pmod{5a}$ with $\ell\mid4N-1$, solving for $s$
gives an odd integer since $(d+1)^2-2$ is even. The adjustment
$c=(N-D_H(V))/(5a)$ is integral and eventually at least two since
the numerator grows with slope $\ell-5a$ in $s$. Thus the argument
of density.md, with the fixed class modulus replaced by $5a$,
covers almost every prime in each listed class.

The first row covers almost all primes congruent to 3 modulo 5.
The remaining three concern primes congruent to 4 modulo 5. Within
this last class they specify one reduced residue modulo 11, 16 and 21
respectively. These three moduli are pairwise coprime and coprime to
5, so the lower relative density is
$$
 \frac14+\frac14\left(1-\frac9{10}\frac78\frac{11}{12}\right)
 =\frac{409}{1280}.
$$
