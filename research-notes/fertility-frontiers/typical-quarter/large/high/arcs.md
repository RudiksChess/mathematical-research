# Removing neighborhoods of many rational points at once

**Rudik Rompich · proposed estimate**

Keep $H=X^{0.161},\ \alpha=0.00372,\ \rho=0.03775$ and the [coefficient notation](spectral.md). Write $|v|_q=\min_{\ell\in\mathbb Z}|v-\ell q|$. For each set of four active positions we may discard every frequency $t/q$ satisfying either condition
$$
 \begin{aligned}
  m|mt|_q&\le X^{0.5138}&&\text{for some }1\le m\le X^{0.013},\\
  m|mt|_q&\le X^{0.4955}&&\text{for some }1\le m\le X^{0.16}.
 \end{aligned} \tag{1}
$$
This includes neighborhoods of **all** fractions $\ell/m$ in the indicated ranges. The squared norm relative to $M^2$ costs $O(X^{-0.00008})$ for the union. All these multipliers are smaller than the least active prime. The estimate is uniform in the positions of the allowed derivative residues. It also holds for any subset of the indicated frequencies.

## One coefficient bound, two scales

For a set $\mathcal B$ of primitive frequencies for one fixed choice of active positions, put
$$
 B(\mathcal B)=(1+H^8/X)\,M^{-2}\sum_{\mathcal B}|c(q,t)|^2.
$$
This is an additive quantity controlling the relative squared norm by the large sieve. If $\mathcal B$ imposes $mt\bmod q$ in an interval of length $T$, for a single $m$ coprime to the denominators, the [four-prime estimate](spectral.md#4-back-to-the-original-interval) gives
$$
 B(\mathcal B)\ll T X^{-0.51391685}+X^{-0.01328252}. \tag{2}
$$
This applies also when $T<H^2$ by enlargement to $H^2$ since $0.322-0.51391685<-0.01328252$.

A different bound useful for many multipliers is
$$
 B(\mathcal B)\ll (T+H^2) X^{-0.4956836}. \tag{3}
$$
To verify it, enlarge to at least $H^2$. In the [product average](spectral.md#3-the-off-diagonal-passive-primes) the contribution with at least two zero-frequency factors $Z$ costs $O(H^{-2+6\rho-2\alpha})$. In each other off-diagonal term there are at least two error factors $E$. Use Cauchy–Schwarz with the one-position mean square on two of them and the bound $O(H^\rho)$ on the other two factors. This costs
$$
 O(H^{-1-\alpha+2\rho}H^{2\rho})=O(H^{-1-\alpha+4\rho}).
$$
The diagonal bound $O(H^{-1+\rho-\alpha})$ fits as well. Now multiply by $(1+H^8/X)(T+H^2)H^{-4(1+\alpha)}$ in the estimate for $B$. The exponent of $X$ outside $T+H^2$ is $-1+0.161(3+4\rho-5\alpha)=-0.4956836$.

Sum (2) over $m\le X^{0.013}$ with $T\ll X^{0.5138}/m$ and (3) over $m\le X^{0.16}$ with $T\ll X^{0.4955}/m$. The two costs are
$$
 O(X^{-0.00011685}\log X+X^{-0.00028252}),
 \qquad O(X^{-0.0001836}\log X+X^{-0.0136836}).
$$
Here we used nonnegativity of the coefficient squares to overcount the union and applied the large sieve only after summation. Summing the norms for the individual multipliers instead would lose a power.

For five active positions, the same calculation from the one-band estimate gives $m|mt|_q\le X^{0.1979}$ for any $1\le m\le X^{0.007}$ simultaneously. Indeed the cost is $O(X^{-0.0000946}\log X+X^{-0.00020477})$ from $T X^{-0.1979946}+X^{-0.00720477}$ per multiplier. See also the [numerator averaging note](spectral.md) for larger multipliers. The energy formulation above allows [pairwise frequency tests](pairs.md) with weights supported on close fractions.
