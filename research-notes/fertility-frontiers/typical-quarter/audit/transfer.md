# Trying to break the last transfer

**Rudik Rompich · internal review**

I audited the sufficiency direction of [the transfer](../transfer.md) separately from the construction of the offset sets. In this note logarithms are natural. I found no contradiction. This review assumes the cited word identities and the precise analytic bound below. It does not independently verify the analytic library or the converse via the earlier inverse theorem.

## 1. Arithmetic dependencies

The uniform estimate needed is the bound on the **error term** in [PsiBound](../../../../formalizations/prime-quarter/PrimeSupply.lean). The [unified file](../../../../formalizations/prime-quarter/full/Complete.lean) instantiates this as Quarter.psi_bound. A bare existence proof of one prime per progression would give insufficient control of both the weighted law of the auxiliary and the last placement in [the lower argument](inputs.md).

For $g\le Z^{1/4}$, removing proper prime powers and summing by parts on $(Z,2Z]$ against $1/(v\log v)$ gives the common integral divided by $\varphi(g)$ with error $O(Z^{-1/2}\log^3 Z)$. Dividing by the main term costs $O(g\log Z)$, giving relative error $O(Z^{-1/5})$. The same estimate for $g=1$ supplies the normalization $V\asymp1/\log Z$. The auxiliary primes exceed every small pool factor eventually. These checks are specific to the chosen exponent gaps.

## 2. The joint period calculation

Use the notation $I,J,A_I,A_J,H_0,q,q',F,G,\mu$ from the transfer. For a hit with fixed class, the conditional probability of avoiding factors of $A_J$ is $\varphi(A_J/g)/(A_J/g)$ on a complete period, where $g=(A_I,A_J)$. The factors of $g$ are already excluded by reducedness and the others are independent by CRT. Multiplying by $A_J/\varphi(A_J)$ gives exactly $g/\varphi(g)$. The same factor occurs with both coprimality indicators. It is important to cancel the actual average of this factor. Replacing it by $1+o(1)$ before subtraction could lose the power saving.

For two hit events with specified assignments, the ratio to the product of the marginal densities is $g\gcd(q,q')$ on compatible pairs, and zero otherwise. The diagonal $q=q'$ cannot simply be discarded. In the small-overlap range $g\le Z^{1/4}$, identical subsets are impossible because $A_I=X^{\lambda+o(1)}$. The identity $4d_q\equiv1\bmod q$ forces $q\mid A_I-A_J$. Thus at most $O_\epsilon(1)$ primes contribute for fixed subsets. The diagonal cost is $O_\epsilon(g\log^2 X/Z)$.

For $g>Z^{1/4}$ the common indices fix at most one second-assignment residue each, independently of the other indices since modulo $a$ all terms except the one at $a$ vanish. This gives $H_0^{-|I\cap J|}$ even on the auxiliary diagonal. Conditional on previous inclusions the remaining subsets are weighted by the product of reciprocal primes on a reduced pool. Counting swaps that remove one prescribed prime gives probability at most $2r/(N-r)$ since weights vary by a factor of at most two and there are at least $N-r$ replacements. With $t=\log X$ the overlap must have size $\gg r\asymp t/\log t$. After the binomial factor the base is $O(r y^{-\delta})=t^{1-\delta/\theta+o(1)}$, which gives $\exp(-\Omega(t))$ as $\delta>\theta$. The factor $O(t)$ from the auxiliary gcd is harmless.

Every nonnegative product term has period at most $X^{2(\lambda+\epsilon)+o(1)}$, strictly below $X$ by a fixed power. Its incomplete-period error is at most one period of favorable integers. Hence the relative error applies before subtraction even to rare events, and identically zero events stay zero. For the lower bound on $G(m)$ use the same swap comparison after conditioning on previously avoided primes. At most $O(t/\log t)$ pool primes divide $m$, while $N\gg t^{\delta/\theta}$. The product lower bound in the transfer is therefore $\exp(-o(t))$. Together these controls give the asserted power saving in the exceptional set.

## 3. Word completion

The auxiliary seed has both counts $q$ and $D=d_q$ as in [the word construction](../../round8/construction.md). The initial binary ratio is $O(q+rz)$ by the [coefficient bound](../../round9/transfer.md). Its cost is negligible because $\lambda+2\epsilon<1$. For each small witness the [wrap operation](../../round10/analytic.md#from-the-tests-to-a-prime-row) changes the tortoise count from $t_a$ to $t_a+2k_a b_a$ with $b_a=T(Y_a)>0$, and increases its hare binary sum by $2k_a a$. Both $b_a,t_a=X^{o(1)}$, whereas $Q=X/(10rqA_I)=X^{1-\lambda-\epsilon+o(1)}$. Each prime in $[Q,2Q]$ therefore admits a wrap count in its first period and the positive quotient is below $Q$. Total wraps cost less than $4rQ$ units of padding. After dividing out $q$, the prime factors at least $Q$ recover exactly the sorted multiset, including repeated primes. The remaining padding is integral by the hit and eventually exceeds two. Completion gives actual double-occurrence targets.

Finally $r\log Q\ge(\theta\lambda(1-\lambda-\epsilon)-o(1))R(X)$. For the new exponent $0.05063$ one may take
$$
 c=0.01265,\quad\theta=0.05061,\quad\delta=0.05062,\quad
 \lambda=0.49995,\quad\epsilon=0.00001.
$$
They give $\theta\lambda(1-\lambda-\epsilon)>0.01265$, with $2(\lambda+\epsilon)<1$. No practical scale for this argument is asserted.
