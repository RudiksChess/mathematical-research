# Keeping the reciprocal distances small

**Rudik Rompich · Round sixteen · proof draft for review**

The [signed estimate](balance.md#5-approximate-agreement-and-large-input-differences) gives more determined shifts when the input records differ by a large amount. To use this repeatedly, we retain outputs that are quantitatively separated. The resulting log size cost is asymptotically a factor two per square-root reduction of the order, plus the target log mass.

## 1. Setting and one-stage claim

Use the [common-series family](../round15/products.md#1-records-and-two-estimates) with unit linear residue and positive variance. Put $[F]_v=((-z\,d/dz)^v F)(1)$, $H(P)=P(1)$ and
$$
 d_k(P,Q)=\min_{h\in\mathbb Z}\max_{0\le v\le k}|[P-z^h Q]_v|.
$$
The minimum is attained since the first moment difference grows in absolute value with $|h|$. This directed quantity uses chosen representatives. No triangle inequality is needed. It is at least one between distinct normalized records, by integrality. Use one representative per normalized record of order $k$ and let
$$
 \mathcal E_k=1+\max_P\sum_{Q\ne P}d_k(P,Q)^{-1}.
$$
The mass is the sum of reciprocal counts. Assume mass at most $e^U+1$, $\log H\le L$, $\log\deg P\le L/k^{3/2}$, $1\le U\le L$, $\log\mathcal E_k\le V\le 3L$ with $V\ge0$, and $L\ge k^{60}$. Here $k$ is above a sufficiently large fixed threshold. Set $\eta=1/\log k$.

**Claim.** One can reach order $q=\lceil\sqrt{k}(\log k)^4\rceil$ with mass at least
$$
 \exp(-O(K^8+K\log L))
$$
times the initial mass, where $K\asymp k(\log k)^4$ is defined below, keeping distinct records and all the word conditions. After thinning if needed to mass $\le e^U+1$ (keeping at least $e^U$ if thinning occurs), new bounds are
$$
 L'=2L+V+4\eta L,\qquad
 \log\deg P_{\rm out}\le L'/q^{3/2},\qquad
 \log\mathcal E_q\le U+\eta^2 L . \tag{1}
$$

Take
$$
 b=\lfloor q/5\rfloor,\quad D=\left\lceil\frac{k(\log k)^4-q}{b}\right\rceil,\quad
 d=Db,\quad K=q+d,\quad w=(L+V+3\eta L)/K .
$$
Use the joint intervals of [balance.md](balance.md) and [the robust comparison](robust.md) with
$$
 M=e^w,\qquad M_j=M^{(1+32/q)^{j-1}} .
$$
Then $w\ge K^{20}$, $D/q=O(\eta^4)$, $k/K\le\eta^4$, $q/K=O(k^{-1/2})$, and $D\le q/64$. The successive ratios are at least $M_j^{16/q}$. Put $r=L/k^{3/2}$. The original log degree is at most $r\le(1-16/q)w$. We use repeatedly
$$
 K^9+K r+(k+q+KD/q)w = O(\eta^4 L),\qquad
 \log M_D=(1+O(\eta^4))w. \tag{2}
$$
Indeed $K r=O(L(\log k)^4/\sqrt k)$, and every power of $\log k$ is eventually smaller than a fixed positive power of $k$.

Every intermediate degree and count ratio up to block $j$ is at most $6K M_j$. Therefore the new log count is at most $L+d\log(6K M_D)\le L'$ by (2). Also $q^{3/2}\log(6K M_D)=o(L)$ since $q^{3/2}/K\to0$. This proves the size assertions.

## 2. Removing paths with too little separation

Compare any two different paths, with inputs $P,Q$ and outputs $P_+,Q_+$. This includes paths from the same input. Call them close if
$$
 d_q(P_+,Q_+)< (H(P_+)+H(Q_+))\exp(-\eta^3 L). \tag{3}
$$
At a minimizing alignment, the absolute errors in the moments are bounded by this right side. In particular the conditions of [robust position recovery](robust.md#3-approximate-agreement-forces-exact-positions) hold by (2), since $O((KD/q+q)w)=o(\eta^3 L)$. The minimizing alignment is zero, the shifts agree from the second onward, and the first-shift offset $h=s'_1-s_1$ has $|h|\le e^{O(K^5)+r}$.

Fix these inputs and $h$, and put
$$
 F_0=P-z^h Q,\quad u=\max_{v\le k}|[F_0]_v|.
$$
For $P\ne Q$ this is at least $d_k(P,Q)$. For $P=Q$ necessarily $h\ne0$ and $u\ge H(P)$ by the first moment. Remove a path whenever it is the first member of a close ordered pair violating
$$
 d_q(P_+,Q_+)\ \ge\ e^{d w-\eta^3 L}u . \tag{4}
$$
In particular every pair with identical output class is removed. Directed tests are performed before removal, so surviving paths satisfy both directed conclusions.

For a violation the signed system for the shifts of the first path has terminal errors bounded by $Z M_D^v$ with $Z=e^{d w-\eta^3 L}u$, since $F_d=P_+-Q_+$ and the alignment is zero. Use the [approximate signed estimate](balance.md#5-approximate-agreement-and-large-input-differences) with $X=2e^L$, $R=e^{r+O(K^5)}$ sufficiently large to include $|h|$ and both polynomial supports, so $R\le M$. Its terminal contribution divided by $u$ is bounded by
$$
 \exp\!\left(O(K^6)+k w-\eta^3 L+(q+16)\log M_D-qw\right)=o(1)
$$
by (2). Hence the number $p$ of marked positions satisfies
$$
 p w \ge K w-L+\log u-O(\eta^4 L). \tag{5}
$$

For a fixed input pair and $h$, the threshold $Z$ is fixed. By [conditional block counting](local.md#4-conditional-counting) in its [robust version](robust.md#4-a-signed-comparison-with-arbitrary-tolerance), for each prescribed mark set the choices of the unmarked shifts determine the marked shifts successively. Each shift in block $j$ has at most $2M_j$ choices and multiplies the count by at least $M_j$. Summing the weights of first paths over the at most $2^d$ mark sets, the total discarded for this comparison is at most
$$
 H(P)^{-1} u^{-1}\exp\!\left(L-Kw+O(\eta^4 L)\right)
$$
by (5). Counting unrestricted choices in this estimate permits any further sieve. There are at most $e^{O(K^5+r)}$ choices of offset. Summing over $Q$, including the possible same-input term, introduces a factor at most $\mathcal E_k$ after replacing $u$ by the indicated lower bounds. It follows that at most
$$
 \exp(L+V-Kw+O(\eta^4 L))\le e^{-2\eta L}
$$
times the initial mass is discarded.

As in [the elementary sieve](../round15/terminal.md#3-retaining-reciprocal-mass), avoid the primes of twice the positive variance invariant outside each current count. The interval length has logarithm at least $w-K^7\gg L/K$, the log invariant is $O(L')=O(L)$, and the sieve gives at least a constant times $M_j e^{-K^7}/L^2$ valid shifts per step. This leaves at least $\exp(-O(K^8+K\log L))$ times the initial mass before removal. Its exponent in absolute value is $o(\eta L)$ by $L\ge k^{60}$, so the discarded fraction is negligible. Each step preserves positive variance, the unit condition, and the common-series and word hypotheses.

## 3. The next reciprocal sum

For any fixed surviving path with output $P_+$, the contribution from all $Q_+$ outside (3) is at most
$$
 e^{\eta^3 L}\sum_{Q_+}1/H(Q_+)\le e^{\eta^3 L}(e^U+1)
$$
after thinning. Among close competitors, each old input $Q$ and offset $h$ determine at most **one** competing path by position recovery. Thus (4) bounds their contribution by
$$
 \exp(-d w+\eta^3 L+O(K^5+r))\,\mathcal E_k\le1
$$
using $dw=L+V+3\eta L-O(\eta^4 L)$. This proves the last assertion in (1), including the additive one in $\mathcal E_q$.

The use of the full reciprocal sum matters. A bound that counts every prior record as a competitor at distance one would repeatedly charge its entire log count a second time. The comparison for small errors is what makes the estimate reusable.
