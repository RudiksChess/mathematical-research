# Short modular probes at tortoise count one

**Research draft for Rudik Rompich · prepared with OpenAI Codex**

For infinitely many $h$, among words with exactly three copies of each letter,
$$
 \#\{F_2(W)>0:T(W)=1,\ H(W)=h\}
 \ \ge\ \exp\!\left(c\frac{\sqrt{\log h\,\log\log\log h}}{\log\log h}\right)
$$
for some absolute $c>0$. In each family the full endpoint cut records agree. This improves the [previous quadratic bound at $T=1$](../frontiers/middle.md) and the previous bound allowing $T$ to vary. It leaves the fixed-power question open.

The crucial change is to build a probe for a large prime $p$ from many small denominators. Its length is polylogarithmic in $p$. All joins preserve $T=1$, even at the stage where singleton letters are shared to fill missing copies.

## 1. Construction rules

Use nonempty middle cut polynomials $U(z)=\sum_{i\ge0}u_i z^i$ from [the join proof](../frontiers/middle.md#1-the-polynomial-join). On a forced boundary between words $U,V$, meaning that the last letter of $U$ exceeds every letter of $V$, append a fresh largest letter once, twice or three times. The resulting word has $T=T(U)T(V)$ because the tortoise rule gives only two slots before the run, both forced. Its middle polynomial is respectively
$$
 (1+z)^2R,\qquad
 ((1+z)^2(1+z+z^2)R-R(0))/z,\qquad
 (MR-(1+z)R(0))/z,
$$
where $R=UV$ and $M=(1+z)^3(1+z+z^2)$. These formulas also follow by taking the polynomial part of $z^2(1+z^{-1})^{\min(i,2)+1}R$ for the first $i$ final maxima in one piece, then multiplying by the cuts of any remaining maxima. In particular, two inputs of order exactly one at zero modulo $p$ give an output of order exactly one in the double or triple join. Here and below, order one means $p\mid u_0$ and $p\nmid u_1$.

All joins until §3 are on descending disjoint alphabets. Each singleton has polynomial 1. By single joins with a singleton one gets a word of any odd length $l$ using distinct letters with polynomial $(1+z)^{l-1}$.

For each odd prime $q\ge5$, triple-join the word of length $q-2$ just described with a singleton. Its polynomial $A_q$ is
$$
 A_q=\frac{M(1+z)^{q-3}-(1+z)}z,\qquad
 A_q(0)=q,\qquad [z]A_q=b_q=\frac{q^2+q+2}{2}\equiv1\bmod q .
$$
It has $q-1$ singleton labels and one label used three times. In particular $A_5=5+16z+25z^2+\cdots$.

## 2. One probe per prime

Fix a large $n$, and let $p$ range over primes in $(n,5n]$. Let $D$ be the shortest initial product of consecutive primes starting at 5 that exceeds $5n$. By the prime number theorem the largest $q\mid D$ is $O(\log n)$, $D=O(n\log n)$ and
$$
 \sum_{q\mid D} q^2=O(B),\qquad B=\frac{(\log n)^3}{\log\log n}.
$$
Set
$$
 C=100(1+\sum_{q\mid D}q^2),\qquad k=\left\lceil CD/p\right\rceil .
$$
Choose $0\le r_q<q$ by
$$
 r_q b_q(D/q)\equiv kp\pmod q .
$$
Increase $r_5$ by five if needed so that $\sum r_q$ is odd. Define
$$
 A=3+\sum_{q\mid D}r_q(2+b_q/q).
$$
Then $kp/D-A$ is an integer by the Chinese remainder theorem. By the choice of $k$, $kp/D\in[C,C+1)$ and $k=O(B\log n)$. Since $r_q<q$ except for $r_5\le9$, $A<C-100$ for large $n$.

There is an evenness constraint. Increasing $r_q$ by $q$ changes $A$ by $2q+b_q$ and flips the parity of $\sum r_q$. For $q=5$ this change is even, while for $q=7$ it is odd. Thus if necessary add 7 to $r_7$ and 5 to $r_5$ together. This keeps the sum odd and makes $kp/D-A$ even. The total extra cost here is $26+43=69$. We can arrange at least 52 units of remaining padding for all sufficiently large $n$, since the slack $C-A$ before adjustment tends to infinity.

Start from a singleton, single-join each donor $r_q$ times, then single-join a singleton $s=(kp/D-A)/2$ times. The resulting polynomial $R$ has
$$
 R(0)=b=\prod_q q^{r_q},\qquad 3+\frac{[z]R}b=kp/D .
$$
Now triple-join with one more singleton. Its constant is $bkp/D$, an integer. It is divisible by $p$ and by no other prime in $(n,5n]$, since the prime factors of $b,D$ and the integer $k$ are all less than $n$ for large $n$.

We can also ensure the linear coefficient is a unit at $p$. An alternative choice adds ten copies of $A_5$ and reduces $s$ by 26. This preserves $3+[z]R/b$, because $10(2+16/5)=52$. The ratio of the two normalized polynomials $R/R(0)$, expanded at zero, is
$$
 (A_5/5)^{10}(1+z)^{-32}=1+\tfrac{74}5 z^2+O(z^3).
$$
Thus the triple-join linear coefficient divided by $b$ changes by $74/5$, nonzero modulo $p$. Use either working choice. The singleton count in the resulting probe is odd, since it is $2+\sum_q q r_q+2s$. Its total length is $O(B)$.

## 3. A common probe with every label used three times

Single-join all prime probes to form $P$. The odd singleton counts stay odd under a single join. Every other label has multiplicity three. For each $p$ in the target interval exactly one factor in the polynomial product has order one, so $P$ has order one there. Write $L$ for its singleton count. Single joins with singleton children can add any even number of singleton labels and preserve all these orders. A triple join of two copies of $P$ has $2L$ singleton labels and also preserves order one.

Set $N=2(L+2)$ and prepare four pieces with singleton slots as follows.

| Piece | Construction | Singleton labels in increasing order |
|---|---|---|
| $P_1$ | Pad $P$ to $N+1$ singletons | $1,\ldots,N,a$ |
| $P_2$ | Pad the triple join of two copies of $P$ to $N$ singletons | $1,\ldots,N$ |
| $P_3$ | Pad $P$ to $L+2$ singletons | $L+3,\ldots,N$ |
| $P_4$ | Pad $P$ to $L+2$ singletons | $1,\ldots,L+2$ |

Each padding is positive, so its last maximum is a singleton. Here $a=N+1$. Give the private triple labels of each piece distinct values preserving its internal order. This is possible in the intervals between consecutive designated singletons or below the least one, temporarily using real labels and then relabeling by ranks. The maxima just specified force every boundary below. For new $a<b<c$ with $a$ as fixed above put
$$
 U=P_1P_2 bbb,\qquad W=P_3P_4 aa,\qquad V=UWccc.
$$
All labels now occur exactly three times. These three double or triple joins preserve order one for every target prime, all three fertilities stay positive, and $T(V)=1$. The length is $O(nB/\log n)$.

## 4. Separation by one middle count

Use the [two seeds and the cube-root decoding argument](../frontiers/middle.md#2-exponentially-many-records-and-a-quadratic-chain) to obtain $2^r$ distinct middle records of length $n=12r+3$, with common endpoint records and tortoise count one. For clarity, triple-join either seed successively starting at $111$. Equality at one step recovers the product of the children by the triple-join formula since $\deg M>1$. At a primitive cube root exactly one seed vanishes, whereas the preceding polynomial is nonzero there by the same formula and positivity. Hence one can cancel the last seed and continue.

Apply $n$ successive triple joins with the common $V$. If the first difference of two original records is $\Delta_i$ at index $i$, then $0<|\Delta_i|<8^n$ by counting partitions and stack schedules. By the prime number theorem the product of the target primes is $\exp((4+o(1))n)>8^n$. Choose one $p$ missing from $\Delta_i$. With $e=\nu_p(v_0)$, the final scalar difference modulo $p^{ei+1}$ is
$$
 \Delta_i\binom ni v_0^i v_1^{n-i}.
$$
Indeed a downward move costs $v_0$ and reduces index by exactly one. A stationary move costs $v_1$ modulo $p$. Any path starting higher, or making an upward move, has at least $i+1$ downward moves. This proves the formula as in the [previous probe](../frontiers/middle.md#4-reading-all-coefficients-with-one-scalar). It is nonzero since $p>n$. The common hare count $h$ grows at least as $18^r$ and its logarithm is at most a constant times the final length
$$
 O(n^2(\log n)^2/\log\log n).
$$
Hence $\sqrt{\log h\,\log\log\log h}/\log\log h\ll n$ by eventual monotonicity. This proves the bound.

Run [the finite check](middle.py) with `python3 -B middle.py`. It verifies the CRT and switch formulas for 49 sample primes just above $10^9$. Separately, a toy core with one singleton and two private triples has order one at 5. The program constructs its 60-letter closure explicitly, checks all three fertilities and the first middle derivative by inverse recursion, then separates 16 seed histories with that closure. The singleton and triple counts matter in this test because the filler words share labels. These examples cannot certify the asymptotic statement. No priority or Lean claim is made.
