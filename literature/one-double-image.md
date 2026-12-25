# Exact simultaneous image with one doubled label

Addendum to [the minimum repetition theorem](two-pairs.md). Developed with OpenAI Codex for Rudik Rompich. Use the notation $v=u^2$, $z=(1-u)^{-1}$, $L=z\delta$ and $\delta f=(f-f(0))/u$.

**Theorem.** At every sufficiently large exact length $n$, consider words with one doubled label and $n-2$ singleton labels. At odd modulus all pairs of weak-cut jets occur. At even modulus a target pair $(T,H)$ occurs if and only if its difference $D=H-T$ satisfies modulo two the ordinary permutation parity rule
$$
 D\in\begin{cases}
 \mathbb F_2[[v]] & n\text{ odd},\\
 uz\mathbb F_2[[v]] & n\text{ even}.
 \end{cases}
$$
Membership for a jet means agreement through its specified order. All witnesses can have both exact integer counts positive. The sufficient length is $C_m(k+1)$ using the [linear permutation bound](permutation-linear.md).

Necessity was proved in Section 1 of the companion note. For sufficiency, choose full series extending the prescribed jets, respecting the stated parity in the difference. Use $r=1$ when $n$ is even and $r=2$ when $n$ is odd. Set
$$
 T'=1+u^r z^{-r}T,\qquad D'=u^r z^{-r}D .
$$
Then $L^r(T')=T$ and $L^r(T'+D')=H$. For even modulus $D'$ has only even powers after reduction modulo two.

Split $z^{-2}T'=F+uO$ into its even and odd parts, so $F,O\in R[[v]]$ for $R=\mathbb Z/m\mathbb Z$ and $F(0)=1$. Define
$$
 P=O/F,\qquad V=z^{-2}D'/F,\qquad U=1+vP,\qquad
 C=z^{-2}U-vV,\qquad A=u z^{-1}U/C.
$$
As in Section 4 of the companion note, take $A$ as an even-length permutation and $C,F$ as odd-length permutations. Their prescribed jets satisfy the permutation criterion, since when $m$ is even both $C,F$ are even modulo two and $A/(uz)=z^{-2}U/C$ is also even modulo two.

Join $Axx$ to $C$ with a fresh maximum and a separated boundary. By (1) of the companion note the resulting jets are $zU,z(U+uV)$, respectively. Lift once and join to $F$. This gives precisely
$$
 z^2(1+uP)F=T',\qquad z^2(1+uP+V)F=T'+D'.
$$
Apply the final $r$ lifts. The length is $|A|+|C|+|F|+5+r$, of the desired parity. Only $x$ repeats, and the three permutation lengths can sum to every sufficiently large even integer. The input permutation jets need precision at most $k+5$. This proves sufficiency.

For even $m$ the image therefore has cardinality
$$
 m^{2(k+1)}\,2^{-\lfloor(k+1)/2\rfloor}
 \quad(n\text{ odd}),\qquad
 m^{2(k+1)}\,2^{-(\lfloor k/2\rfloor+1)}
 \quad(n\text{ even}).
$$
Indeed $T$ is unrestricted and the restriction on $D$ imposes one independent bit at each odd index in the first case. In the second case it fixes the constant bit and imposes equality for the index pairs $(1,2),(3,4),\ldots$ that are present. The [finite check](one_double_image.py) tests both constructions and the two cardinalities using the series operations of [two_pairs.py](two_pairs.py).

    python3 -EB one_double_image.py | diff -u one_double_image.txt -
