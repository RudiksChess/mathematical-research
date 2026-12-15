# Turning one congruence into many distinct counts

We use the notation and cut identities of the [prime-row draft](../../../publications/prime-rows/main.tex). Here is a common lemma for the three lower-bound arguments. The factors need not be prime, distinct or coprime.

Take $r$ odd integers $a_i\ge9$, also allowing 5. Set
$$
 A=\prod_i a_i,\quad d(a)=(a^2+6a+1)/4,\quad D=\sum_i (A/a_i)d(a_i).
$$
For any $k_i\ge0$ and $c\ge2$ there is a word $U$ with multiplicities at most two satisfying
$$
 H(U)=A,\quad D_H(U)=D+A(2\sum_i k_i+c),\quad T(U)=\prod_i(a_i+4k_i). \tag{1}
$$
The last two counts are realized as $(H,T)$ on one double-occurrence word.

**Proof.** Write $z=(1-u)^{-1}$ for weak cuts and $h=(a+1)/2$. The word $12$ has both cut series $z^2+z^3$. To multiply by $z^2$ or $z^3$, concatenate a higher singleton or equal pair on the left and append a fresh maximum. No positive interval crosses the boundary before appending, so the cut series multiply. As $h-3=0$ or $h-3\ge2$, we can reach $z^{h-1}+z^h$. Append a fresh maximum. The counts are both $2h-1=a$ and the binary sums both $a+h^2=d(a)$ by the lift formula.

For a word $W=Yv$ of length at least two with unique maximum $v$, replace it by $vWm$ with $m$ fresh. The hare series multiplies by $z^2$ since no positive hare interval crosses $v\mid W$. For tortoise, delete the last letter before and after the replacement. The resulting series also multiply by $z^2$, from the repeated maximum identity on $vYv$. The truncated tortoise count starts at two and stays there. Hence each step increases $D_H$ by $2a$ and the full tortoise count by four.

Join the resulting words with disjoint descending alphabets and a fresh maximum per join. Join also a word with both series $z^c$, obtained from a singleton or equal pair by surrounding it repeatedly by two new letters above it, the last higher than the first. Reading the constant and linear coefficients proves (1). For completion use $xUxCyy$ with fresh maxima $x<y$. Here $C$ is such a tight word on the singleton labels of $U$, adding a fresh doubled minimum if their number is even. The forced three hare pieces are $x,Ux,C$ and the forced tortoise cut is $xUx\mid C$ as in the manuscript's completion identity. This gives $(D_H(U),T(U))$.

**Counting consequence.** Suppose $n\equiv D\bmod A$, $n\ge 2D+4A$ and $Y=n/(8Ar)>\max a_i$. Write $\mathcal B_n$ for the set of $T(U)$ with $H(U)>0,\ D_H(U)=n$, nonempty $U$ of multiplicity at most two. Thus $\mathcal B_n\subseteq\mathcal J_n$. Use primes $q_i$ in $[Y,2Y]$ in the class $a_i\bmod 4$ and put $k_i=(q_i-a_i)/4$. Then $2\sum k_i\le rY$ and $c=(n-D)/A-2\sum k_i\ge2$. Both classes supply $\gg Y/\log Y$ primes by the [fixed-modulus prime number theorem](https://mathweb.ucsd.edu/~jverstra/261b-part7.pdf#page=4). Each product has at most $r!$ orderings by unique factorization. Uniformly as $Y\to\infty$,
$$
 \log|\mathcal B_n|\ge r\log Y-O(r\log\log Y+r\log(2r)). \tag{2}
$$
Every counted value is at least $Y^r$. When the $a_i$ are pairwise coprime, $4D\equiv A/a_i\pmod{a_i}$ for every $i$, so the class is reduced. For repeated factors we will instead extract a common divisor first.
