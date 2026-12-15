# The quarter constant and typical prime rows

Research notes for Rudik Rompich, December 2026. These are written arguments for review, prepared with Codex and three parallel research agents. The [Lean classification](../round7/README.md) concerns finiteness and cofiniteness. It does not certify these estimates. No novelty or publication claim is made.

## Question and current outcome

Fix the number $p$ of hare preimages of a double-occurrence word. Let $\mathcal J_p$ collect all tortoise preimage counts on those targets and $M(p)=\max\mathcal J_p$. Put $R(p)=(\log p)^2/\log\log p$ with natural logarithms. The goal is to show that both $\log M(p)/R(p)$ and $\log|\mathcal J_p|/R(p)$ have limsup $1/4$ over primes.

**The unconditional endpoint remains open.** The proposed interval is still $[221/900,1/4]$, using a recent preprint for the lower end. The difference is $1/225$. Two new arguments change the question.

1. [Transfer from one large value to many](transfer.md). On any sequence of primes approaching the upper constant for height, the same sequence approaches it for cardinality. The proof gives an equivalent congruence problem with explicit conditions on the local words. A subword with zero tortoise preimages can be repaired by spending one available factor per missing cut.
2. [Typical rows](recursive.md). For almost every prime, both logarithms are at least $R(p)\exp(-O(\log^* p))$. Here $\log^*$ is the number of iterated logs to reach one. This improves the [previous typical estimate](../round8/typical.md) and gives the correct exponent of $\log\log p$ in the denominator. It does not give a fixed positive multiple of $R(p)$. The construction recursively recovers the local choices from the next cut coefficient.

## Four supporting results

- [A primorial upper bound and inverse theorem](inverse.md). A sharper bound includes a second term and gives a matching estimate for the binary cut problem at each fixed cap on prime exponents. Near equality forces a nearly square-root-sized product of distinct primes with specified residues. Only the stronger secondary-scale hypothesis forces nearly the entire initial segment of primes.
- [Frequency and the analytic input](analytic.md). For the original single-level formula, the number of qualifying primes in $(x,2x]$ has exponent $(1+\sqrt{1-4c})/2$ at each fixed threshold $cR(p)$ with $0<c<221/900$. The proof uses [Chen–Gupta–Li v2, Theorem 1.2](https://arxiv.org/pdf/2507.08296v2#page=3) away from one and [Klurman–Mangerel–Teräväinen, Lemma 7.3](https://arxiv.org/pdf/1909.12280#page=17) near one. This avoids needing a uniform rate in the short deduction of the former paper's Corollary 1.4. The frequency upper bound is restricted to that formula.
- [Complexity of local residue choices](seeds.md). If the relevant seeds have a total of $o(\log p)$ spare vertices, at most $x^{1/2+o(1)}$ primes in a dyadic interval can approach the quarter via these witnesses. This allows an infinite exceptional sequence.
- [A worked prime example](prime_example.py). A word of hare count 44 and tortoise count zero is repaired using a factor of count five. Independently varying a factor of count 13 gives $130,170,\ldots,530$ in the single row $107903$. These are eleven inclusions checked by direct recurrence, with no assertion about the entire row.

## What would close the gap

It suffices to find infinitely many primes satisfying property 3 of [the transfer theorem](transfer.md). Even the narrower original formula would suffice if a product $A$ of $r$ distinct permitted primes with $\log A\sim r\log r$ has a prime $p=A^{2+o(1)}$ in the residue $D(A)$ along an unbounded sequence. The current analytic proof reaches $\log A/\log p$ arbitrarily close to $13/30$ from below. Its use of the zero-density exponent $30/13$ stops short of $1/2$. The sieve permitting two prime factors and the squarefree binary cut theorem leave the prime condition unresolved.

The most useful independent checks are the interval accounting for zero-count subwords, the recursive weight and prime cutoff estimates, and the conductor split in the explicit formula. The [fundamental lemma](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf#page=1) in the recursive proof uses a fixed sufficiently large sieve parameter. Its constants do not increase with the recursion depth.

## Reproduce the checks

Run **bash verify.sh** in this directory using Python 3.9 or later. Keep rounds four, five and eight in their original locations. The scripts compare exact finite data with the saved text files.

| Replay | What it checks |
|---|---|
| [inverse.py](inverse.py) · [output](inverse.txt) | Lift budgets, charged lengths and congruences on 16,927 words with both counts positive |
| [seeds.py](seeds.py) · [output](seeds.txt) | Compressed series on 4,589 spare roots |
| [recursive_check.py](recursive_check.py) · [output](recursive_check.txt) | Exact rational recovery through two nested levels, including repeated product counts with distinct offsets |
| [transfer_check.py](transfer_check.py) · [output](transfer_check.txt) | 3,906 transfers, including larger examples with 147 zero-count intervals. The length-eight enumeration by itself has none |
| [prime_example.py](prime_example.py) · [output](prime_example.txt) | Eleven completed double-occurrence witnesses checked by direct inverse recurrence |

These finite tests check algebra and combinatorial examples. They do not test asymptotic convergence or the distribution of primes.
