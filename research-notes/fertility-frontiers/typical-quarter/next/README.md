# Research round · Multiplicity and growth

[Manuscript PDF](multiplicity-growth.pdf) · [TeX source](multiplicity-growth.tex) · [Subsequent literature review](../../../../literature/where-to-go-next.md)

Research drafts for Rudik Rompich. Codex and three parallel agents proposed constructions, ran computations and drafted the arguments. The new arguments await external review and Lean verification. The subsequent literature review proposes stronger arithmetic estimates.

## Suggested reading order

1. [One set of primes for many multiplicities](simultaneous.md) develops a new way to complete missing letters and generalizes the upper bound. Its prime lower bound relies on the analytic input stated in §5. The inclusion of every multiplicity in the same prime progression is the point of the length correction.
2. [The growing multiplicity transition](transition.md) is the lead result for a manuscript. For $k=\lfloor\alpha\log X/\log\log X\rfloor$ with fixed $\alpha>0$, optimize over row indices in $(X,2X)$ with $\Omega(n)\le B$ for a large enough fixed $B$. On the usual scale, both log width and log height have extremal coefficient $(1-\alpha)_+^2/4$. For example, $\alpha=1/2$ gives $1/16$ with $B=8$ permitted. This proof uses a linear sieve. It bypasses the prime-progression input of §5. The prime-only lower bound at this coefficient remains open for positive $\alpha<1$.
3. [Every large prime](typical.md) gives a separate computer-assisted lower bound on the double-occurrence spectrum. Every sufficiently large prime row contains at least $c p^4/(\log p)^3$ distinct entries of order $p^4$. This is a minimum guarantee. The sharp-quarter paper concerns an upper limit. A polynomial guarantee does not imply the conjectured much faster growth on almost all primes.
4. [Compressed trees](branches.md) proves a proposed lower bound on exact collisions of two cut statistics. Even feasible trees can coincide many times. The assertion concerns some integer counts, without a prime restriction. It gives a reason to focus on distinct arithmetic data before trying to prove a lower bound.
5. [Large square of pairs](diagonals.md) is exploratory. Its power-saving exceptional set and nearly square-root length rely on transfers of three earlier internal lemmas. The finite constructions were checked. The technical transfers still need a line-by-line audit. Do not cite this as established.

## Audit log

- An agent independent of the main construction checked the repeated-letter cap, the filling of high labels, the two product identities and the truncation at the first terminal maximum. The reader should preserve the distinction between the truncated interval used for containment and the untruncated interval used for the spare-slot argument.
- The proposed simultaneous lower error originally omitted an $O(kt/L)$ contribution from the modulus budget. It is included in §1. The second term for primes matches in the smaller range specified there. The almost-prime proof centers the modulus at $(1+\alpha)t/2$, so its displacement cancels to first order.
- In the sieve, $B+1>4/(1-\alpha)$ suffices because the number of prime factors is an integer. The prime-only case cannot follow by substituting $B=1$.
- The quartic proof was checked separately by reconstructing every one of the 2,127 prefix labels and counting preimages by pivot recursion. All residues surviving modulo 23 in the successive cover are eliminated at the 29 stage. The survivor counts describe the growing product modulus, ending at 145,568,097,675.
- The branch certificate was replayed by an additional agent. It uses integer bounds. The last recurrence jump alone is not evidence of the theorem without the weight and feasibility proofs.
- Six explicit words at the prime 9,044,179 and ten further examples were evaluated by an independent binary inverse counter. Its base validation compares 640 map-target cases to exhaustive forward enumeration. The symmetric labels and the second-order expansions are mathematical proof obligations. These finite computations cannot certify the limits.

## Literature and scope

A targeted search used the map names with "joint", "uniform words", "prime rows", "fertility" and "multiplicity", alongside the four project preprints. [Defant and Kravitz](https://arxiv.org/abs/1809.09158) introduced the word maps and individual counting problem. [Defant's Fertility Numbers](https://arxiv.org/abs/1809.04421) treats the permutation setting. [Ganesh, Xia and Ying](https://arxiv.org/abs/2408.05377) concerns set partitions. The [earlier He record](https://zenodo.org/records/24665846) cited by the first project paper now has a removal notice. Preserve the credit and seek a stable copy before public submission. Removal does not by itself establish any conclusion about the mathematics.

The existing project results are [I](https://doi.org/10.5281/zenodo.25224505), [II](https://doi.org/10.5281/zenodo.25224601), [III](https://doi.org/10.5281/zenodo.25266561) and [IV](https://doi.org/10.5281/zenodo.25266600). The internal rounds 6 and 7 already contain an arithmetic finite-row criterion. That criterion and the old two-scale bound are antecedents, not new discoveries in this packet. I found no match for the growing-multiplicity transition or the uniform quartic bound in the targeted search. This is a partial search, with no certification of priority.

## Reproduce

From this directory, with Python 3.9 or later, Bash and a C++17 compiler with UndefinedBehaviorSanitizer, run

    bash verify.sh

[Expected output](verification.txt). For just the main manuscript's tests run `python3 -B simultaneous.py`. To rebuild the PDF and standalone TeX with a full TeX Live installation, run

    python3 build.py ./rendered

The bundled TeX also compiles directly with pdfLaTeX. The auxiliary notes use relative links to earlier rounds in the research checkout. They are included as research leads. The main manuscript and all test programs can be read and run without those earlier directories.
