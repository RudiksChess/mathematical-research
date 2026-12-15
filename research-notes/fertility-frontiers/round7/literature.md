# Literature check for the joint uniform-word dichotomy

15 December 2026. I did not find an independent source stating the finite versus cofinite criterion $\Omega(n)\ge k$, its minimum-cut equality argument, or the exact positive rows below $2^k$. The available evidence leaves priority open.

## Closest results and attribution

* Defant and Kravitz, [*Stack-sorting for words*](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=13), *Australasian Journal of Combinatorics* 77 (2020), 51–68. Theorem 4.1 already gives every equal pair $(f,f)$ on unrestricted words. [Page 65, Question 5.4](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p051.pdf#page=15) asks about the two individual images on double-occurrence words. The same page invites work on words with exactly one preimage. The new unit-row observation addresses part of that invitation. The finite/cofinite row question goes beyond Question 5.4.
* Zixuan He, [*Fertility and two-pass sorting of repeated-letter words*](https://doi.org/10.5281/zenodo.24665846), addresses both individual images at multiplicity two. The [registered abstract](https://api.datacite.org/dois/10.5281/zenodo.24665846) explicitly distinguishes the maps. Rudik Rompich’s [uniform-word preprint](https://doi.org/10.5281/zenodo.25224505) extends individual attainment to all fixed multiplicities, and his [joint double-occurrence preprint](https://doi.org/10.5281/zenodo.25224601) already gives the cofinite composite construction for $k=2$. The earlier [prime-rows manuscript](https://github.com/RudiksChess/mathematical-research/blob/2e7fae1/publications/prime-rows/main.tex) should also be credited as an antecedent to the finite side. The strongest new claim to foreground is the exact transition at the number of prime factors with multiplicity for all $k$, including the larger class on the finite side.
* Nearby journal results use the same or related operators for different statistics. Chen, Luo and Zhang, [*Annals of Combinatorics*](https://doi.org/10.1007/s00026-025-00791-w), address iteration counts, as shown in their [MAA abstract 36](https://maa.org/wp-content/uploads/2025/07/MAA-MathFest-2025-Student-Poster-Session-Abstract-Book.pdf#page=14). Campbell and Rampersad, [*Discrete Mathematics & Theoretical Computer Science* 28:3, article 27](https://dmtcs.episciences.org/articles/18117/download), study subword complexity under the two maps. Defant’s [*Fertility numbers*](https://intlpress.com/site/pub/files/_fulltext/journals/joc/2020/0011/0003/JOC-2020-0011-0003-a006.pdf) proves multiplicative facts about the single permutation map. The arithmetic novelty claim should concern the bivariate joint spectrum. Automaticity of prime-related sequences is classical, see [Hartmanis and Shank](https://ecommons.cornell.edu/entities/publication/a065595f-9181-4c54-833f-dd743aff69e3) and [Coons, 2010](https://www.numdam.org/item/JTNB_2010__22_2_339_0/).

## Search coverage and limits

I checked [DBLP volume 77](https://dblp.org/db/journals/ajc/ajc77.html), [Gallian’s program bibliography](https://www.d.umn.edu/~jgallian/progbib.html), the 11 titles returned by [OpenAlex’s cited-by query](https://api.openalex.org/works?filter=cites:W2893279753&per_page=100), a [Crossref bibliographic search](https://api.crossref.org/works?query.bibliographic=stack%20sorting%20fertility%20words&rows=15&select=title,DOI), and DataCite searches for [the two operator names](https://api.datacite.org/dois?query=descriptions.description%3A%22hare%20and%20tortoise%22%20AND%20descriptions.description%3Aword%2A) and stack-sorting titles. The web searches combined the operator names with “joint”, “fertility”, “preimages”, “multiplicity”, “prime factors” and “cofinite”. The OEIS search found [A001222](https://oeis.org/A001222) for $\Omega$, [A001358](https://oeis.org/A001358) for semiprimes, [A319253](https://oeis.org/A319253) for doubly sorted permutations and [A001764](https://oeis.org/A001764) and [A002293](https://oeis.org/A002293) citing Defant–Kravitz. I found no joint row criterion in those checks.

Coverage is incomplete. Some records were available only as metadata, abstracts or index snippets. I checked the Zenodo records through DataCite, and the Chen–Luo–Zhang topic through the authors’ conference abstract. I did not inspect every article in full. Semantic Scholar rate-limited its citation query. I did not search subscription-only MathSciNet records or obtain an exhaustive zbMATH citation graph. Recent unindexed deposits and differently named results remain possible.

## Additional arXiv and transformation searches

The arXiv version of [Defant and Kravitz](https://arxiv.org/abs/1809.09158)
includes inverse-count material that the journal's Remark 1.2 discusses
separately. [Defant's fertility paper](https://arxiv.org/abs/1809.04421)
addresses a multiplicatively closed set of possible counts for a
single map. Multiplication alone is therefore insufficient as a
novelty claim.

Queries combining “stack-sorting”, “preimages”, “words”, “repeated
letters”, “signed”, “permutree” and the two operator names also turned
up [Defant's Coxeter stack-sorting operators](https://arxiv.org/abs/2104.03215)
and [Ganesh, Xia and Ying on stack-sorting for set partitions](https://arxiv.org/abs/2408.05377).
The former uses congruences on Coxeter groups. The latter treats
pattern-avoiding stacks and inverse counts on sock sequences. These
are useful comparisons for the [letter-dependent extension](mixed.md).
The abstracts checked do not establish an equivalence with our
letter-dependent first/last-maximum rule. Before asserting that the
operators themselves are new, check permutation standardizations with
ties resolved independently within each value. The more specific claims
to test for overlap are the two-versus-three active-letter result and
the single-reversal progression.
