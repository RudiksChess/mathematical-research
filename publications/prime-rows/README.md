# Prime and composite rows in the joint stack-sorting spectrum

Rudik Rompich · December 2026 · [Zenodo preprint](https://doi.org/10.5281/zenodo.25266561)

[Read the nine-page paper](main.pdf) · [LaTeX source](main.tex) · [Standalone source archive](arxiv-source.zip)

Fix the hare preimage count of a word with two copies of every letter.
How many tortoise preimage counts can occur on the same target?
The paper shows that for a first count at least two the answer is finite
exactly for primes. It also gives a growth theorem and studies the series
that records each attainable pair once.

## Proof status

[Rows.lean](../../formalizations/prime-quarter/Rows.lean) proves the finite and cofinite classification using prime localization and the earlier composite construction. The [expanded statement and three supporting results](../../formalizations/prime-quarter/rows.txt) passed the axiom check. The written proof instead uses Lemma 6 and Proposition 7. The explicit numerical bound in Theorem 1 remains a written argument.
Corollary 9 applies the classification to the generating function. It uses
Christol's theorem over finite fields. The growth theorem uses a separate
construction and the prime number theorem in fixed arithmetic progressions.

[Seven Lean certificates](../../research-notes/fertility-frontiers/round5/Row17.lean)
verify the positive examples for the row at 17. The exclusions use both
the written mathematics and an exhaustive bounded computation. The
[progression certificate](../../research-notes/fertility-frontiers/round5/Progression.lean)
is a separate result. This repository contains no claim of external review,
journal acceptance or arXiv submission for this preprint.

## Reproduction

From this directory use Python 3.9 or later and pdfLaTeX with the packages
listed in the source. Keep the repository layout for the forward simulation.

    (cd ../../formalizations/prime-quarter && bash verify.sh --replay)
    python3 -B check_rows.py | diff -u table.txt -
    python3 -B package.py
    (cd ../../research-notes/fertility-frontiers && bash verify.sh --lean)

The first command runs the classification and core checks. The second reproduces the two table rows separately and tests
the two parts of Lemma 6 on small words. It enumerates 425,062 inputs
of multiplicity at most two through length eight and 113,400 paired
inputs of length ten. The independent bounded checks are recorded in
[table.txt](table.txt). The third command checks the archive against
the source, extracts it to a temporary directory and compiles it there.
To regenerate the PDF and archive, use the same command with the
additional argument --build. The fourth command needs the
[pinned Lean project and compiler](../../research-notes/fertility-frontiers/README.md).

The draft cites the original authors and the earlier joint manuscript.
See the disclosure in Section 8 for the role of OpenAI Codex and its agents.
