# Mathematical research · Rudik Rompich

[Portfolio](https://rudikschess.github.io/mathematical-research/) · [Academic contact](mailto:rom19857@uvg.edu.gt) · [Preprints](publications/) · [Proof index](formalizations/) · [Research questions](open-problems/)

I work on combinatorics, mathematical logic and verified algorithms. This repository collects my research notes, computational experiments and links to formal proofs. Each paper has its own repository so its manuscript, Lean version and verification history can be cited together.

## Featured work

**[Stack-sorting fertilities of uniform words](https://github.com/RudiksChess/stack-sorting-fertility)** · December 2026 · GitHub preprint

For either stack-sorting map and any fixed multiplicity of at least two, every nonnegative integer occurs as a preimage count. The word may depend on the map. [Read the PDF](https://raw.githubusercontent.com/RudiksChess/stack-sorting-fertility/main/paper/main.pdf) or inspect the [main theorem in Lean](https://github.com/RudiksChess/stack-sorting-fertility/blob/main/Fertility/Function.lean).

The [joint counts experiment](research-notes/equal-counts.md) asks what happens when the target word must be the same for both maps.

## Selected projects

| Project | Scope |
| --- | --- |
| [Thesis formalizations](https://github.com/RudiksChess/lean_execution) | Kalmár-style propositional completeness and correctness of Quicksort |
| [Community contributions](formalizations/#community-contributions) | Lean proof maintenance in the Riemann hypothesis project |
| [Lean para matemáticos](https://tesis.rudiks.com/) | Interactive introduction to Lean 4 in Spanish |

## Research workspace

- [Open questions](open-problems/) and [conjectures](conjectures/) separate questions under investigation from precise proposed statements.
- [Literature](literature/) records source questions and related work.
- [Experiments](experiments/) contains executable searches and their data. [Research notes](research-notes/equal-counts.md) explain what the computations establish.
- [Project template](templates/project.md) and [arXiv checklist](publications/arxiv.md) support new work.

The [website](docs/) runs directly from this repository. Preview it locally with `python3 -m http.server 8080 --directory docs`. The static page uses no external scripts. OpenAI Codex assisted with the portfolio, experiment and notes. The paper describes its own use of AI in Section 6.
