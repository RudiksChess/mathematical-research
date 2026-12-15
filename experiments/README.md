# Exact enumeration

Run `python3 experiments/joint.py` from the repository root with Python 3.9 or newer. No third-party packages are required. The command regenerates [joint.csv](joint.csv). Check for unexpected changes with `git diff --exit-code -- experiments/joint.csv`.

Each row fixes the multiplicity k, alphabet size, hare count and tortoise count. The final columns give the number of target words with this pair and the lexicographically first target. Treat the target as text. The search covers k = 2 with one to five letters and k = 3 with two or three letters.

[Interpretation and checks](../research-notes/equal-counts.md)
