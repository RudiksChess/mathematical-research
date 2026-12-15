"""Compare public statement files and verification reports. Does not run Lean."""

from hashlib import sha256
from subprocess import check_output

commit = "72fead102f663d5c7a407964a13dc0cf9d977207"
mathlib = "56a005855ea17e0b0958f73ec801ae140b0a1679"
raw = "https://raw.githubusercontent.com/"
project = f"{raw}lsernau/grh-lean/{commit}/grh-compact/"
logs = "https://math.mit.edu/~drew/shortgrh/"


def check(url, phrases):
    data = check_output(
        [
            "curl",
            "--fail",
            "--silent",
            "--show-error",
            "--location",
            "--retry",
            "2",
            "--max-time",
            "50",
            url,
        ]
    )
    for phrase in phrases:
        if phrase.encode() not in data:
            raise ValueError(f"Missing {phrase!r} at {url}")
    print(sha256(data).hexdigest(), url)


check(
    project + "src/Statements.lean",
    [
        "def DirichletLZerosOnLine : Prop",
        "∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)",
        "0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2",
    ],
)
check(
    project + "src/Main.lean",
    [
        "theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh",
    ],
)
check(project + "lake-manifest.json", [mathlib])
check(
    f"{raw}leanprover-community/mathlib4/{mathlib}/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean",
    [
        "lemma LFunction_modOne_eq",
        "lemma LFunction_eq_LSeries",
        "differentiableAt_LFunction",
    ],
)
check(
    logs + "compact-axioms.log",
    [
        "'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "Exit status: 0",
    ],
)
check(
    logs + "compact-standalone-con-ron-compare.log",
    [
        "theorem LFunction_eq_zero_re justified by the solution",
        "Exit status: 0",
    ],
)
check(
    logs + "compact-lake-comparator-paranoid-remote.log",
    [
        "Your solution is okay!",
        "Exit status: 0",
    ],
)
