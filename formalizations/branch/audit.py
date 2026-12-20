"""Check the exact theorem dependencies printed by Lean 4.29.0."""
import re
import sys

log = sys.stdin.read()
print(log, end="")
standard = {"propext", "Classical.choice", "Quot.sound"}
finite = {
    f"Branch.{name}._native.native_decide.ax_1_{index}"
    for name, index in [
        ("goodEight", 1), ("goodEleven", 1), ("goodSeven", 1),
        ("noSeven", 1), ("noSix", 1), ("noTen", 2), ("FiniteCheck.checked", 1)
    ]
}
expected = {
    "Branch.large_primes": standard,
    "Branch.universal_iff_raw": standard,
    "Branch.expanded": standard | finite,
    "Branch.rompich_branch_theorem": standard | finite,
    "Branch.raw_classification": standard | finite,
    "Branch.Higher.no_order_five": {"propext", "Quot.sound"},
    "Branch.Higher.fiber": {"propext", "Quot.sound"},
}
found = {
    name: {a.strip() for a in axioms.split(",")}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
}
if found != expected:
    for name in sorted(found.keys() | expected.keys()):
        if expected.get(name) != found.get(name):
            print(name, "unexpected difference", found.get(name, set()) ^ expected.get(name, set()))
    sys.exit("The axiom lists differ from the recorded audit.")
print("Axiom audit passed for all seven declarations.")
