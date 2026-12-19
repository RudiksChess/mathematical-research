"""Use the verified label constructors for a union of coprime CRT periods."""
from pathlib import Path
from math import prod
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "next"))
import uniform_labels as ui

BASE = 9 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29
AUXILIARIES = (31, 37, 41, 43, 47)

if __name__ == "__main__":
    ui.PERIOD = BASE * prod(AUXILIARIES)
    for a, residues in ui.pool().items():
        print(a, len(residues), *sorted(residues))


def check_example(pool):
    """Independent direct test of the first uncovered base class and all 31 lifts."""
    from itertools import combinations
    from math import gcd
    x, p = 8923714801, 31
    moduli = sorted(h for h in pool if BASE % h == 0)
    assert gcd(x, BASE) == 1
    # For a fixed product A, each h needs just one prescribed offset.
    def accepts(a, h):
        return x * pow(a // h, -1, h) % h in pool[h]

    for hs in combinations(moduli, 4):
        a = prod(hs)
        if BASE % a or any(gcd(h, a // h) != 1 for h in hs):
            continue
        assert not all(accepts(a, h) for h in hs)
    extensions = set()
    for hs in combinations(moduli, 3):
        b = prod(hs)
        if BASE % b or any(gcd(h, b // h) != 1 for h in hs):
            continue
        for d in pool:
            if d % p or (BASE * p) % d or gcd(b, d) != 1:
                continue
            if not all(accepts(b * d, h) for h in hs):
                continue
            for j in range(p):
                y = x + j * BASE
                if y * pow(b, -1, d) % d in pool[d]:
                    extensions.add(y % p)
    assert extensions == set(range(1, p))
    print("First missed class checked directly, all 30 auxiliary lifts covered")
