"""Verify mixed.md with the inverse-cut evaluator of Round 7. Python 3.9+."""
import importlib.util
from collections import Counter
from itertools import count, product
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "r7mixed", Path(__file__).resolve().parents[1] / "round7" / "mixed.py")
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)
TYPES = ("HH", "TT", "HT", "TH")


def words(length):
    for width in range(1, length + 1):
        for w in product(range(width), repeat=length):
            if len(set(w)) == width:
                yield w, width


def exhaustive():
    seen = eq1 = eq2 = finite = 0
    for l in range(1, 6):
        for w, width in words(l):
            c = Counter(w)
            # Reuse each single-map computation across pairs.
            data = {s: ref.data(w, tuple(a + a for a in s), 0)
                    for s in product("HT", repeat=width)}
            for signs in product(TYPES, repeat=width):
                a, f = data[tuple(s[0] for s in signs)]
                b, g = data[tuple(s[1] for s in signs)]
                h, r = [sum(c[x] - 1 for x in c if signs[x] == kind)
                        for kind in ("HT", "TH")]
                e, d = ref.omega(f) + r + b - a, h + r + b - a
                assert min(e, d) >= 0
                if not e:
                    eq1 += 1
                    assert g <= ref.catalan(2 * f - 2)
                if not d:
                    eq2 += 1
                    assert g <= f
                k = c[width - 1]
                if k >= 2 and signs[-1] == "HT" and a == b == 0:
                    if r + min(h - (k - 1), ref.omega(f)) < k:
                        finite += 1
                        assert g <= ref.catalan(2 * f - 2)
                seen += 1
    print("Assignments through length 5", seen, "e=0", eq1, "d=0", eq2,
          "bound (1) with both counts positive", finite)


def witness(k, n, shift):
    assert k >= 2 and n >= 1 and shift >= 0
    fresh = count()
    X = ref.tight(n - 1, fresh) if n > 1 else []
    if k == 2:
        L = ref.tight(shift + 1, fresh)
        singles = sorted(a for a, c in Counter(X + L).items() if c == 1)
        R = [singles.pop(0)] if len(singles) % 2 else [-1, -1]
        for a, b in zip(singles[::2], singles[1::2]):
            R = ref.join([a], R, b)
        P = [next(fresh)] * 2
        head = [next(fresh)] * 2
        low = [] if n > 1 else [-2, -2]
        u, z, m = (next(fresh) for _ in range(3))
    else:
        leaves = [[a] for a, c in Counter(X).items() for _ in range(k - c)]
        j, e = divmod(shift, k + 1)
        for i in range(k + j):
            a = next(fresh)
            leaves.extend([[a], [a] * (k - 1)] if i < e else [[a] * k])
        E1, E2, E3 = ([next(fresh)] * k for _ in range(3))
        L = [next(fresh)] * k
        roots = []
        for right in leaves:
            roots.append(next(fresh))
            L = ref.join(L, right, roots[-1])
        h2, h1, p, u, z, m = (next(fresh) for _ in range(6))
        P = ref.join([h1] * (k - 1), [h2] * (k - 1), p)
        q = [h1, h2] + roots[::-1]
        R = ref.join(E3, E2, q[-1])
        R = ref.join(R, E1, q[-2])
        for i in reversed(range(len(roots))):
            R = ref.join(R, [q[i + 2]] * (k - 2), q[i])
        head = [u] * (k - 2) + [p] * (k - 1)
        low = [-i for i in range(1, k - (2 if n > 1 else 1)) for _ in range(k)]
    if n > 1:
        B = head + L + low
        w = B + [z] * k + P + R + [u] + X + [u] + [m] * k
        target = len(B) + 1
    else:
        C = head + R + low
        w = C + [z] * k + P + L + [u] * 2 + [m] * k
        target = len(P) + len(L) + 1
    return w, {m: "HT", z: "TH", u: "HT" if n > 1 else "TH"}, target


def constructions():
    seen = maximum = 0
    for k, n in product(range(2, 7), (1, 2, 3, 6)):
        for shift in (0, 1, k, k + 1, 2 * k + 1):
            w, high, target = witness(k, n, shift)
            if not shift:
                start = target
            assert target == start + shift
            assert set(Counter(w).values()) == {k}
            assert sorted(set(w))[-3:] == sorted(high)
            for policy in (*TYPES, None):
                signs = {x: policy or TYPES[x % 4] for x in w}
                signs.update(high)
                pair = tuple(ref.score(w, signs, side)(0) for side in (0, 1))
                assert pair == (n, target), (k, n, shift, policy, pair, target)
                maximum = max(maximum, len(w))
                seen += 1
    print("Uniform constructions", seen, "maximum length", maximum)


if __name__ == "__main__":
    exhaustive()
    constructions()
