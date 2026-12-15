"""Compare entire common fiber tables with direct stack runs, for every split."""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from common_check import common
from moments import arrangements, forward


def slots(top):
    yield 0
    for i, x in enumerate(top):
        if not any(top[j] == x == max(top[j:i+1]) for j in range(i)):
            yield i+1


def layouts(profile, cut):
    for letters in arrangements(profile[cut:]):
        top = tuple(x+cut for x in letters)
        if forward(top, True) != forward(top, False):
            continue
        free = list(slots(top))
        # A different negative sentinel goes in each gap. Higher letters
        # separate them, so each will stand for one lower interval.
        marked = list(top)
        for j, pos in reversed(list(enumerate(free))):
            marked.insert(pos, -j-1)
        order = forward(marked, True)
        assert order == forward(marked, False)
        r, f = sum(profile[:cut]), len(free)
        for bars in combinations(range(r+f-1), f-1):
            bounds = (0,) + tuple(x-i for i, x in enumerate(bars)) + (r,)
            yield order, tuple(zip(bounds, bounds[1:]))


def check(profile):
    direct = Counter()
    size = 0
    for x in arrangements(profile):
        size += 1
        y = forward(x, True)
        if y == forward(x, False):
            direct[y] += 1
    tests = 0
    for cut in range(len(profile)+1):
        rebuilt = Counter()
        for order, intervals in layouts(profile, cut):
            tests += 1
            for y in arrangements(profile[:cut]):
                parts = [y[a:b] for a, b in intervals]
                weight = prod(common(part) for part in parts)
                if weight:
                    target = tuple(x for i in order for x in
                                   ((i,) if i >= 0 else parts[-i-1]))
                    rebuilt[target] += weight
        assert rebuilt == direct, (profile, cut)
    print(profile, size, len(direct), sum(direct.values()), tests)


if __name__ == '__main__':
    print('profile inputs targets agreeing-inputs templates')
    for profile in [(), (1,)*5, (2,)*5, (3,)*4, (4,)*3, (5,)*2,
                    (1,3,2,1), (2,1,4,2), (4,2,1,1), (1,2,2,3), (7,)]:
        check(profile)
