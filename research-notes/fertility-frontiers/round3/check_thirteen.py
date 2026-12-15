"""Finite part of the H=13 argument. Standard-library Python 3.9+.

No inverse recursion is used for the two finite reductions. Inverse
cuts are used for the six individual witnesses only.
"""
from collections import Counter
from functools import lru_cache


def profiles(n):
    if n == 0:
        yield ()
    for k in (1,2):
        if k <= n:
            for rest in profiles(n-k):
                yield (k,) + rest


def arrangements(counts, prefix=()):
    if not any(counts):
        yield prefix
        return
    for j, freq in enumerate(counts):
        if freq:
            counts[j] -= 1
            yield from arrangements(counts, prefix+(j+1,))
            counts[j] += 1


def run(w, tortoise):
    out, stack = [], []
    for x in w:
        while stack and (stack[-1] < x or tortoise and stack[-1] == x):
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])


def norm(w):
    ranks = {x:r+1 for r,x in enumerate(sorted(set(w)))}
    return tuple(ranks[x] for x in w)


def delta(w):
    return sum((x < y) - (x > y) for x,y in zip(w,w[1:]))


def split(w, counts):
    return sum(counts[norm(w[:i])] * counts[norm(w[i:])] for i in range(1,len(w)))


def reductions():
    h,t = Counter(), Counter()
    for n in range(1,7):
        for profile in profiles(n):
            for w in arrangements(list(profile)):
                h[run(w,False)] += 1
                t[run(w,True)] += 1
    total, core, root = 0, Counter(), Counter()
    for profile in profiles(6):
        for w in arrangements(list(profile)):
            total += 1
            if h[w] == 2 and delta(w) == 1 and split(w,h) == 9:
                if max(delta(w[:i]) for i in range(1,7)) > 1:
                    raise AssertionError(('core prefix',w))
                core[t[w]] += 1
            if profile == (2,2,2) and not h[w] and split(w,h) == 2 and delta(w)==0:
                root[2*t[w]+split(w,t)] += 1
    if total != 3690 or set(core)!={2,4,6} or set(root)!={2,7}:
        raise AssertionError((total,core,root))
    print('Normalized six-position inputs and targets:', total)
    print('Core P, T(P) histogram:', sorted(core.items()))
    print('Two-block X, T(Xnn) histogram:', sorted(root.items()))


@lru_cache(None)
def inverse(w, tortoise):
    if not w:
        return 1
    if max(w) != w[-1]:
        return 0
    return sum(inverse(w[:i], tortoise)*inverse(w[i:-1],tortoise)
               for i in range(len(w))
               if w[-1] not in (w[i:-1] if tortoise else w[:i]))


if __name__ == '__main__':
    reductions()
    for code, expected in [('121433554266',0), ('531322445166',1), ('13221344',2),
                           ('63234256411577',4), ('63232456411577',6), ('21132344',7)]:
        w=tuple(map(int,code))
        result=(inverse(w,False),inverse(w,True))
        if result!=(13,expected) or set(Counter(w).values())!={2}:
            raise AssertionError((code,result))
        print(code,result)
