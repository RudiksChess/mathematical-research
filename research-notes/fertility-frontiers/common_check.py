"""Exhaustive postorder recurrence test on every normalized word through seven letters."""
from collections import Counter
from functools import lru_cache
from moments import arrangements, forward


@lru_cache(maxsize=None)
def common(w):
    """Number of inputs producing w under both maps."""
    if not w:
        return 1
    m = max(w)
    r = w.count(m)
    if w[-r:] != (m,)*r:
        return 0
    z = w[:-r]
    return sum(common(z[:i])*common(z[i:]) for i in range(len(z)+1))


def compositions(n):
    if not n:
        yield ()
    for k in range(1,n+1):
        for tail in compositions(n-k):
            yield (k,) + tail


if __name__ == "__main__":
    for n in range(8):
        words = 0
        same = 0
        for profile in compositions(n):
            counts = Counter()
            for w in arrangements(profile):
                words += 1
                h, t = forward(w,True), forward(w,False)
                repeated = [i for i,x in enumerate(w)
                            if any(w[j]==x and max(w[j:i+1])==x for j in range(i))]
                assert (h==t) == all(i+1==n or w[i+1]>=w[i] for i in repeated)
                if h == t:
                    counts[h] += 1
                    same += 1
            for w in arrangements(profile):
                assert common(w) == counts[w]
        print(n, words, same)
