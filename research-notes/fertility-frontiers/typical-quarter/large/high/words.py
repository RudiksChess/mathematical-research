"""Independent forward-stack audit of the donor identities. No project imports."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial, prod

if not __debug__:
    raise SystemExit("Enable assertions")


def canonical(w):
    rank = {x:i for i,x in enumerate(sorted(set(w)))}
    return tuple(rank[x] for x in w)


def stack(w, strict):
    out, pile = [], []
    for x in w:
        while pile and (x > pile[-1] or strict and x == pile[-1]):
            out.append(pile.pop())
        pile.append(x)
    return tuple(out + pile[::-1])


def arrangements(profile):
    left = list(profile)
    w = [0] * sum(profile)

    def visit(i):
        if i == len(w):
            yield tuple(w)
            return
        for j,c in enumerate(left):
            if c:
                w[i] = j
                left[j] -= 1
                yield from visit(i+1)
                left[j] += 1
    yield from visit(0)


@lru_cache(None)
def histogram(profile):
    assert max(profile) <= 2
    h, t = Counter(), Counter()
    for w in arrangements(profile):
        h[stack(w, False)] += 1
        t[stack(w, True)] += 1
    assert sum(h.values()) == sum(t.values()) == factorial(sum(profile)) // 2**profile.count(2)
    return h, t


def counts(w):
    x = canonical(w)
    h,t = histogram(tuple(x.count(i) for i in range(max(x)+1)))
    return h[x],t[x]


def strict_polynomial(w):
    # Every bit mask specifies a partition into nonempty factors.
    c = [0]*len(w)
    for mask in range(2**(len(w)-1)):
        cuts = [0] + [i for i in range(1,len(w)) if mask & (1 << (i-1))] + [len(w)]
        c[len(cuts)-2] += prod(counts(w[a:b])[0] for a,b in zip(cuts,cuts[1:]))
    return c


def times(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def audit(y):
    m = max(y)+1
    w = y+(m,)
    u = w+(-1,-1,m+1)
    v = (m,)+w+(-1,m+1,m+1)
    assert counts(y)[0] and all(counts(w))
    assert counts(u)[1] == counts(w)[1]
    assert counts(v)[1] == counts(y)[1]
    p = strict_polynomial(w)
    assert strict_polynomial(u) == times(p,[1,3,3,1])
    assert strict_polynomial(v) == times(p,[1,3,4,3,1])


def main():
    n_inputs = 0
    n_checked = 0
    for n in range(1,5):
        for k in range(1,n+1):
            for profile in product((1,2),repeat=k):
                if sum(profile)!=n:
                    continue
                for y in arrangements(profile):
                    n_inputs += 1
                    if all(counts(y)):
                        audit(y)
                        n_checked += 1
    print("normalized prefixes through length four",n_inputs)
    print("donors tested with complete strict polynomials",n_checked)
    bad = (3,2,1,4,4)
    audit(bad)
    assert counts(bad)==(1,0)
    print("T-prefix negative control",bad)
    print("H,T on prefix, donor, twist",counts(bad),counts(bad+(5,)),
          counts((5,)+bad+(5,0,6,6)))
    print("forward histogram profiles",histogram.cache_info().currsize)


if __name__ == '__main__':
    main()
