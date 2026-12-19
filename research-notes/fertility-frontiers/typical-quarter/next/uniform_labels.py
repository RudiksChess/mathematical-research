"""Generate a sufficient pool of odd label offsets for the quartic cover."""
from itertools import accumulate
from math import gcd, prod

LIMIT = 1000
PERIOD = prod((27, 25, 7, 11, 13, 17, 19, 23, 29))

def length(b):
    return 3 + 2 * ((LIMIT // b).bit_length() - 1)

def single(p):                        # z S_1
    return tuple(accumulate(p[1:]))

def double(p):                        # z S_2 + u z^2 S_1
    a = single(p[1:])
    b = (0,) + tuple(accumulate(single(p)))
    return tuple(x + y for x, y in zip(a, b))

def join(p, q, n):
    assert min(len(p), len(q)) >= n
    return tuple(sum(p[i-j] * q[j] for j in range(i+1)) for i in range(n))

def matching(v):                      # z^2 (1-u+u^2) V = z (1+u^2 z) V
    w = v[:2] + tuple(x + y for x, y in zip(v[2:], accumulate(v)))
    return tuple(accumulate(w))

def pool():
    states = [{} for _ in range(LIMIT + 1)]
    seen = [[] for _ in states]
    def add(p, donor=False):
        a, b = p[:2]
        if b <= LIMIT:
            n = length(b)
            assert a > 0 and b >= 2*a and len(p) >= n
            key = p[:n]
            states[b][key] = donor or states[b].get(key, False)

    add(tuple(range(1, length(2)+1)))
    add(tuple((i+1)*(i+2)//2 for i in range(length(3))))
    labels = {}
    for b in range(2, LIMIT+1):
        for p, donor_p in states[b].items():
            a = p[0]
            if PERIOD % b == 0 and gcd(b, p[2]) == 1:
                labels.setdefault(b, set()).add(p[2] % b)
            if 2*b > LIMIT:
                continue
            add(single(p), True)
            add(double(p))
            seen[a].append((p, donor_p))
            for h in range(1, LIMIT//b+1):
                for q, donor_q in seen[h]:
                    c = q[1]
                    x = h*b + a*c
                    if x > LIMIT:
                        break
                    if a == h == 1 and b > 3 and c > 3:
                        continue
                    v = join(p, q, length(x))
                    add(v)
                    if 2*x <= LIMIT:
                        # Two forced blocks before the two identical maxima.
                        f = (0, v[0]) + tuple(t-r for r, t in zip(v, v[1:]))
                        t = double(f)
                        if t[1] >= 2*x:
                            add(t)
                    if (donor_p or donor_q) and x+a*h <= LIMIT:
                        add(matching(v))
    return labels

if __name__ == "__main__":
    for b, residues in pool().items():
        print(b, len(residues), *sorted(residues))
