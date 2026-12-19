"""Check the quartic word rules directly by the binary inverse recurrence."""
from functools import lru_cache
from uniform_labels import single, double, matching, join

@lru_cache(None)
def count(w, hare):
    if not w:
        return 1
    m = w[-1]
    if m < max(w):
        return 0
    return sum(count(w[:i], hare)*count(w[i:-1], hare)
               for i in range(len(w))
               if m not in (w[:i] if hare else w[i:-1]))

@lru_cache(None)
def cut(w, k):
    if not k:
        return count(w, True)
    return sum(count(w[:i], True)*cut(w[i:], k-1)
               for i in range(len(w)+1))

def series(w, n=7):
    return tuple(cut(w, i) for i in range(n))

def above(w, b):
    return tuple(x+max(b)+1 for x in w)

def fresh(w):
    return (max(w)+1,)

def check(w, vector):
    assert max(w.count(a) for a in w)<=2
    assert count(w, True)>0 and count(w, False)>0
    assert series(w, len(vector)) == vector

def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    words = [(0,), (0,0), (0,1), (0,1,1), (1,0,2), (0,0,1,2), (0,1,0,1,2,2)]
    words = [w for w in words if count(w,True) and count(w,False)]
    for w in words:
        g = series(w)
        check(w+fresh(w), single(g))
        check(w+fresh(w)*2, double(g))
        donor = w+fresh(w)
        a, d = series(donor, 2)
        b, t = count(w,False), count(donor,False)
        for k in range(6):
            assert series(donor,2)==(a,d+2*k*a)
            assert count(donor,False)==t+2*k*b
            donor = (max(donor),)+donor+fresh(donor)
        for other in words:
            p = above(other,w)
            v = join(series(p), g, 7)
            check(p+w+fresh(p),v)
            f = (0,v[0])+tuple(y-x for x,y in zip(v,v[1:]))
            check(p+w+fresh(p)*2,double(f))
            donor = w+fresh(w)
            p = above(other,donor)
            check(p+fresh(w)+donor+fresh(p)*2,
                  matching(join(series(p),series(donor),7)))
    print(len(words), "positive words,", len(words)**2, "ordered pairs, six wrap depths")
    print("All direct checks passed.")

if __name__ == "__main__":
    main()
