"""Independent forward tests, without the inverse recurrence. Python 3.9+."""
from collections import Counter
from itertools import permutations
from math import factorial, log2


def apply(ranks, labels, hare):
    """Keep the input ranks attached to each occurrence through a stack pass."""
    stack, out = [], []
    for x in ranks:
        while stack and (labels[stack[-1]] < labels[x] or
                         (not hare and labels[stack[-1]] == labels[x])):
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])


def profiles(n):
    if not n:
        yield ()
    for k in (1, 2):
        if k <= n:
            for rest in profiles(n-k):
                yield (k,)+rest


def arrangements(prof):
    left = list(prof)
    def rec(w):
        if not any(left):
            yield w
        for i, n in enumerate(left):
            if n:
                left[i] -= 1
                yield from rec(w+(i,))
                left[i] += 1
    yield from rec(())


def five():
    seen, tested, possibilities = 0, 0, Counter()
    for n in range(2, 10):
        for prof in profiles(n):
            if prof[-1] != 2:
                continue
            h,t = Counter(),Counter()
            for x in arrangements(prof):
                ranks = range(n)
                h[tuple(x[j] for j in apply(ranks, x, True))] += 1
                t[tuple(x[j] for j in apply(ranks, x, False))] += 1
                seen += 1
            assert sum(h.values()) == sum(t.values()) == factorial(n)//2**prof.count(2)
            for w, f in h.items():
                assert w[-2:] == (len(prof)-1,)*2
                if f == 5:
                    tested += 1
                    assert t[w] <= 2, (w,t[w])
                    possibilities[t[w]] += 1
    assert tested > 0
    print('Doubled-maximum profiles through length 9:',seen,'inputs,',tested,
          'targets with H=5. T histogram:',sorted(possibilities.items()))


def check_coupling():
    count = 0
    for profile in ((2,1,3), (3,2,1,1), (2,2,2,2), (1,2,3,2)):
        labels = tuple(i for i,k in enumerate(profile) for _ in range(k))
        plain = tuple(range(len(labels)))
        hist = [Counter(),Counter()]
        for ranks in permutations(plain):
            z = apply(ranks,plain,True)
            marked = set()
            for i,a in enumerate(ranks):
                for b in ranks[i+1:]:
                    if labels[b] > labels[a]:
                        break
                    if labels[b] == labels[a]:
                        marked.update([a,b])
            for k in (0,1):
                v = apply(ranks,labels,bool(k))
                hist[k][v] += 1
                assert [x for x in v if x not in marked] == [x for x in z if x not in marked]
            count += 1
        for k in (0,1):
            fibers = Counter()
            for x in arrangements(profile):
                y = tuple(x[j] for j in apply(plain,x,bool(k)))
                fibers[y] += 1
            for v,f in hist[k].items():
                assert f == fibers[tuple(labels[i] for i in v)]
    print('Refinement and deletion coupling:',count,'ranked inputs for both maps')


def entropy():
    print('N   bits per input letter    root toll    partial sum for h')
    partial = 0.0
    a = [0.]
    for n in range(1,10):
        r = tuple(range(n))
        outputs,split = Counter(),Counter()
        for x in permutations(r):
            y = apply(x,r,True)
            outputs[y] += 1
            split[y,x.index(n-1)] += 1
        loss = sum(v*log2(v) for v in outputs.values())/factorial(n)
        z = sum(v*log2(outputs[y]/v) for (y,i),v in split.items())/factorial(n)
        assert abs(loss - z - 2*sum(a)/n) < 1e-9
        assert abs(loss/(n+1) - z/(n+1) - partial) < 1e-9
        a.append(loss)
        partial += 2*z/((n+1)*(n+2))
        print(f'{n}   {loss/n:19.9f}   {z:10.7f}   {partial:17.9f}')


if __name__ == '__main__':
    five()
    check_coupling()
    entropy()
