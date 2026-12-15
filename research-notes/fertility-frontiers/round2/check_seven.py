"""Forward simulation of every normalized input with multiplicities ≤2.

The parameter is an optional maximum word length, default 8. The full
five-double profile is run separately. Python 3.9+, standard library only.
"""
from collections import Counter
import sys


def run(w, tortoise):
    output, stack = [], []
    for letter in w:
        while stack and (stack[-1] < letter or tortoise and stack[-1] == letter):
            output.append(stack.pop())
        stack.append(letter)
    return tuple(output + stack[::-1])


def profiles(n):
    if n == 0:
        yield ()
    for head in (1, 2):
        if head <= n:
            for tail in profiles(n-head):
                yield (head,) + tail


def words(counts, w=()):
    if not any(counts):
        yield w
    for i, c in enumerate(counts):
        if c:
            counts[i] -= 1
            yield from words(counts, w+(i+1,))
            counts[i] += 1


def normalize(w):
    ranks = {c:i+1 for i,c in enumerate(sorted(set(w)))}
    return tuple(ranks[c] for c in w)


def balance(w):
    return sum((x < y) - (x > y) for x,y in zip(w,w[1:]))


def trial(rows, known=None):
    num = tested = rigid = 0
    histogram = Counter()
    for profile in rows:
        h,t = Counter(),Counter()
        for x in words(list(profile)):
            h[run(x,False)] += 1
            t[run(x,True)] += 1
            num += 1
        for w, v in h.items():
            if v > 7:
                continue
            tested += 1
            delta = balance(w)
            if delta > 2 or v == 7 and delta > 1:
                raise ValueError(('balance',w,v,delta))
            if known is not None:
                if v == 2 and delta == 1:
                    rigid += 1
                    n2 = sum(known.get(normalize(w[:i]),0) * known.get(normalize(w[i:]),0)
                             for i in range(1,len(w)))
                    if (len(w)==2 and n2!=1) or (len(w)!=2 and n2<4):
                        raise ValueError(('rigidity',w,n2))
            if v == 7 and len(w)>1 and w[-1]==w[-2]:
                histogram[t[w]] += 1
                if t[w] > 1 and len(w) != 5:
                    raise ValueError(('doubled maximum',w,v,t[w]))
        if known is not None:
            known.update(h)
    return num,tested,rigid,dict(sorted(histogram.items()))


if __name__ == '__main__':
    known = {}
    print('family | inputs | targets with 1 ≤ H ≤ 7 | rigidity checks | T histogram for H=7, double maximum')
    for n in range(1, int(sys.argv[1] if len(sys.argv)>1 else 8)+1):
        print(n,*trial(profiles(n),known),sep=' | ',flush=True)
    print('5 doubles', *trial([(2,)*5]), sep=' | ')
    for code, expected in [('21321344', 1), ('1214433255', 0)]:
        w = tuple(map(int,code))
        result = tuple(sum(run(x,mode) == w for x in words([2]*max(w))) for mode in [False,True])
        if result != (7,expected):
            raise ValueError((code,result))
        print(code,result)
