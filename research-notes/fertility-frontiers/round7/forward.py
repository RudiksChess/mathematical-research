"""Independent forward stack tally for each assignment of first and last ties."""
from collections import Counter
from itertools import product
from mixed import score


def transform(word, policy):
    stack, output = [], []
    for a in word:
        while stack and (stack[-1] < a or (stack[-1] == a and policy[a] == 'T')):
            output.append(stack.pop())
        stack.append(a)
    return tuple(output + stack[::-1])


def compare(n):
    tested = 0
    for d in range(1, n+1):
        words = [w for w in product(range(d), repeat=n) if len(set(w)) == d]
        for policy in product('HT', repeat=d):
            histogram = Counter(transform(w, policy) for w in words)
            for w in words:
                assert histogram[w] == score(w, policy, 0)(0), (w, policy)
            tested += len(words)
    return tested


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for size in range(1, 7):
        print(size, compare(size), sep='\t')
