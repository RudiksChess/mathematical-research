"""Finite part of the 53-branch lemma for p >= 11. Only Python 3.9+."""
from math import comb, isqrt


def record(q, p):
    # Use a positive odd representative even when p is a prime square.
    q += (q % 2 == 0) * p
    a = q // 2
    c = [comb(a, i) + comb(a+1, i) for i in range(1, 6)]
    w = [0]
    for i in range(1, 5):
        w.append((c[i]*i - sum(c[i-j]*w[j] for j in range(1, i))) * pow(q, -1, p) % p)
    return tuple((w[i] + (-1)**i*w[1]) % p for i in range(2, 5))


def pair_set(p, h):
    return {tuple((a+b) % p for a, b in zip(record(q, p), record(h*pow(q,-1,p) % p, p)))
            for q in range(1,p)}


def shift(x, a, b, c, p, masks):
    # Index of (x0,x1,x2) is x0+p*x1+p^2*x2. Rotate each digit separately.
    for i, d in enumerate((a,b,c)):
        if d:
            t = p**i
            m = masks[i][d]
            x = ((x&m) << (d*t)) | ((x & ~m) >> ((p-d)*t))
    return x


def half(p, h):
    group = p**3
    masks = []
    for i in range(3):
        t = p**i
        pattern = ((1 << (group)) - 1) // ((1 << (p*t)) - 1) if i < 2 else 1
        masks.append([pattern*((1 << ((p-d)*t))-1) for d in range(p)])
    pairs = pair_set(p,h)
    T = 1
    for k in range(1,13):
        U = 0
        for a,b,c in pairs:
            U |= shift(T, a, b, c, p, masks)
        T = U
        if T.bit_length() > group:
            raise ArithmeticError("bit overflow")
        size = bin(T).count('1')
        if size*2 > group:
            if p <= 23:
                plain={(0,0,0)}
                for _ in range(k):
                    plain = {((x+a)%p, (y+b)%p, (z+c)%p) for x,y,z in plain for a,b,c in pairs}
                assert size == len(plain)
                assert T == sum(1 << (x+p*y+p*p*z) for x,y,z in plain)
            return k,size


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("p pair-product pairs-per-half size twice-size-minus-p^3")
    for p in range(11,127):
        if any(p%d == 0 for d in range(2,isqrt(p)+1)):
            continue
        h = 2 if p == 23 else 1
        res = half(p,h)
        assert res is not None, p
        k,size = res
        assert 4*k+5 <= 53
        print(p,h,k,size,2*size-p**3,flush=True)
    # r=49, Parseval and the nonprincipal bound. Square both sides.
    assert 127**6 * (64*127)**47 < 126**94
    print("Fourier margin holds at 127.")


if __name__ == "__main__":
    check()
