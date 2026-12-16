"""Audit the compressed enumeration and quantify the distribution by prime."""
import csv
import sys
import hashlib
from math import fsum, log, log2, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")


def rows(file):
    with Path(file).open() as stream:
        it = csv.reader(stream)
        next(it)
        for p, *columns in it:
            yield int(p), [list(map(int, s.split())) for s in columns]


def summary(source, cutoff, destination):
    small = dict(rows(Path(__file__).with_name("offsets.csv")))
    pairs = {}
    digest = hashlib.sha256(b"prime,attained\n")
    limit = int(cutoff)
    assert 512 <= limit <= 131072
    with Path(destination).open("w") as stream:
        print("prime,residue_count",file=stream)
        for p, (values,) in rows(source):
            if p > limit:
                break
            assert p not in pairs and values == sorted(set(values))
            assert not values or 0 < values[0] <= values[-1] < p
            if p <= 512:
                assert [values, values] == small[p]
            pairs[p] = len(values)
            digest.update((str(p)+","+" ".join(map(str,values))+"\n").encode())
            print(p,len(values),sep=",",file=stream)
    assert list(pairs) == [p for p in range(2, limit+1) if
                            all(p%i for i in range(2,isqrt(p)+1))]
    print("prime limit",limit,"canonical SHA-256", digest.hexdigest())
    print("limit,primes,pairs,U,local_exponent,dyadic_min,dyadic_median,dyadic_max,mean_unit_fraction")
    old = fsum(s/p for p,s in pairs.items() if p<=8)
    for k in range(4,limit.bit_length()):
        n = 2**k
        hits = [p for p in pairs if p<=n]
        band = [p for p in hits if 2*p>n]
        sizes = sorted(pairs[p] for p in band)
        u = fsum(pairs[p]/p for p in hits)
        mean = fsum(pairs[p]/(p-1) for p in band)/len(band)
        print(n,len(hits),sum(pairs[p] for p in hits),f"{u:.9f}",
              f"{log2(u/old):.7f}",min(sizes),sizes[len(sizes)//2],
              max(sizes),f"{mean:.7f}",sep=",")
        old = u
    if limit == 131072:
        print("limit,U,U*log(y)^2.4/y,log_forecast,relative_error_percent,power_forecast")
        total = lambda n: fsum(t/p for p,t in pairs.items() if p<=n)
        base = total(65536)
        alpha = log2(base/total(32768))
        for n in (4096,8192,16384,32768,65536,81920,98304,114688,131072):
            u = total(n)
            fit = 1.744*n/log(n)**2.4
            power = base*(n/65536)**alpha
            print(n,f"{u:.9f}",f"{u*log(n)**2.4/n:.6f}",f"{fit:.6f}",
                  f"{100*(fit/u-1):+.4f}",f"{power:.6f}",sep=",")


def compare(source, original, tightened, cutoff):
    cap = int(cutoff)
    pack = {}
    for p,(a,) in rows(source):
        if p>cap:
            break
        pack[p] = set(a)
    old = {p:(set(a),set(b)) for p,(a,b) in rows(original) if p<=cap}
    new = {p:(set(a),set(b)) for p,(a,b) in rows(tightened) if p<=cap}
    assert pack.keys() == old.keys() == new.keys()
    for p,vals in pack.items():
        assert old[p][0] == new[p][0]
        assert new[p][0] <= vals == new[p][1] <= old[p][1]
    print("Checked set inclusions on",len(pack),"primes through",cap)
    for label,j in (("original lower",0),("original upper",1)):
        gaps = [(p,r) for p in pack for r in sorted(pack[p]^old[p][j])]
        print(label, "total",sum(len(s[j]) for s in old.values()),"differences",len(gaps))
        print(" ".join(f"{p}:{r}" for p,r in gaps))
    print("Tightened upper equals packing:",sum(map(len,pack.values())))


if __name__ == "__main__":
    if sys.argv[1]=="compare":
        compare(*sys.argv[2:])
    else:
        summary(*sys.argv[1:])
