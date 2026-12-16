"""Dyadic census of offsets requiring both large prefixes and distinct forks."""
import sys
from hashlib import sha256
from pathlib import Path
from math import fsum

if not __debug__:
    raise SystemExit("Run with assertions enabled")
limit = 65536
caps = (1, 2, 4, 8, 16, 32, 64, 128, 1024)
exponents = ((3, 5), (3, 4), (4, 5))
prefix = sha256(b"prime,residue:minimum_prefix_count\n")
raw = sha256()
first = {}
band = {}
maxima = {}
with Path(sys.argv[1]).open("rb") as stream:
    line = next(stream)
    raw.update(line)
    assert line == b"prime,residue:min_prefix:min_fork:min_root\n"
    for line in stream:
        raw.update(line)
        label, data = line.split(b",")
        p = int(label)
        assert 2 <= p <= limit
        cells = data.split()
        prefix.update(label + b"," + b" ".join(
            x.rsplit(b":", 2)[0] for x in cells) + b"\n")
        top = 1 << (p-1).bit_length()
        counts = {}
        thresholds = [(i,j,p**i) for i,j in exponents]
        for cell in cells:
            a,b,f,r = map(int, cell.split(b":"))
            assert 0 < a < p and 2*b <= p and 0 <= r <= f
            assert f != 1 and r != 1 and (f == 0 or f*(f+1) <= b)
            for i,j,t in thresholds:
                if b**j <= t:
                    break
                level = f"{i}/{j}"
                maxima[level] = max(maxima.get(level,(0,)), (f,p,a,b,r))
                key = (level,0)
                counts[key] = counts.get(key,0)+1
                for cap in caps:
                    if f <= cap:
                        break
                    key = (level,cap)
                    counts[key] = counts.get(key,0)+1
                    first.setdefault(key,(p,a,b,f,r))
                    if r > cap:
                        key = (level,-cap)
                        counts[key] = counts.get(key,0)+1
        counts['all'] = len(cells)
        row = band.setdefault(top,{})
        for key,count in counts.items():
            row.setdefault(key,[]).append((count,count/p))
print("band_end,beta,B,all,high,both,both_root,weight_high,weight_both,fraction_of_all_weight")
for top,row in sorted(band.items()):
    if top < 256:
        continue
    def num(key):
        return sum(n for n,_ in row.get(key,()))
    def mass(key):
        return fsum(q for _,q in row.get(key,()))
    for i,j in exponents:
        k = f"{i}/{j}"
        for cap in caps:
            if not num((k,cap)) and cap != 1:
                break
            w = mass((k,cap))
            print(f"{top},{k},{cap},{num('all')},{num((k,0))},{num((k,cap))},"
                  f"{num((k,-cap))},{mass((k,0)):.8f},{w:.8f},{w/mass('all'):.8f}")
print("First joint hits by (beta,B) as (p,a,b_min,f_min,r_min)")
for k,v in sorted(first.items()):
    print(k,v)
print("Maxima by beta as (f_min,p,a,b_min,r_min)", maxima)
print("Prefix SHA-256", prefix.hexdigest())
assert prefix.hexdigest() == '704d186d15b1b96af7836408600058c5d6308aa717effaaa055b59616195ffd4'
print("Fork SHA-256", raw.hexdigest())
