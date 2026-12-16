"""Group attained residues by their smallest prefix count, checking the old digest."""
from hashlib import sha256
from pathlib import Path
from math import fsum
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
base=Path(__file__).resolve().parents[1]
limit=int(sys.argv[2])
assert limit in (4096,65536)
with (base/"counts.csv").open() as stream:
    next(stream)
    counts={p:n for p,n in (map(int,row.split(",")) for row in stream) if p<=limit}
digest=sha256(b"prime,attained\n")
raw=sha256()
bands={}
with Path(sys.argv[1]).open("rb") as stream:
    line=next(stream)
    raw.update(line)
    assert line==b"prime,residue:minimum_prefix_count\n"
    for line in stream:
        raw.update(line)
        tag,data=line.split(b",")
        p=int(tag)
        values=[]
        a=b=c=0
        for pair in data.split():
            r,h=map(int,pair.split(b":"))
            assert 0<r<p and 0<2*h<=p
            assert not values or r>values[-1]
            values.append(r)
            if h*h<=p:
                a+=1
            elif h**5<=p**3:
                b+=1
            else:
                c+=1
        assert len(values)==counts.pop(p)
        digest.update(tag+b","+b" ".join(str(x).encode() for x in values)+b"\n")
        bands.setdefault(1<<(p-1).bit_length(),[]).append((p,a,b,c))
assert not counts
if limit==65536:
    assert digest.hexdigest()=="6df55e0aadbfde7b9c007e027637d75b3d24b5a98876a904ab4b252aa2cfe7c2"
print("limit,total,sqrt_or_less,between,above_three_fifths,band_weight,high_weight,high_fraction")
for n,rows in sorted(bands.items()):
    if n<32:
        continue
    a,b,c=[sum(row[j] for row in rows) for j in range(1,4)]
    U=fsum((i+j+k)/p for p,i,j,k in rows)
    W=fsum(k/p for p,i,j,k in rows)
    print(n,a+b+c,a,b,c,f"{U:.8f}",f"{W:.8f}",f"{W/U:.8f}",sep=",")
print("ordinary SHA-256",digest.hexdigest())
print("augmented SHA-256",raw.hexdigest())
