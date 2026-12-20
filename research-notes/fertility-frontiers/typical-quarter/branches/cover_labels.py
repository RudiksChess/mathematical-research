"""Generate all candidate unit labels and optionally audit every retained word."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'next'))
import uniform_labels as u
from diagonals import audit_labels

if not __debug__:
    raise SystemExit("Enable assertions")

u.PERIOD=2*9704539845*31*15
if len(sys.argv)>1:
    audit_labels()
else:
    for h,d in sorted(u.pool().items()):
        print(h,*sorted(d))
