"""Fail on missing declarations and any axiom outside the standard three."""
import re
import sys
from pathlib import Path

expected = set()
for source in sys.argv[1:]:
    expected.update(re.findall(r"^#print axioms (\S+)$", Path(source).read_text(), re.M))
if not expected:
    raise SystemExit("No declarations requested")
seen = set()
for line in sys.stdin:
    print(line, end="")
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
    if m:
        name, axioms = m.groups()
        extras = set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
        if extras:
            raise SystemExit(f"{name} uses extra axioms {sorted(extras)}")
        seen.add(name)
    else:
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line.strip())
        if m:
            seen.add(m.group(1))
if expected != seen:
    raise SystemExit(f"Missing {sorted(expected - seen)}. Unexpected {sorted(seen - expected)}")
print(f"Checked {len(seen)} declarations.")
