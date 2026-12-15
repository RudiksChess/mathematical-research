#!/usr/bin/env bash
# Recompile all dependencies from pinned Git objects, ignoring existing oleans.
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$PWD"
joint="$(cd "${JOINT_ROOT:-../../../../joint-fertility}" && pwd)"
uniform="$(cd "${UNIFORM_ROOT:-$joint/.lake/packages/uniform_fertility}" && pwd)"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/fertility-lean.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
git -C "$joint" archive 978bf0b1ac057af844fc65b995aac45eac16ad77 \
    lean-toolchain Joint.lean Joint | tar -x -C "$tmp"
git -C "$uniform" archive ef4b10c9fc8605f5471339567969b3abc9f3d580 \
    Fertility.lean Fertility | tar -x -C "$tmp"
cd "$tmp"
cp "$source_dir"/*.lean .
export LEAN_PATH="$PWD"
unset LEAN_SRC_PATH
lean --version
for mod in Fertility Fertility/Counting Fertility/Seeds Fertility/Maps Fertility/Function \
           Joint/Cuts Joint/Blocks Joint Joint/Balance Series Leading Lifts Mass Trace \
           Prep Padding Assembly Identity Words Dichotomy PrimeCount Axes; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a proof.log
done
python3 - <<'PY'
import re
from pathlib import Path
seen = set()
for name, deps in re.findall(r"'Threshold\.([^']+)' depends on axioms: \[([^\]]*)\]", Path('proof.log').read_text()):
    seen.add(name)
    extra = set(deps.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'Unexpected axioms in {name} {extra}')
missing = {'finiteBound','cofiniteBound','dichotomy','uniform_dichotomy','prime_product','threshold','zero_row','zero_column'} - seen
if missing:
    raise SystemExit(f'Missing audits {missing}')
print("Clean build and axiom checks passed.")
PY
