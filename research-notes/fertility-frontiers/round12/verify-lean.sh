#!/usr/bin/env bash
# Build from the two pinned commits, fresh source copies, and an isolated LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
joint="$(cd "${JOINT_ROOT:-../../../../joint-fertility}" && pwd)"
uniform="$(cd "${UNIFORM_ROOT:-$joint/.lake/packages/uniform_fertility}" && pwd)"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/projection-lean.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
git -C "$joint" archive 978bf0b1ac057af844fc65b995aac45eac16ad77 \
    lean-toolchain Joint.lean Joint | tar -x -C "$tmp"
git -C "$uniform" archive ef4b10c9fc8605f5471339567969b3abc9f3d580 \
    Fertility.lean Fertility | tar -x -C "$tmp"
cp "$src/../round11/Collision.lean" "$src/../round7/Series.lean" "$src/Projection.lean" "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD"
unset LEAN_SRC_PATH
lean --version
for mod in Fertility Fertility/Counting Fertility/Seeds Fertility/Maps Fertility/Function \
           Joint/Cuts Joint/Blocks Joint Joint/Balance Series Collision Projection; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a proof.log
done
python3 - <<'PY'
import re
from pathlib import Path
required = {
    'normalize', 'one_class', 'two_class', 'determinant_zero',
    'persistent', 'recover', 'descent', 'shifts_unique',
    'build_pad', 'build_child', 'Child.series', 'Child.score_eq',
    'Child.cut_eq', 'Child.deletion', 'Child.gcd', 'Child.unit',
    'Child.bounds', 'realize', 'word_descent', 'divisor_bound',
    'N_pad', 'M_pad', 'aligned_N', 'aligned_M',
    'two_signed', 'three_class', 'quartic_raw', 'Child.quartic',
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
seen = set()
pattern = (r"'Threshold\.Projection\.([^']+)' "
           r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
for name, deps in re.findall(pattern, Path("proof.log").read_text()):
    seen.add(name)
    extra = set(deps.split(', ')) - allowed if deps else set()
    if extra:
        raise SystemExit(f'Unexpected axioms for {name}: {extra}')
if required - seen:
    raise SystemExit(f'Missing audits: {required - seen}')
print(f'Clean build and {len(seen)} axiom checks passed.')
PY
