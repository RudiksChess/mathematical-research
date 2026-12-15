#!/usr/bin/env bash
# Build from the two pinned commits, fresh source copies, and an isolated LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
joint="$(cd "${JOINT_ROOT:-../../../../joint-fertility}" && pwd)"
uniform="$(cd "${UNIFORM_ROOT:-$joint/.lake/packages/uniform_fertility}" && pwd)"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/transfer-lean.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
git -C "$joint" archive 978bf0b1ac057af844fc65b995aac45eac16ad77 \
    lean-toolchain Joint.lean Joint | tar -x -C "$tmp"
git -C "$uniform" archive ef4b10c9fc8605f5471339567969b3abc9f3d580 \
    Fertility.lean Fertility | tar -x -C "$tmp"
cp "$src"/../round7/{Series,Leading,Lifts}.lean "$src"/Transfer.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD"
unset LEAN_SRC_PATH
lean --version
for mod in Fertility Fertility/Counting Fertility/Seeds Fertility/Maps Fertility/Function \
           Joint/Cuts Joint/Blocks Joint Joint/Balance Series Leading Lifts Transfer; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a proof.log
done
python3 - <<'PY'
import re
from pathlib import Path
required = {
    'up_series', 'attach_hare', 'attach_tortoise', 'consume', 'repair', 'stretch',
    'Built.join', 'Built.complete', 'Built.vary', 'assemble', 'transfer_formula',
    'transfer', 'output_pos',
}
seen = set()
for name, deps in re.findall(r"'Threshold\.Transfer\.([^']+)' depends on axioms: \[([^\]]*)\]",
                             Path('proof.log').read_text()):
    seen.add(name)
    extra = set(deps.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'Unexpected axioms for {name}: {extra}')
if required - seen:
    raise SystemExit(f'Missing audits: {required - seen}')
print(f'Clean build and {len(seen)} axiom checks passed.')
PY
