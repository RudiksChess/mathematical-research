#!/usr/bin/env bash
# Standalone Lean standard library. No Lake checkout is needed.
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/paths-lean.XXXXXXXX")"
trap 'rm -f "$tmp/Paths.lean" "$tmp/proof.log"; rmdir "$tmp"' EXIT
cp "$src/Paths.lean" "$tmp/"
cd "$tmp"
unset LEAN_PATH LEAN_SRC_PATH
pinned=leanprover/lean4:v4.29.0
elan run "$pinned" lean --version
elan run "$pinned" lean -DwarningAsError=true Paths.lean | tee proof.log
python3 - <<'PY'
import re
from pathlib import Path
required = {'walk_iff', 'zeros', 'force_tail', 'order_budget', 'unit_budget'}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
seen = set()
pattern = (r"'Paths\.([^']+)' "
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
