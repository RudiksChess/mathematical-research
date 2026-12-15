#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
# This fetches the two word libraries at the locked revisions.
lake build +Joint.Reduction
root=$(mktemp -d "$PWD/.lake/quarter-full.XXXXXXXX")
echo "Full workspace $root/proof"
python3 -B full/prepare.py "$root/proof"
cd "$root/proof"
lake exe cache get
lake build Complete
lake env lean Audit.lean | python3 -B ../../../check_axioms.py Audit.lean
lake env lean Complete.lean | python3 -B ../../../check_axioms.py Complete.lean
lake env lean Challenge.lean | python3 -B ../../../check_axioms.py Challenge.lean
if [[ "${1:-}" == "--replay" ]]; then
  LEAN_NUM_THREADS=2 lake env leanchecker -v Complete PrimeSupply Quarter ErdosGRH Joint Fertility
fi
