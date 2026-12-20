#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} == --cache ]]; then
  modules=$(awk '/^import Mathlib[.]/ {print $2}' ./*.lean | sort -u)
  (cd ../prime-quarter && lake exe cache get $modules)
fi
deps="$(cd ../prime-quarter && lake env printenv LEAN_PATH)"
bin="$(cd ../prime-quarter && lean --print-prefix)/bin/lean"
out="$(mktemp -d "${TMPDIR:-/tmp}/branch-verify.XXXXXXXX")"
trap 'python3 -c "import shutil, sys; shutil.rmtree(sys.argv[1])" "$out"' EXIT
export LEAN_PATH="$out:$deps"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
"$bin" --version
for mod in Core Lift Global Normalization Padding Graph Energy Moment Amplify Count Margin Represent Lower Finite Threshold MainBranch Higher Fiber; do
  echo "Checking $mod"
  "$bin" -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
"$bin" -DwarningAsError=true AuditBranch.lean | python3 -B audit.py
cd ../../literature
python3 -EB branch_threshold.py --words | diff -u branch_threshold.txt -
python3 -EB branch_referee.py | diff -u branch_referee.txt -
python3 -EB branch_higher.py --words | diff -u branch_higher.txt -
echo "All three Python transcripts match."
