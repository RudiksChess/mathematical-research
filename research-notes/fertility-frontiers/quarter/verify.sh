#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for name in offsets upper witness; do
  python3 -B "$name.py" | diff -u "$name.txt" -
  echo "$name passed"
done
python3 -B package.py
if [[ "${1:-}" == "--sources" ]]; then
  python3 -B sources.py | diff -u sources.txt -
  echo "Source files and external verification logs match the recorded hashes."
fi
