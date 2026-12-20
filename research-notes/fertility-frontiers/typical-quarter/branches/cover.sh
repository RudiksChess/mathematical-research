#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B cover_labels.py > "$work/pool"
python3 -B - "$work/base.cpp" <<'PY'
from pathlib import Path
import sys

src = Path('../frontiers/cover.cpp').read_text()
hook = 'if(j==0)break;'
assert src.count(hook)==1
Path(sys.argv[1]).write_text(src.replace(hook, '''
        assert(p==31 && live.size()==97839);
        for (Integer x:live) cerr << 2*x%P << '\\n';
        return 0;
'''))
PY
c++ -std=c++17 -O3 "$work/base.cpp" -o "$work/base"
awk '($1%2==1){printf "%s %d",$1,NF-1; for(i=2;i<=NF;i++) printf " %s",$i; print ""}' "$work/pool" | "$work/base" 2>"$work/survivors"
c++ -std=c++17 -O3 cover.cpp -o "$work/supplement"
"$work/supplement" "$work/survivors" < "$work/pool"
if [[ "${1:-}" == "--audit" ]]; then
    python3 -B cover_labels.py --audit
fi
