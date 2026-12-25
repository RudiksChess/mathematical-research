#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} == --cache ]]; then
  modules=$(awk '/^import Mathlib[.]/ {print $2}' ./*.lean | sort -u)
  (cd ../prime-quarter && lake exe cache get $modules)
fi
export LEAN_PATH="$(cd ../prime-quarter && lake env printenv LEAN_PATH)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
bin="$(cd ../prime-quarter && lean --print-prefix)/bin/lean"
python3 -EB - "$bin" <<'PY'
import os, re, subprocess, sys, tempfile
lean = sys.argv[1]
subprocess.run([lean,'--version'],check=True)
expected = {
    'Universal': 'ModularCuts.separate',
    'Channel': 'ModularCuts.prescribe',
    'Separator': 'ModularCuts.from_separator',
    'OnePair': 'ModularCuts.OnePair.one_pair',
    'TwoPairs': 'ModularCuts.TwoPairs.two_pairs',
    'GapBudget': 'GapBudget.powers',
    'GapSearch': 'GapSearch.optimum_spec',
    'EndpointUpper': 'EndpointUpper.classify',
    'EndpointTerminal': 'EndpointUpper.slot_classify',
    'GapSchedule': 'GapSchedule.schedule',
    'EndpointCount': 'EndpointCount.positive_bound',
    'EndpointShort': 'EndpointShort.terminal_order',
    'DivisorGrowth': 'DivisorGrowth.bound',
    'EndpointLower': 'EndpointLower.Family.power_bound',
    'EndpointClassification': 'EndpointClassification.growth',
    'WordFibres': 'WordFibres.card_fibre',
    'WordCuts': 'WordCuts.cuts_eq_sum',
    'WordPositive': 'WordPositive.positive_cuts',
    'WordOrders': 'WordOrders.retained_iff',
    'WordSpectrum': 'WordSpectrum.growth',
    'Seven': 'Branch.Seven.lower_mixed',
    'SevenUpper': 'Branch.SevenUpper.upper',
    'SevenLift': 'Branch.SevenLift.lift_step',
    'MiddleBounds': 'MiddleBounds.nine',
}
with tempfile.TemporaryDirectory(prefix='modular-cuts-') as tmp:
    os.environ['LEAN_PATH']=tmp+os.pathsep+os.environ['LEAN_PATH']
    for name, goal in expected.items():
        print('Checking',name,flush=True)
        p=subprocess.run([lean,'-DwarningAsError=true','-o',os.path.join(tmp,name+'.olean'),
                          name+'.lean'],stdout=subprocess.PIPE,text=True)
        print(p.stdout,end='',flush=True)
        p.check_returncode()
        matches=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",p.stdout)
        checked=set()
        for decl,axioms in matches:
            bad=set(axioms.split(', '))-{'propext','Classical.choice','Quot.sound'}
            if bad:
                raise RuntimeError((decl,bad))
            checked.add(decl)
        if goal not in checked:
            raise RuntimeError('Missing axiom report for '+goal)
        if name=='MiddleBounds' and 'MiddleBounds.six' not in checked:
            raise RuntimeError('Missing exclusion at six')
PY
