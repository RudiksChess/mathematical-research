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
    'WordLowerBlocks': 'WordLower.raw',
    'WordLowerFinish': 'WordLower.completion_uniform',
    'WordLowerPad': 'WordLower.finish_uniform',
    'WordLowerRelabel': 'WordLower.cuts_map',
    'WordLowerWitness': 'WordLower.witness',
    'WordLowerPlan': 'WordLower.Plan.uniform',
    'WordLowerFamily': 'WordLower.Plan.scale',
    'WordLowerLocal': 'WordLower.Local.finish_eq',
    'WordLowerGrowth': 'WordLower.growth',
    'WordLowerZero': 'WordLower.zero',
    'WordLowerAudit': 'WordLower.right_below',
    'WordSlots': 'WordSlots.card_slots4',
    'WordForced': 'WordForced.order',
    'WordLowerTight': 'WordLower.tight_forced',
    'WordUpperDrain': 'WordUpper.tortoise',
    'WordUpperFibres': 'WordUpper.tortoise_fibre',
    'WordUpperPrefix': 'WordUpper.Prefix.order',
    'WordUpperRefine': 'WordUpper.refine_positive',
    'WordUpperRuns': 'WordUpper.fibre_two',
    'WordMiddleFresh': 'WordMiddle.fresh',
    'WordMiddleCross': 'WordMiddle.crossing',
    'WordRawCross': 'WordMiddle.separated_count',
    'WordTortoise': 'WordTortoise.positive_lift',
    'WordTortoiseCounts': 'WordTortoise.fertility_pair',
    'WordTortoiseFresh': 'WordTortoise.fresh',
    'WordUpperProper': 'WordUpper.refinement',
    'WordUpperCutoff': 'WordUpper.retainedShort_spec',
    'WordGap': 'WordGap.retained',
    'WordTortoiseOrder': 'WordTortoise.separated',
    'WordTortoiseLead': 'WordTortoise.gap_lead',
    'WordTortoiseExact': 'WordTortoise.separated_exact',
    'WordLowerDerived': 'WordLower.lift_step',
    'WordDouble': 'WordDouble.double_step',
    'WordEvaluation': 'WordEval.evaluated',
    'WordEvalBounds': 'WordEval.ev_boost',
    'WordMiddleExact': 'WordMiddle.separated_exact',
    'WordRawLinear': 'WordMiddle.separated_linear',
    'WordUpperBridge': 'WordUpper.upper_from_laws',
    'WordUpperSeparated': 'WordUpper.separated_order',
    'WordLowerUnit': 'WordLower.wrap_record',
    'WordLowerStretch': 'WordLower.pad_right',
    'WordLowerReduced': 'WordLower.Reduced.toLocal',
    'WordLowerRaw': 'WordLower.raw_block',
    'WordLowerTriple': 'WordLower.third_record',
    'WordLowerThirdAlign': 'WordLower.third_aligned',
    'WordRawMiddle': 'WordLower.middleRaw',
    'WordShort': 'WordShort.constant_three',
    'WordUpperLift': 'WordUpper.fresh_short',
    'WordPrimeShape': 'WordPrime.shape',
    'WordPrimeArithmetic': 'WordPrime.gap_balance',
    'WordCompletion': 'WordCompletion.forced',
    'WordPrime': 'WordPrime.prime_lower',
    'WordDeficitArithmetic': 'WordDeficit.prefix_bound',
    'WordMass': 'WordMass.growth',
    'WordEvalConv': 'WordEval.separated',
    'WordEvalFresh': 'WordEval.flat',
    'WordEvalShort': 'WordEval.shortD',
    'WordMiddleOrder': 'WordMiddle.separated_bound',
    'WordNormalize': 'WordNormalize.estimates',
    'WordEvalGap': 'WordEvalGap.active',
    'WordWeave': 'WordLower.tight_unit',
    'WordLowerTerminal': 'WordLower.terminal_records',
    'WordLowerIndependent': 'WordLower.lower_growth',
    'WordOverall': 'WordOverall.growth',
    'WordWindow': 'WordWindow.twelve',
    'WordWindowPowers': 'WordWindow.twice_threes',
    'WordZeroArithmetic': 'WordZero.short',
    'WordZero': 'WordZero.zero_spectrum',
    'WordSharp': 'WordSharp.zero_middle',
    'WordDeficit': 'WordDeficit.one_gap',
    'WordLowerSpectrum': 'WordLower.infinite_iff',
    'WordSmallGap': 'WordSmallGap.improvement',
    'Seven': 'Branch.Seven.lower_mixed',
    'SevenUpper': 'Branch.SevenUpper.upper',
    'SevenLift': 'Branch.SevenLift.lift_step',
    'MiddleBounds': 'MiddleBounds.nine',
}
with tempfile.TemporaryDirectory(prefix='modular-cuts-') as tmp:
    os.environ['LEAN_PATH']=tmp+os.pathsep+os.environ['LEAN_PATH']
    from concurrent.futures import ThreadPoolExecutor
    from pathlib import Path
    sources = {path.stem for path in Path('.').glob('*.lean')}
    if sources != set(expected):
        raise RuntimeError(('Unexpected or missing Lean files',sources ^ set(expected)))

    def check(name,goal,deps):
        for dep in deps:
            dep.result()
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

    with ThreadPoolExecutor(max_workers=int(os.environ.get('CUT_JOBS','3'))) as pool:
        done = {}
        for name,goal in expected.items():
            imports = re.findall(r'^import (\w+)',Path(name+'.lean').read_text(),re.M)
            deps = [done[m] for m in imports if m in expected]
            done[name] = pool.submit(check,name,goal,deps)
        for result in done.values():
            result.result()
    print('Verified',len(expected),'Lean modules')
PY
