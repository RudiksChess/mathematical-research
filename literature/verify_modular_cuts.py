"""Replay exact transcripts. Run with: python3 -EB literature/verify_modular_cuts.py"""
import difflib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = (
    'envelope_attack', 'profile_windows', 'prefix_attack', 'twelve_attack', 'coefficient_attack',
    'endpoint_attack', 'completion_attack', 'priority_gap_check',
    'branch_five_local', 'branch_seven', 'branch_tail', 'universal', 'uniform',
    'uniform_audit', 'middle_power', 'small', 'growth', 'permutation_jets',
    'permutation_quadratic', 'permutation_linear', 'one_pair', 'two_pairs', 'one_double_image', 'classification',
)


def main():
    failed=[]
    for name in MODULES:
        print('Checking',name,flush=True)
        p=subprocess.run([sys.executable,'-EB',name+'.py'],cwd=ROOT,
                         stdout=subprocess.PIPE,text=True)
        original=(ROOT/(name+'.txt')).read_text()
        if p.returncode or original!=p.stdout:
            print(''.join(difflib.unified_diff(original.splitlines(True),
                p.stdout.splitlines(True),fromfile=name+'.txt',tofile='actual'))[:2000])
            failed.append(name)
    if failed:
        raise SystemExit('Check failed: '+', '.join(failed))
    print('Verified',len(MODULES),'transcripts')


if __name__=='__main__':
    main()
