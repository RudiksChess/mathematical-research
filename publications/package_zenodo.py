"""Build the row and simultaneous-counts packages and copy the archived threshold release."""
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
proof = root / 'formalizations/prime-quarter'
notes = root / 'research-notes/fertility-frontiers'
rows = root / 'publications/prime-rows'
sharp = notes / 'quarter'
out = root / 'output/pdf/zenodo'
out.mkdir(parents=True, exist_ok=True)

common = [proof / f for f in ('lake-manifest.json', 'lean-toolchain', 'lakefile.toml',
                               'check_axioms.py', 'Quarter.lean', 'Audit.lean')]
common += sorted((proof / 'Quarter').glob('*.lean'))

def release(project, slug, paths, instructions, *, figure=False):
    prefix = 'Rudik-Rompich-' + slug
    pdf = out / (prefix + '.pdf')
    copyfile(project / 'main.pdf', pdf)
    data = {f.relative_to(root).as_posix(): f.read_bytes() for f in paths + common}
    data['main.tex'] = (project / 'main.tex').read_bytes()
    if figure:
        data['example.pdf'] = (project / 'example.pdf').read_bytes()
    data['README.md'] = (f"# {(project/'README.md').read_text().splitlines()[0][2:]}\n\n"
        "Rudik Rompich · Universidad del Valle de Guatemala · December 2026\n\n"
        "Compile main.tex with pdfLaTeX three times. It includes the bibliography. "
        "The commands below start at the root of this archive. "
        f"Use Python {'3.10' if figure else '3.9'} or later "
        "and Lean via elan. Lake fetches dependencies at pinned revisions. "
        "A first build needs network access, disk space and time for Mathlib.\n\n"
        + instructions.strip() + "\n\nOpenAI Codex and its agents assisted with research, "
        "writing, formalization and checks. The preprint awaits independent review.\n").encode()

    data['SHA256SUMS'] = ''.join(f'{sha256(v).hexdigest()}  {k}\n' for k,v in sorted(data.items())).encode()
    archive = out / (prefix + '-sources.zip')
    with ZipFile(archive,'w') as z:
        for k,v in sorted(data.items()):
            i = ZipInfo(k,(2026,12,25 if figure else 15,0,0,0))
            i.external_attr = 0o100644 << 16
            z.writestr(i, v, compress_type=ZIP_DEFLATED)
    with ZipFile(archive) as z:
        if z.testzip() or any(z.read(k) != v for k,v in data.items()):
            raise ValueError(archive)
    return pdf,archive

r = release(rows, 'prime-and-composite-rows',
    [proof/'Rows.lean', notes/'round3/check_thirteen.py', notes/'round5/Row17.lean',
     rows/'check_rows.py',rows/'table.txt'], """
The Lean theorem row_classification expands both counts in terms of the same target.
It proves the finite/cofinite classification for every index at least two.
The explicit bound in Theorem 1, the growth theorem, the exclusions at 17 and
the generating function conclusions require the written arguments.

    set -eo pipefail
    python3 -B publications/prime-rows/check_rows.py | diff -u publications/prime-rows/table.txt -
    cd formalizations/prime-quarter
    lake exe cache get
    lake build Quarter.Finite
    lake env lean -DwarningAsError=true Rows.lean | python3 -B check_axioms.py Rows.lean
    lake env lean ../../research-notes/fertility-frontiers/round5/Row17.lean

The last file checks seven inclusions. The table program uses forward enumeration.
""")
q = release(sharp, 'sharp-quarter',
    [proof/'PrimeSupply.lean', *sorted(f for f in (proof/'full').iterdir()
        if f.is_file() and f.suffix in {'.lean','.toml','.json','.py','.sh','.txt',''})] +
    [sharp/(name+ext) for name in ['witness','offsets','upper'] for ext in ['.py','.txt']], """
The unified Lean theorem Quarter.quarter proves the two leading limsups.
Challenge.lean expands the statement using the forward stack maps. The simultaneous
dyadic lower bound and secondary term are written arguments. This is an extremal
result. The density-one quarter conjecture remains open.

    set -eo pipefail
    (cd research-notes/fertility-frontiers/quarter && for t in offsets upper witness; do python3 -B "$t.py" | diff -u "$t.txt" -; done)
    cd formalizations/prime-quarter
    lake exe cache get
    bash full/verify.sh --replay

The script uses the core project to fetch the word libraries and assembles a separate
Lean 4.35 build with the pinned external nonvanishing proof and progression estimate.
The additional kernel replay covers the listed local and imported modules and
uses their imported environments. It does not separately replay all of Mathlib
or the internals of the compact nonvanishing proof.
""")
# Keep the original timestamps and compression of the deposited source archive.
branch = root / 'publications/branch'
b = (out / 'Rudik-Rompich-sharp-branch-thresholds.pdf',
     out / 'Rudik-Rompich-sharp-branch-thresholds-sources.zip')
with ZipFile(branch / 'sources.zip') as z:
    if z.testzip() or any(z.read(k) != (branch / k).read_bytes()
                          for k in ('main.tex', 'main.pdf', 'check.py', 'checks.txt')):
        raise ValueError('Branch release differs from the deposited files')
copyfile(branch / 'main.pdf', b[0])
copyfile(branch / 'sources.zip', b[1])
sim = root / 'research-notes/simultaneous'
cuts = root / 'formalizations/modular-cuts'
lit = root / 'literature'
sim_files = [sim / 'check_manuscript.py', sim / 'make_figure.py',
             cuts / 'verify.sh', *sorted(cuts.glob('*.lean')),
             *sorted(lit.glob('*.py')), *sorted(lit.glob('*.txt'))]
six = release(sim, 'simultaneous-preimage-counts', sim_files, """
Use the included example.pdf beside main.tex. The checks read the figure data
from make_figure.py. Regenerating the graphic is optional and requires ReportLab.

    python3 -EB research-notes/simultaneous/check_manuscript.py
    python3 -EB literature/verify_modular_cuts.py
    bash formalizations/modular-cuts/verify.sh --cache

WordOverall.growth proves two-sided finite power bounds for the extremum
on actual words. WordLower.infinite_iff proves the infinite-spectrum test.
The real limit argument and parts of the general modular construction use
written proofs. Tests for follow-up questions do not certify those conjectures.
The prime-quarter files supply the pinned Lean project used by the runner.

Preprint released under CC BY 4.0. https://creativecommons.org/licenses/by/4.0/
""", figure=True)
(out/'SHA256SUMS').write_text(''.join(f'{sha256(f.read_bytes()).hexdigest()}  {f.name}\n' for f in r+q+b+six))
print((out/'SHA256SUMS').read_text())
