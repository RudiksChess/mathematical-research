"""Package one self-contained TeX source and verify the archived copy."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

base = Path(__file__).resolve().parent
src = base / "main.tex"
archive = base / "arxiv-source.zip"
if sys.flags.optimize != 0:
    sys.exit("Run with assertions enabled")
if "--build" in sys.argv:
    with ZipFile(archive, "w") as out:
        member = ZipInfo("main.tex", (2026, 12, 15, 0, 0, 0))
        member.external_attr = 0o100644 << 16
        out.writestr(member, src.read_bytes(), compress_type=ZIP_DEFLATED)
with TemporaryDirectory() as root:
    path = Path(root)
    with ZipFile(archive) as bundle:
        assert bundle.namelist() == ["main.tex"]
        assert bundle.read("main.tex") == src.read_bytes()
        bundle.extract("main.tex", root)
    for _ in range(3):
        run = subprocess.run(
            [
                "pdflatex",
                "-no-shell-escape",
                "-halt-on-error",
                "-interaction=nonstopmode",
                "main.tex",
            ],
            check=False,
            cwd=root,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if run.returncode:
            sys.exit(run.stdout.decode(errors="replace")[-2500:])
    log = (path / "main.log").read_text(errors="replace")
    assert not any(
        x in log
        for x in (
            "undefined references",
            "undefined citations",
            "Overfull",
            "multiply defined",
            "Rerun to get",
            "LaTeX Warning:",
            "Package hyperref Warning:",
        )
    )
    if "--build" in sys.argv:
        (base / "main.pdf").write_bytes((path / "main.pdf").read_bytes())
    print(next(x for x in log.splitlines() if x.startswith("Output written on")))
    print("Archive contains only main.tex and compiles in an empty directory.")
