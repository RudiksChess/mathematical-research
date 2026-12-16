"""Assemble a local Lean 4.35 tree using the pinned word libraries."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent.parent


def fertility(root, dep, lib, edit, before, after):
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    revision = next(x["rev"] for x in manifest["packages"] if x["name"] == dep)
    repo = HERE / ".lake" / "packages" / dep

    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])

    for name in git("ls-tree", "-r", "--name-only", revision, lib, lib + ".lean").decode().splitlines():
        if not name.endswith(".lean"):
            continue
        content = git("show", revision + ":" + name).decode()
        if name == edit:
            if content.count(before) != 1:
                raise ValueError("Unexpected source in " + name)
            content = content.replace(before, after)
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("x") as f:
            f.write(content)


def prepare(root):
    root.mkdir(mode=0o700, exist_ok=False)
    for file in ["lakefile.toml", "lean-toolchain", "lake-manifest.json"]:
        shutil.copyfile(HERE / "full" / file, root / file)
    fertility(root, "uniform_fertility", "Fertility", "Fertility/Function.lean",
              "(by simpa using missing pb hr) (by simpa using missing pd hq)",
              "(by simpa [rightBound] using missing pb hr) (by simpa [rightBound] using missing pd hq)")
    fertility(root, "joint_fertility", "Joint", "Joint/Hare.lean",
              "simpa only [nil_append] using hnode left",
              "simpa only [nil_append,leftBound] using hnode left")
    shutil.copytree(HERE / "Quarter", root / "Quarter")
    # Mathlib renamed the ordered product lemma requiring nonnegativity.
    for file in ["Labels.lean", "Lower.lean"]:
        path = root / "Quarter" / file
        src = path.read_text()
        if src.count("prod_le_prod (") != 1:
            raise ValueError("Unexpected product lemma in " + file)
        path.write_text(src.replace("prod_le_prod (", "prod_le_prod₀ ("))
    for file in ["Quarter.lean", "Audit.lean", "PrimeSupply.lean"]:
        shutil.copyfile(HERE / file, root / file)
    for file in ["Complete.lean", "Challenge.lean"]:
        shutil.copyfile(HERE / "full" / file, root / file)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    prepare(parser.parse_args().directory)
