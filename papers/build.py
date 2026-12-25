"""Compile one manuscript at a time from just its local TeX sources."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PAPERS = Path(__file__).resolve().parent
FOLDERS = {p.parent.name: p.parent for p in sorted(PAPERS.glob("*/main.tex"))}


def compile_one(folder: Path, output: Path) -> None:
    with tempfile.TemporaryDirectory(prefix="paper-") as tmp:
        root = Path(tmp).resolve()
        here = root / "papers" / folder.name
        here.mkdir(parents=True)
        for source in folder.rglob("*.tex"):
            dest = here / source.relative_to(folder)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
        work = here if folder.name == "hidden_layout" else root
        out = root / "build"
        out.mkdir()
        cmd = ["pdflatex", "-no-shell-escape", "-recorder", "-halt-on-error",
               "-interaction=nonstopmode", "-output-directory=" + str(out),
               str((here / "main.tex").relative_to(work))]
        for _ in range(3):
            run = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, errors="replace")
            if run.returncode:
                raise RuntimeError(folder.name + "\n" + run.stdout[-2800:])
        log = (out / "main.log").read_text(errors="replace")
        issues = [s for s in log.splitlines() if re.search(
            r"Overfull|Underfull|undefined references|multiply.defined|Rerun to|Warning:|Missing character", s)]
        if issues:
            raise RuntimeError(folder.name + "\n" + "\n".join(issues))
        # Exclude TeX's own files, but reject any source read back from this checkout.
        inputs = (out / "main.fls").read_text(errors="replace").splitlines()
        for line in inputs:
            if line.startswith("INPUT "):
                target = (work / line[6:]).resolve()
                if target.is_relative_to(PAPERS) and not target.is_relative_to(root):
                    raise ValueError(f"Build read a project file outside the copy: {target}")
        dest = output / folder.name / "main.pdf"
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(out / "main.pdf", dest)
        print(f"Built {dest}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=sorted(FOLDERS))
    parser.add_argument("--out", type=Path, default=PAPERS.parent / "build" / "standalone")
    args = parser.parse_args()
    for folder in ([FOLDERS[args.paper]] if args.paper else FOLDERS.values()):
        compile_one(folder, args.out.resolve())


if __name__ == "__main__":
    main()
