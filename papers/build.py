"""Compile one manuscript at a time from just its local TeX sources."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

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
        # Only the isolated copy writes the counters. Definitions and examples
        # share the counter in some manuscripts but do not appear in the index.
        main = here / "main.tex"
        hooks = [r"\newwrite\qcsout", r"\immediate\openout\qcsout=\jobname.qcs"]
        for name in ("Theorem", "Proposition", "Lemma", "Corollary"):
            hooks.append(r"\AddToHook{env/" + name.lower() + r"/end}{\immediate\write\qcsout{"
                         + name + r" \thetheorem}}")
        begin = r"\begin{document}"
        main.write_text(main.read_text().replace(begin, begin + "\n" + "\n".join(hooks), 1))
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
        numbers = PAPERS.parent / "build/numbers"
        numbers.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(out / "main.qcs", numbers / (folder.name + ".txt"))
        dest = output / folder.name / "main.pdf"
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(out / "main.pdf", dest)
        print(f"Built {dest}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=sorted(FOLDERS))
    parser.add_argument("--out", type=Path, default=PAPERS.parent / "build" / "standalone")
    parser.add_argument("--refresh-index", action="store_true",
                        help="Update the statement directory after building all papers")
    args = parser.parse_args()
    if args.refresh_index and args.paper:
        parser.error("--refresh-index requires all papers")
    for folder in ([FOLDERS[args.paper]] if args.paper else FOLDERS.values()):
        compile_one(folder, args.out.resolve())
    if not args.paper and (args.refresh_index or (PAPERS.parent / "tools/statement_map.py").exists()):
        subprocess.run([sys.executable, str(PAPERS.parent / "tools/statement_map.py"),
                        "--refresh" if args.refresh_index else "--from-tex"], check=True)


if __name__ == "__main__":
    main()
