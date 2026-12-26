"""Check repository links, source/PDF fingerprints and manuscript anchors."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"
RECORD = PAPERS / "manifest.json"
SKIP = {".git", "build", ".lake", ".venv", "venv", "__pycache__", "node_modules"}


def documents():
    for here, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP)
        for name in sorted(files):
            if name.endswith(".md"):
                yield Path(here) / name


def check_links():
    failures = []
    count = 0
    for f in documents():
        for link in re.findall(r"\[[^\]\n]*\]\(([^)\s]+)\)", f.read_text(encoding="utf-8")):
            ref = urlsplit(link)
            if ref.scheme in ("https", "http", "mailto"):
                continue
            p = (f.parent / unquote(ref.path)).resolve() if ref.path else f
            count += 1
            if ref.scheme or ref.netloc or not p.is_relative_to(ROOT) or not p.exists():
                failures.append(f"{f.relative_to(ROOT)} -> {link}")
    if failures:
        sys.exit("Broken local links:\n" + "\n".join(failures))
    print(f"Checked {count} local Markdown link targets.")


def check_markdown_math():
    """Check the dollar-delimited math used here before GitHub unescapes it."""
    unsafe = re.compile(r"\\(?:(?:operatorname|tag|hbox|rm)\b|[!{},;|])")
    count = 0
    for path in documents():
        fence = None
        display = None
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            where = f"{path.relative_to(ROOT)}:{number}"
            if fence:
                if line.strip() == fence:
                    fence = None
                continue
            marker = re.match(r"^ *(~{3,}|```+)", line)
            if marker:
                fence = marker.group(1)
                continue
            if line.strip() == "$$":
                if display is None:
                    display = (where, [])
                    continue
                where, lines = display
                expressions = ["\n".join(lines)]
                display = None
            elif display is not None:
                display[1].append(line)
                continue
            else:
                # Ordinary inline code may contain dollar signs or literal TeX.
                line = re.sub(r"`[^`]*`", "", line)
                parts = line.split("$")
                if len(parts) % 2 == 0:
                    sys.exit(f"{where}: unmatched inline math delimiter")
                expressions = parts[1::2]
            for expr in expressions:
                if not expr.strip() or expr.count("{") != expr.count("}"):
                    sys.exit(f"{where}: empty math or unbalanced braces")
                if match := unsafe.search(expr):
                    sys.exit(f"{where}: GitHub math may reject or alter {match[0]}")
                if line.lstrip().startswith("|") and "|" in expr:
                    sys.exit(f"{where}: use a named delimiter in table math")
                count += 1
        if display:
            sys.exit(f"{display[0]}: unclosed display math")
    print(f"Checked {count} Markdown math expressions for common GitHub display errors.")


def check_attribution():
    """Require one credit decision per manuscript row, using the index ordinals."""
    index = (ROOT / "formal" / "STATEMENTS.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| \[([1-7][AB]?\.\d+) · ", index, re.M)
    record = (PAPERS / "LITERATURE.md").read_text(encoding="utf-8")
    seen = []
    counts = {}
    for line in record.splitlines():
        if not re.match(r"^\| \d", line):
            continue
        match = re.fullmatch(r"\| ([1-7][AB]?)\.(\d+)(?:–([1-7][AB]?)\.(\d+))? "
                             r"\| (Background|Derivation|Contribution|Example) \| .+ \|", line)
        if not match:
            sys.exit(f"Unrecognized credit decision: {line[:70]}")
        paper, first, last_paper, last, decision = match.groups()
        end = int(last or first)
        if (last_paper and last_paper != paper) or end < int(first):
            sys.exit(f"Invalid statement range: {line[:45]}")
        for j in range(int(first), end + 1):
            seen.append(f"{paper}.{j}")
            counts[decision] = counts.get(decision, 0) + 1
    if not rows or rows != seen:
        sys.exit("Check attribution coverage and order against formal/STATEMENTS.md.")
    print(f"Checked attribution for {len(seen)} statements: {counts}.")


def check_chronology():
    """Compare normalized arXiv identifiers, leaving version history to the review."""
    lit = ROOT / "literature"
    index = lit / "PREPRINTS.md"
    ident = r"(?:[a-z-]+/\d{7}|\d{4}\.\d{4,5})"
    refs = re.compile(r"(?:arxiv\.org/(?:abs|pdf|html)/|arxiv\s*:\s*|\\arx\{)(" + ident + ")", re.I)
    cited = set()
    sources = [f for f in documents() if f.is_relative_to(PAPERS) or
               (f.parent == lit and f.name != index.name)]
    sources.extend(f for f in PAPERS.rglob("*.tex")
                   if not SKIP.intersection(f.relative_to(PAPERS).parts))
    for source in sources:
        cited.update(refs.findall(source.read_text(encoding="utf-8")))
    rows = re.findall(r"^\| (\d{4}-\d{2}-\d{2}) \| \[(" + ident +
                      r")\]\(https://arxiv\.org/abs/\2\) \|",
                      index.read_text(encoding="utf-8"), re.M)
    listed = {identifier for date, identifier in rows}
    if listed != cited:
        sys.exit(f"Check the preprint index. Missing {sorted(cited-listed)}, "
                 f"unused {sorted(listed-cited)}")
    if len(rows) != len(listed) or rows != sorted(rows):
        sys.exit("Repeated or unsorted preprint records.")
    print(f"Checked {len(rows)} arXiv identifiers against the preprint index.")


def fingerprint(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def paper_record():
    sources = sorted(PAPERS.glob("*/main.tex"))
    bib = (PAPERS / "CITATIONS.bib").read_text(encoding="utf-8")
    if len(sources) != 8 or len(re.findall(r"^@misc\{", bib, re.M)) != len(sources):
        sys.exit("Expected eight manuscripts and eight citation entries.")
    commits = re.findall(r"/blob/([0-9a-f]{40})/papers/\w+/main\.pdf", bib)
    if len(commits) != len(sources) or len(set(commits)) != 1:
        sys.exit("Pin all manuscript citations to one immutable snapshot.")
    data = {}
    for src in sources:
        folder = src.parent
        pdf = src.with_suffix(".pdf")
        raw = pdf.read_bytes()
        if not (raw.startswith(b"%PDF-") and raw.rstrip().endswith(b"%%EOF")):
            sys.exit(f"Unexpected PDF structure: {pdf}")
        if str(pdf.relative_to(ROOT).as_posix()) not in bib:
            sys.exit(f"Missing BibTeX link for {pdf}")
        tex = {f.relative_to(folder).as_posix(): fingerprint(f)
               for f in sorted(folder.rglob("*.tex")) if not SKIP.intersection(f.relative_to(folder).parts)}
        data[folder.name] = {"sources": tex, "main.pdf": fingerprint(pdf)}
    return {"algorithm": "SHA-256", "papers": data}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true",
                        help="Record new fingerprints after rebuilding and reviewing the PDFs.")
    args = parser.parse_args()
    for name in ("Apache-2.0", "CC-BY-4.0"):
        if name not in (ROOT / "LICENSE").read_text(encoding="utf-8") or not (
                ROOT / "LICENSES" / (name + ".txt")).is_file():
            sys.exit(f"Missing license information for {name}")
    audit = subprocess.run([sys.executable, "formal/audit.py", "--list"],
                           check=True, cwd=ROOT, text=True, stdout=subprocess.PIPE)
    print("\n".join(audit.stdout.splitlines()[:2]))
    data = paper_record()
    if args.refresh:
        RECORD.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    if not RECORD.is_file() or data != json.loads(RECORD.read_text(encoding="utf-8")):
        sys.exit("Manuscript fingerprints changed. See REPRODUCING.md.")
    print("Checked source and PDF fingerprints for eight papers.")
    check_links()
    check_markdown_math()
    check_chronology()
    check_attribution()
    subprocess.run([sys.executable, "tools/statement_map.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
