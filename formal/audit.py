"""Check root coverage and ask Lean for the axioms of each public theorem."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
expected = set()
locations = {}
imports = set(re.findall(r"^import (PvBQP\.\w+)$", (root / "PvBQP.lean").read_text(), re.M))
for path in sorted((root / "PvBQP").glob("*.lean")):
    if "PvBQP." + path.stem not in imports:
        sys.exit(f"Missing root import for {path}")
    # Each file uses one namespace, possibly reopened later.
    source = path.read_text()
    spaces = set(re.findall(r"^namespace ([\w.]+)$", source, re.M))
    if len(spaces) != 1:
        sys.exit(f"Check namespace convention in {path}")
    for match in re.finditer(r"^theorem ([\w']+)", source, re.M):
        name = match[1]
        locations[path.stem, name] = source.count("\n", 0, match.start()) + 1
        decl = next(iter(spaces)) + "." + name
        if decl in expected:
            sys.exit(f"Duplicate theorem {decl}")
        expected.add(decl)


def refresh_proofs():
    """Only update line numbers of declarations found in their named modules."""
    path = root / "STATEMENTS.md"
    def update(m):
        key = (m["module"], m["name"])
        if key not in locations:
            sys.exit(f"No such theorem: {key[0]}.{key[1]}")
        return m["link"] + str(locations[key]) + ")"

    path.write_text(re.sub(
        r"(?P<link>\[(?P<name>[\w']+)\]\(PvBQP/(?P<module>\w+)\.lean#L)\d+\)",
        update, path.read_text()))


def statement_locations(folder):
    """Yield numbered results where they appear, expanding TeX inputs in place."""
    project = root.parent
    directory = (project / folder).resolve()
    seen = set()

    def read(path):
        path = path.resolve()
        if not path.is_relative_to(directory) or path in seen:
            sys.exit(f"Nonlocal or repeated TeX input: {path}")
        seen.add(path)
        for line, raw in enumerate(path.read_text().splitlines(), 1):
            code = re.split(r"(?<!\\)%", raw, maxsplit=1)[0]
            for match in re.finditer(
                    r"\\(?:input|include)\{([^}]+)\}|"
                    r"\\begin\{(?:theorem|lemma|proposition|corollary)\}", code):
                if match[1]:
                    name = Path(match[1]).with_suffix(".tex")
                    base = project if name.parts[0] == "papers" else directory
                    yield from read(base / name)
                else:
                    yield str(path.relative_to(project)), line

    yield from read(directory / "main.tex")


def check_index():
    """Check source anchors. The CI checkout may contain the Lean package alone."""
    index = (root / "STATEMENTS.md").read_text()
    rows = [row for row in index.splitlines() if row.startswith("| [")]
    ordered = {}
    have_papers = (root.parent / "papers").is_dir()
    if have_papers:
        headings = re.findall(r"^## M(\w+) · \[[^]]+\]\(\.\./(papers/\w+)/main.pdf\)", index, re.M)
        for paper_id, folder in headings:
            for ordinal, location in enumerate(statement_locations(folder), 1):
                ordered[f"{paper_id}.{ordinal}"] = location
    if have_papers and "--refresh" in sys.argv:
        def update_tex(m):
            target = ordered.get(m[2])
            if not target or target[0] != m[3]:
                sys.exit(f"Review changed manuscript target at {m[2]}")
            return m[1] + str(target[1])

        index = re.sub(
            r"^(\| \[((?:[134567]|2[AB])\.\d+) · [^]]+\]\(\.\./(papers/[^)]+\.tex)#L)\d+",
            update_tex, index, flags=re.M)
        rows = [row for row in index.splitlines() if row.startswith("| [")]
    identifiers = set()
    anchors = set()
    paper_only = 0
    for row in rows:
        match = re.match(r"\| \[((?:[134567]|2[AB])\.\d+) · [^]]+\]\(\.\./(papers/[^)]+\.tex)#L(\d+)\)", row)
        if not match or match[1] in identifiers:
            sys.exit(f"Malformed or repeated manuscript row: {row[:100]}")
        number, paper, pos = match.groups()
        identifiers.add(number)
        if have_papers and ordered.get(number) != (paper, int(pos)):
            sys.exit(f"Stale manuscript anchor at {number}: {paper} line {pos}, "
                     f"expected {ordered.get(number)} in reading order")
        if re.sub(r" <!-- key [\w-]+ -->", "", row).endswith("| Paper only |"):
            paper_only += 1
            continue
        refs = re.findall(r"\[([\w']+)\]\(PvBQP/(\w+)\.lean#L(\d+)\)", row)
        if not refs or len(refs) != row.count("](PvBQP/"):
            sys.exit(f"Missing or invalid proof link in {number}")
        for name, module, pos in refs:
            if locations.get((module, name)) != int(pos):
                sys.exit(f"Stale proof link in {number}: {module}.{name} line {pos}")
            anchors.add((module, name))
    counts = {"1": 19, "2A": 20, "2B": 31, "3": 14, "4": 28, "5": 26, "6": 5, "7": 5}
    required = {f"{i}.{j}" for i, count in counts.items() for j in range(1, count + 1)}
    if ordered and set(ordered) != identifiers:
        sys.exit(f"Check TeX statement coverage: {sorted(set(ordered) ^ identifiers)}")
    if required != identifiers:
        sys.exit(f"Check statement numbers: {sorted(required ^ identifiers)}")
    if have_papers and "--refresh" in sys.argv:
        (root / "STATEMENTS.md").write_text(index)
    print(f"Checked {len(anchors)} distinct Lean anchors across {len(rows)} manuscript rows "
          f"({paper_only} paper only).", flush=True)


if "--refresh" in sys.argv:
    refresh_proofs()
check_index()
if not expected:
    sys.exit("No theorems found")
print(f"{len(imports)} modules, {len(expected)} public theorems", flush=True)
if "--list" in sys.argv:
    print(*sorted(expected), sep="\n")
    sys.exit(0)
commands = "import PvBQP\n" + "".join(f"#print axioms {n}\n" for n in sorted(expected))
check = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=commands,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
print(check.stdout, end="")
check.check_returncode()
found = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, deps in re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        check.stdout):
    extra = {s.strip() for s in deps.split(",") if s.strip()} - allowed
    if extra:
        sys.exit(f"{name} uses additional axioms {sorted(extra)}")
    found.add(name)
if expected != found:
    sys.exit(f"Check missing or extra reports {sorted(expected ^ found)}")
print(f"Verified dependencies of {len(found)} public theorems.")
