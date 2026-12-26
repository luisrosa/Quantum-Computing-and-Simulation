"""Join the stable keys to the result numbers actually printed by LaTeX."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "papers/STATEMENTS.md"
NUMBERS = ROOT / "build/numbers"


def directory(from_tex):
    credit = {}
    for line_no, line in enumerate((ROOT / "papers/LITERATURE.md").read_text().splitlines(), 1):
        m = re.match(r"^\| (\w+)\.(\d+)(?:–\w+\.(\d+))? \| (\w+) \|", line)
        if m:
            for i in range(int(m[2]), int(m[3] or m[2]) + 1):
                credit[f"{m[1]}.{i}"] = (line_no, m[4])
    reported = {}
    if not from_tex:
        reported = dict(re.findall(r"^\| `([\w-]+)` \| [^|]+ \| \[([^]]+)\]",
                                   MAP.read_text(), re.M))
    output = ["# Statement directory", "",
              "[Papers](README.md) · [Attribution](LITERATURE.md) · [Formal scope](../formal/STATEMENTS.md)", "",
              "Use the key for a reference that survives renumbering. The index counts results "
              "in reading order within each paper. The printed number includes the paper’s own "
              "section and appendix conventions. The source link opens the precise TeX statement. "
              "The proof link describes the hypotheses and any remaining gaps.", ""]
    keys = set()
    by_folder = {}
    for line_no, line in enumerate((ROOT / "formal/STATEMENTS.md").read_text().splitlines(), 1):
        if not line.startswith("| ["):
            continue
        m = re.match(r"^\| \[((\w+)\.(\d+)) · ([^]]+)\]\(\.\./papers/((\w+)/[^)]+)\)"
                     r".*<!-- key ([\w-]+) --> \|$", line)
        if not m:
            raise SystemExit(f"Missing statement key on formal index line {line_no}")
        index, paper, ordinal, title, source, folder, key = m.groups()
        if key in keys:
            raise SystemExit(f"Repeated statement key {key}")
        keys.add(key)
        if folder not in by_folder:
            output.extend([f"## M{paper}", "", "| Key | Index | Printed | Source | Credit | Lean |",
                           "|---|---|---|---|---|---|"])
            by_folder[folder] = (NUMBERS / (folder + ".txt")).read_text().splitlines() if from_tex else []
        printed = by_folder[folder].pop(0) if from_tex else reported[key]
        if not re.fullmatch(r"(Theorem|Lemma|Proposition|Corollary) [A-Z0-9.]+", printed):
            raise SystemExit(f"Unexpected number at {key} ({printed})")
        file, pos = source.split("#L")
        if "\\begin{" + printed.split()[0].lower() + "}" not in (
                ROOT / "papers" / file).read_text().splitlines()[int(pos)-1]:
            raise SystemExit(f"Environment mismatch at {key}")
        credit_line, decision = credit[index]
        output.append(f"| `{key}` | {index} | [{printed}]({folder}/main.pdf) | [{title}]({source}) "
                      f"| [{decision}](LITERATURE.md?plain=1#L{credit_line}) "
                      f"| [Scope](../formal/STATEMENTS.md?plain=1#L{line_no}) |")
        if f"{paper}.{int(ordinal)+1}" not in credit:
            output.append("")
    if len(keys) != len(credit) or any(by_folder.values()):
        raise SystemExit("Inconsistent number of printed or credited results")
    return "\n".join(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-tex", action="store_true", help="Read the eight fresh TeX counters")
    parser.add_argument("--refresh", action="store_true", help="Regenerate from the eight fresh counters")
    args = parser.parse_args()
    content = directory(args.from_tex or args.refresh)
    if args.refresh:
        MAP.write_text(content)
    if content != MAP.read_text():
        raise SystemExit("Stale statement directory. See REPRODUCING.md.")
    print("Checked stable keys, statement directory and " +
          ("printed numbers from TeX." if args.from_tex or args.refresh else "result types."))
