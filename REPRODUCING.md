# Reproducing the results

Run commands from the top of the checkout unless a command explicitly changes directories. Record your Git commit, operating system, Python version and installed packages for comparisons. Use Python 3.10 or later with assertions enabled. All examples run on a CPU with the inputs in this repository.

## Start with the two machines

The [motivation examples](examples/README.md) enumerate all random tapes with the standard library. Run these before installing dependencies if you want to check just the two constructions.

```sh
python3 examples/coarse_computer.py
python3 examples/test_coarse_computer.py
```

## First checks

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python tools/check.py
python tools/test.py
```

[check.py](tools/check.py) uses the standard library. It checks local Markdown file targets, common GitHub math rendering errors, license files, BibTeX entries, arXiv identifiers against the [chronology](literature/PREPRINTS.md), the [SHA-256 record](papers/manifest.json) of the eight source sets and PDFs, the statement links, and exactly one [attribution decision](papers/LITERATURE.md) for each result. It skips the Lean build. A fingerprint comparison detects changed files and cannot tell whether a PDF was built from particular sources.

[test.py](tools/test.py) runs the two-machine checks, four manuscript unit-test groups, the block-phase and slice checks, an independent Gaussian recognizer on all 6,561 ternary vectors of length eight, the controlled contraction suites, the [cubic checks](research/cubic_walsh/README.md), the graph example and the [independent M4 core test](literature/check_m4.py). The [matched requests](benchmarks/continuations/interfaces.py) check a terminal parity, conditional events and a further Hadamard. The one-sided checks cover graph signs, two tolerances for additive estimation, and [exact path overlaps](research/cubic_walsh/check_path_readout.py) after dual basis changes. The [feedback checks](benchmarks/continuations/README.md) compare every joint record with a direct sampler, the signed expansion and the ticket machine. The graph example should report layout counts `[2, 0]`. The M4 test compares 27,192 decisions, checking the returned input coordinates and the supporting covectors on every positive answer. The four-variable inputs are exhaustive. The larger checks include 318 inputs in five variables and 324 seeded inputs in 6, 7, 8, 10, 16 and 24 variables. The cubic runner compares its output with a tracked log. Other machine-readable reports go under `build/`. A nonzero exit indicates a failed check.

The same suite includes the [paper examples](tests/examples/README.md), the two parity detectors and the [local measurement checks](research/cubic_walsh/check_records.py). The local tests compare each output of five settings on a 20-bit slice, then check syndrome marginals and shift recovery under four choices of unread register. The [extended comparisons](research/cubic_walsh/README.md) are separate.

These finite inputs exercise identities and algorithms on small examples. The [manuscript guides](papers/README.md) give extended checks, input restrictions and the parts implemented for each paper. See [benchmarks](benchmarks/README.md) to repeat the measured experiments separately.

The suite also runs [six tests of hidden records](research/hidden_records/run_checks.py) against a fixed log and [a numerical trace-distance test](research/hidden_records/check_distance.py) with NumPy. To build the separate [research supplement](research/hidden_records/records.tex), run pdfLaTeX twice on records.tex in that directory. Add the newtx fonts to the manuscript prerequisites below for this supplement.

## Build the manuscripts

Install TeX Live with pdfLaTeX, recommended fonts, LaTeX Extra, Science and Latin Modern. The [workflow](.github/workflows/checks.yml) lists Ubuntu packages. Each paper builds in its own temporary directory using just its TeX files.

```sh
python3 papers/build.py
python3 papers/build.py hidden_layout
```

The first command compiles all eight. The second rebuilds M7 alone. The default output is `build/standalone/<folder>/main.pdf`. The builder disables shell escape, makes three passes and rejects remaining warnings, broken references and box diagnostics. TeX versions and PDF metadata can affect bytes.

To update a tracked PDF after changing a source, run the following commands, rebuilding the eight papers together for a fresh numbering check. Inspect the new PDF and statement links before refreshing the record.

```sh
python3 formal/audit.py --refresh --list
python3 papers/build.py --out papers --refresh-index
python3 tools/check.py --refresh
python3 tools/check.py
```

In a full build, hooks in each temporary TeX copy record the actual printed result counters. The builder checks these against the [statement directory](papers/STATEMENTS.md). The `--refresh-index` option regenerates it. Preserve the hidden `<!-- key ... -->` on each formal row when renumbering or moving results. Give new results a fresh, descriptive key.

If statements moved between files or changed order, review [STATEMENTS.md](formal/STATEMENTS.md) by hand and correct the claim mapping before refreshing. Review the diff of the manifest, sources, index and PDFs together.

For a new citable revision, first commit the checked PDFs and source manifest. In a following commit, update all eight URLs in [CITATIONS.bib](papers/CITATIONS.bib) to that full commit hash and update the version in [CITATION.cff](CITATION.cff) and the [overview](README.md). Check that the PDFs did not change between those commits.

## Build and audit the Lean package

With elan installed and network access for the pinned toolchain, dependencies and Mathlib cache, run

```sh
cd formal
lake exe cache get
lake build
python3 audit.py
```

The [Lean guide](formal/README.md) explains which assumptions remain outside the formalization. The full audit asks Lean which axioms the public theorems depend on. The `--list` option only checks imports, declarations and anchors. The [Lean workflow](.github/workflows/lean.yml) performs the full build and audit.

## Interpreting a discrepancy

Check that you used the same input encoding, precision and caps as the paper. A returned resource limit leaves the requested answer undecided. When reporting an issue, include the command, smallest failing input, versions, expected output and actual result. See [contributing](CONTRIBUTING.md).
