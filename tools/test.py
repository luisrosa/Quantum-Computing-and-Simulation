"""Run the finite checks included with the eight manuscripts."""
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(*args, capture=False):
    print("+ python", *args, flush=True)
    result = subprocess.run(
        [sys.executable, "-B", *args], cwd=ROOT, check=True, text=True,
        env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
        stdout=subprocess.PIPE if capture else None,
    )
    return result.stdout


if __name__ == "__main__":
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run with assertions enabled.")
    run("examples/test_coarse_computer.py")
    for script in sorted((ROOT / "tests/examples").glob("check_*.py")):
        run(str(script.relative_to(ROOT)))
    run("research/cubic_walsh/check_records.py")
    run("research/hidden_records/run_checks.py")
    run("research/hidden_records/check_distance.py")
    for group in ("affine_cancellation", "weighted_quadratic",
                  "clifford_reconstruction", "volume2"):
        run("-m", "unittest", "discover", "-s", f"tests/{group}")
    run("tests/shared/test_block_phase_constants.py")
    run("tests/shared/test_slice_rank.py")
    run("tests/shared/check_gaussian_recognition_exhaustive.py",
        "--output", "build/recognition.json")
    run("code/controlled_contraction/verify_all.py", "--output-dir", "build/controls")
    logs = run("research/cubic_walsh/run_checks.py", capture=True)
    print(logs, end="")
    if logs != (ROOT / "research/cubic_walsh/checks.log").read_text(encoding="utf-8"):
        raise SystemExit("Unexpected output from the cubic Walsh checks.")
    run("research/cubic_walsh/check_reversal.py", "--repo")
    run("research/cubic_walsh/check_bias_square.py")
    run("research/cubic_walsh/check_readout.py")
    run("research/cubic_walsh/check_path_readout.py")
    run("benchmarks/continuations/run.py", "--check")
    run("benchmarks/continuations/interfaces.py", "--check")
    run("literature/check_m4.py", "--repo")
    print("All finite checks passed.")
