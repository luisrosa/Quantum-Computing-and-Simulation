"""Run the six groups of cubic phase and layout checks."""
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
PAPER = BASE.parents[1] / "papers" / "mixed_representation"
if __name__ == "__main__":
    if sys.flags.optimize:
        raise SystemExit("Assertions must remain enabled. Run without -O.")
    for name in ("mixture", "complex", "switch", "hardness", "dual", "isolation"):
        print("===", name, "===", flush=True)
        parent = PAPER if name == "complex" else BASE
        subprocess.run([sys.executable, "-B", str(parent / ("check_" + name + ".py"))],
                       cwd=parent, check=True)
