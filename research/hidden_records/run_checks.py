"""Run the hidden-record experiments and check the reproducible output."""
from pathlib import Path
import subprocess
import sys


def run():
    if not __debug__:
        raise SystemExit("Enable assertions before running the checks.")
    base = Path(__file__).resolve().parent
    collected = []
    for name in ('reduction', 'fibers', 'graph', 'compiler', 'feedback', 'rates'):
        script = base / f'check_{name}.py'
        part = subprocess.run([sys.executable, '-B', str(script)], cwd=base,
                              check=True, stdout=subprocess.PIPE, text=True)
        print(part.stdout, end='', flush=True)
        collected.append(part.stdout)
    if ''.join(collected) != (base / 'results.txt').read_text(encoding='utf-8'):
        raise SystemExit("Recorded output differs from the checks.")


if __name__ == '__main__':
    run()
