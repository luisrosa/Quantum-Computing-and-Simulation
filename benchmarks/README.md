# Small reproducible experiments

Run these scripts from the repository root. Reruns write to `build/benchmarks/`. Pass `--refresh` only to replace the recorded measurements alongside a script. Compare counts, exact outputs and certificates before comparing elapsed time. Timings include the local hardware and Python runtime.

| Command | Recorded output | What varies |
|---|---|---|
| `python3 benchmarks/affine_cancellation/run_scaling.py` | [Rows](affine_cancellation/scaling.csv) · [Details](affine_cancellation/scaling.json) | Number of separated rank-three blocks |
| `python3 benchmarks/weighted_quadratic/run_scaling.py` | [Details](weighted_quadratic/scaling_results.json) | Weighted sums and prescribed cuts versus both endpoint methods |
| `python3 benchmarks/clifford_reconstruction/run_benchmark.py` | [Rows](clifford_reconstruction/results.csv) · [Details](clifford_reconstruction/results.json) | Direct evaluation, derivative order, erasures and two responses agreeing on every available value |
| `python3 benchmarks/continuations/run.py` | [Comparison](continuations/README.md) · [Details](continuations/results.json) | Terminal versus adaptive records, repeated queries and two tensor conversion outcomes |
| `python3 benchmarks/continuations/interfaces.py` | [Requests and measurements](continuations/interfaces.json) | Matched parity, conditioning and coherent continuation across three representations |

These experiments exercise specific code paths. They do not measure a speedup over another simulator. A crossover on one family depends on the baseline and on how much of the structure that baseline is given.
