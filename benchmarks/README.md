# Small reproducible experiments

Run these scripts from the repository root. Each replaces the local measurements alongside its script. Compare counts, exact outputs and certificates before comparing elapsed time. Timings include the local hardware and Python runtime.

| Command | Recorded output | What varies |
|---|---|---|
| `python3 benchmarks/affine_cancellation/run_scaling.py` | [Rows](affine_cancellation/scaling.csv) · [Details](affine_cancellation/scaling.json) | Number of separated rank-three blocks |
| `python3 benchmarks/weighted_quadratic/run_scaling.py` | [Details](weighted_quadratic/scaling_results.json) | Constructed families of weighted sums |
| `python3 benchmarks/clifford_reconstruction/run_benchmark.py` | [Rows](clifford_reconstruction/results.csv) · [Details](clifford_reconstruction/results.json) | Width, derivative order and a perturbation of one pair |

These experiments exercise specific code paths. They do not measure a speedup over another simulator. For the matched comparisons still needed, see the [priority review](../literature/README.md).
