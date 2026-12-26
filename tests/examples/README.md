# Reproducing the manuscript examples

Run each script from the repository root with Python 3.10 or later, assertions enabled and the [repository dependencies](../../requirements.txt) installed. For example, run `python3 -B tests/examples/check_m7.py`. The [finite suite](../../tools/test.py) runs them all.

| Script | What it checks |
|---|---|
| [check_m1.py](check_m1.py) | A sign-reversing involution that changes the endpoint is rejected. |
| [check_histories.py](check_histories.py) | Compare direct integer amplitudes, M1 cancellation and the M4 output compiler on the same gate lists. |
| [check_m2a.py](check_m2a.py) | A 201-bit example where the exact prefix enables a certificate. Another order permits an exact evaluation. |
| [check_m2b.py](check_m2b.py) | Enumerators on small matrices and an independent smallness check. |
| [check_m3.py](check_m3.py) | Compare period-reduced derivative grids and direct evaluation at the stated caps. |
| [check_events.py](check_events.py) | A tuple, list and single-use iterator must describe the same event in every term pair. |
| [check_m5.py](check_m5.py) | Verify the Walsh train and a rank-one fit missed by the chosen columns. |
| [check_m6.py](check_m6.py) | Verify exact evaluation for the scrambled triangle and count the quadratic sums it avoids. |
| [check_m7.py](check_m7.py) | A change in lower terms preserves the split and reverses the overlap sign outside the path promise. |
| [check_continuation.py](check_continuation.py) | Compare phase choices with identical terminal laws under the same final Hadamard. |

The [local measurement checks](../../research/cubic_walsh/check_records.py) and [feedback experiments](../../benchmarks/continuations/README.md) exercise related questions. All these tests use finite examples. The scaling claims depend on the proofs in the [papers](../../papers/README.md).
