# Where the algorithms live

For the [motivation](../MOTIVATION.md), begin with the [two executable machines](../examples/README.md). The implementations here address the specific problems in the [papers](../papers/README.md).

Run commands from the repository root. The directories below cover different input models. M2A and M3 share the [lossless rational format](weighted_quadratic/certificate_rationals.py). Several modules use local imports, so the test runner invokes them in separate Python processes.

| Question | Entry point | Example |
|---|---|---|
| Can an involution remove history variables? | [M1 implementation](affine_cancellation/cancellation.py) | `python3 code/affine_cancellation/cancellation.py --demo --blocks 2` |
| Can we evaluate a weighted sum or a Pauli path expansion? | [Weighted sums](weighted_quadratic/algorithms.py), [prescribed cuts](weighted_quadratic/prefix_suffix.py), [Pauli paths](weighted_quadratic/pauli.py), [trellises](controlled_contraction/controlled_trellis.py) | `python3 tests/weighted_quadratic/test_algorithms.py` |
| Can a few angles certify an expectation? | [Reconstruction](clifford_reconstruction/reconstruction.py) | `python3 code/clifford_reconstruction/demo.py --pairs 8 --order 1` |
| Can we reuse a Gaussian expansion or recover a train? | [Core search and conversions](controlled_contraction/controlled_rerepresentation.py), [output laws](controlled_contraction/controlled_output_law.py), [collective search](controlled_contraction/controlled_collective.py) | `python3 code/controlled_contraction/verify_all.py --output-dir build/controls` |
| Does a small cubic pair have the required layout? | [M7 solver](../research/cubic_walsh/hidden_layout.py) | `python3 research/cubic_walsh/check_reversal.py --repo` |
| Can we decide the promised sign with one list and one bit? | [M6 readout](../research/cubic_walsh/one_sided_readout.py) | `python3 research/cubic_walsh/check_readout.py` |

## Testing an intermediate record

[record_test.py](controlled_contraction/record_test.py) uses the original phase and M4's compiled slices. The [example](../research/hidden_records/README.md) specifies the balance promise, the returned separating event and the scope of the optimization routine.

## A core witness for M4

By default, the output-law compiler tries increasing defect bounds, charging failed searches as well. A supplied integer bound requests a single feasibility search and can yield a much smaller core. The search takes the quadratic parts of the supplied polynomials. A positive result includes binary masks giving each core vector in the input list, including when the list is redundant. It also returns a common factor or three covectors spanning the supporting space. For a positive target dimension d, the work cap charges up to three star tests per probe and one extra extension test only at d = 3. The probe count is at most 2^(c+1) − 1. Run the independent verifier with the implementation enabled.

~~~sh
python3 literature/check_m4.py --repo
python3 tests/volume2/test_core_search.py
~~~

For M6 use the [complex cofactor checks](../papers/mixed_representation/check_complex.py). The [review guides](../papers/README.md) explain which algorithms have a full implementation and which are mathematical results only. A reported resource limit means the corresponding computation ended without a certified answer.
