# Where the algorithms live

Run commands from the repository root. The directories below contain independent research implementations. Several modules use local imports, so the test runner invokes them in separate Python processes.

| Question | Entry point | Example |
|---|---|---|
| Can an involution remove history variables? | [M1 implementation](affine_cancellation/cancellation.py) | `python3 code/affine_cancellation/cancellation.py --demo --blocks 2` |
| Can I evaluate a weighted sum or a Pauli path expansion? | [Weighted sums](weighted_quadratic/algorithms.py), [Pauli paths](weighted_quadratic/pauli.py), [trellises](controlled_contraction/controlled_trellis.py) | `python3 tests/weighted_quadratic/test_algorithms.py` |
| Can a few angles certify an expectation? | [Reconstruction](clifford_reconstruction/reconstruction.py) | `python3 code/clifford_reconstruction/demo.py --pairs 8 --order 1` |
| Can I reuse a Gaussian expansion or recover a train? | [Core search and conversions](controlled_contraction/controlled_rerepresentation.py), [output laws](controlled_contraction/controlled_output_law.py), [collective search](controlled_contraction/controlled_collective.py) | `python3 code/controlled_contraction/verify_all.py --output-dir build/controls` |
| Does a small cubic pair have the required layout? | [M7 solver](../research/cubic_walsh/hidden_layout.py) | `python3 research/cubic_walsh/check_reversal.py --repo` |

For M6 use the [complex cofactor checks](../papers/mixed_representation/check_complex.py). The [review guides](../papers/README.md) explain which algorithms have a full implementation and which are mathematical results only. A reported resource limit means the corresponding computation ended without a certified answer.
