#!/usr/bin/env python3
"""Run a complete certified reconstruction; all printed bounds are rational."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from clifford_reconstruction.evaluator import cosine_family, perturbed_family
from clifford_reconstruction.reconstruction import reconstruct_circuit


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--pairs", type=int, default=8)
    p.add_argument("--order", type=int, default=1)
    p.add_argument("--cap", type=int, default=None)
    p.add_argument("--nodes", type=int, default=None)
    p.add_argument("--perturb", type=int, default=0, help="number of pairs with pi/7 offset")
    p.add_argument("--eta-bits", type=int, default=30)
    p.add_argument("--max-bits", type=int, default=4096)
    p.add_argument("--max-terms", type=int, default=None)
    args = p.parse_args()
    if not 0 <= args.perturb <= args.pairs:
        p.error("perturb must lie between zero and pairs")
    if args.eta_bits < 1:
        p.error("eta-bits must be positive")
    # Set v_j=1 on perturbed pairs so their nonzero residual changes the scalar.
    basis = sum(1 << (2 + 2 * j) for j in range(args.perturb))
    circuit = (perturbed_family(args.pairs, {j: F(1, 7) for j in range(args.perturb)}, basis)
               if args.perturb else cosine_family(args.pairs))
    cap = args.cap if args.cap is not None else 2 * args.perturb + 1
    result, jets = reconstruct_circuit(circuit, nodes=args.nodes, order=args.order,
                                      cap=cap, eta=F(1, 1 << args.eta_bits),
                                      zeta=F(1, 1 << args.eta_bits),
                                      max_bits=args.max_bits, max_terms=args.max_terms)
    report = {"input": {"qubits": circuit.n, "rotations": circuit.rotations,
                         "pairs": args.pairs, "perturbed_pairs": args.perturb,
                         "order": args.order, "cap": cap},
              "result": result.as_dict(), "node_results": [j.as_dict() for j in jets]}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
