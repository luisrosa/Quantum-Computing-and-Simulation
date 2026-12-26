"""Recheck M3 Table 1 and count a period-reduced grid on the GHZ pair.

Run from the Quantum-Computing-and-Simulation repository root with
    python3 -B tests/examples/check_m3.py
The code uses the evaluator and reconstruction routines. Only the
sample schedule, change of variable and exact target check are new here.
Counts cover Clifford amplitudes, including precision retries. They do
not measure total work or the cost of the rational reconstruction.
"""

from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import sys

sys.dont_write_bytecode = True
if not Path("code/clifford_reconstruction").is_dir():
    raise SystemExit("Run from the Quantum-Computing-and-Simulation root.")
sys.path.insert(0, str(Path("code").resolve()))
from clifford_reconstruction import (
    JetResult, aliased_ghz, evaluate_jet, reconstruct, reconstruct_circuit,
)

TOL = F(1, 2**24)  # Table 1 sample tolerance and reconstruction allowance
FIVE = (0, 1, 3, 5, 7)  # Fixed in advance, identical for both target signs


def check_target(interval, sign):
    """Check sign and inclusion of sign/sqrt(2) by exact rational squaring."""
    lo, hi = interval.lo, interval.hi
    if sign == -1:
        lo, hi = -hi, -lo
    if not (0 < lo and 2 * lo**2 <= 1 <= 2 * hi**2):
        raise AssertionError("Incorrect sign or missed exact target")


def reduced(circuit, chosen):
    # F(phi) = E(phi/2) has degree four since E is pi-periodic of degree
    # eight. Jet metadata can be translated exactly: F'(phi)/4 = E'(theta)/8.
    jets = []
    for j in range(8):
        phi_pi = F(2*j+1, 8)
        if j not in chosen:
            # These grid locations are omitted by design, never evaluated.
            jets.append(JetResult("erasure", phi_pi, 1, 4, reason="not requested"))
            continue
        jet = evaluate_jet(circuit, phi_pi/2, order=1, cap=0, degree=8, eta=TOL)
        if not jet.ok:
            raise AssertionError(jet.reason)
        jets.append(replace(jet, anchor_pi=phi_pi, normalization_degree=4))
    # The complete grid uses the default stable rule. The sparse grid
    # needs the opt-in a posteriori residual check of section 5.5.
    result = reconstruct(4, jets, order=1, zeta=TOL, residual_bits=192)
    return result, jets


def report(sign, label, cap, interval, jets, expected_calls):
    check_target(interval, sign)
    calls = sum(j.stats["total_amplitude_evaluations"] for j in jets if j.ok)
    if calls != expected_calls:
        raise AssertionError((label, calls, expected_calls))
    print(f"{sign:+d}  {label:25}  K={cap}  amplitudes={calls:2d}  "
          f"radius={float(interval.radius):.5g}")


def main():
    for sign in (1, -1):
        circuit = aliased_ghz(sign)
        full, jets = reconstruct_circuit(circuit, nodes=16, order=1, cap=0,
                                         eta=TOL, zeta=TOL)
        if full.status != "ok" or full.erasures:
            raise AssertionError(full.reason)
        report(sign, "original 16 jets", 0, full.interval, jets, 80)
        for chosen, calls, mode in ((range(8), 40, "stable_grid"),
                                    (FIVE, 25, "verified_residual")):
            result, jets = reduced(circuit, chosen)
            if result.status != "ok" or result.certificate["regime"] != mode:
                raise AssertionError(result.reason)
            report(sign, f"{len(chosen)} jets {mode}", 0, result.interval, jets, calls)
        # Match the direct control to the radius of the original schedule.
        for cap in (0, 4):
            direct = evaluate_jet(circuit, F(0), order=0, cap=cap, degree=8,
                                  eta=full.interval.radius)
            if cap == 0:
                if direct.ok:
                    raise AssertionError("Expected direct erasure at K=0")
                print(f"{sign:+d}  direct at K=0 erased")
            elif direct.ok:
                report(sign, "direct", cap, direct.intervals[0], [direct], 16)
            else:
                raise AssertionError(direct.reason)


if __name__ == "__main__":
    main()
