"""Certified cap discovery and factor-aware exact hybrid simulation.

The primitive rank and Gaussian tests are those of ``controlled_hybrid``.
This module retains the failed rank minor, charges unsuccessful restart
stages, and constructs syntactic independent components.  None of its
entry points enumerates a dense boundary table.  The mathematical contract
is Volume II, chapter 4.  Outside a supplied cap it certifies failure of
that cover, not failure of other classical simulation methods.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
import hashlib
import json

from controlled_cubic import Affine
from controlled_gaussian_kernels import BoundaryKernel
from controlled_hybrid import GSum, TT, recognize_train, sample_ticket, to_train
from controlled_rerepresentation import recognize_gaussian_sum


def _validated(n, gates, input_bits, parity):
    if (any(not isinstance(x, int) for x in (n, input_bits, parity))
            or n < 1 or not 0 <= input_bits < 1 << n
            or not 0 <= parity < 1 << n):
        raise ValueError("invalid circuit boundary")
    arities = {"H": 1, "Z": 1, "CZ": 2, "CCZ": 3}
    gates = tuple(tuple(g) for g in gates)
    for g in gates:
        if (not g or g[0] not in arities or len(g) != arities[g[0]] + 1
                or len(set(g[1:])) != len(g) - 1
                or any(not isinstance(i, int) or not 0 <= i < n for i in g[1:])):
            raise ValueError("invalid literal gate")
    return gates


def _digest(n, gates, input_bits):
    payload = json.dumps((n, gates, input_bits), separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


@dataclass(frozen=True)
class CapFailure:
    """Replayable first-failure record, with a directly inspectable minor.

    The return history and negative Gaussian decisions are certified by
    replay, not by a claim that the rank minor alone certifies the gap.
    ``prefix`` and ``return_cuts`` count gates starting at one.
    """
    circuit_digest: str
    k: int
    rank_cap: int
    prefix: int
    gap: int
    return_cuts: tuple[int, ...]
    rank_cut: int
    rows: tuple[int, ...]
    columns: tuple[int, ...]
    minor: tuple[tuple[F, ...], ...]


def simulate_certified(n, gates, *, k, R, input_bits=0, parity=1):
    """Decide the fixed-order hybrid coverage and evaluate on success.

    Coverage is ``g_t <= k or chi_t <= R`` at every prefix.  A rejected
    prefix retains an (R+1)-minor of its true unnormalized state.  The
    numerator convention is H=[[1,1],[1,-1]], with final norm 2**H_count.
    """
    gates = _validated(n, gates, input_bits, parity)
    if not isinstance(k, int) or k < 0 or not isinstance(R, int) or R < 1:
        raise ValueError("invalid hybrid caps")
    G = GSum(n, (BoundaryKernel(n, support=tuple(
        Affine(1 << i, (input_bits >> i) & 1) for i in range(n))),))
    T = TT(tuple(tuple(((F(b == ((input_bits >> i) & 1)),),)
                       for b in (0, 1)) for i in range(n)))
    H = gap = 0
    history, returns = [], []
    for j, gate in enumerate(gates, 1):
        Gnew = G.update(gate) if G is not None else None
        Tnew = T.update(gate) if T is not None else None
        H += gate[0] == "H"
        gap += gate[0] == "CCZ"
        candidate = None
        if Gnew is not None:
            recognition = recognize_gaussian_sum(Gnew.terms, boundary_bits=n)
            if recognition["is_gaussian"]:
                candidate = recognition["kernel"]
            recognition_kind = "Gaussian-list"
        else:
            candidate = recognize_train(Tnew)
            recognition_kind = "tensor-train"
        if candidate is not None:
            G = GSum(n, (candidate,))
            gap = 0
            returns.append(j)
        else:
            G = Gnew if gap <= k else None
        source = Tnew if Tnew is not None else Gnew
        rank_test = to_train(source, R)
        T = rank_test.get("train")
        history.append({"cut": j, "gaussian": G is not None,
                        "train": T is not None, "gap": gap,
                        "return": candidate is not None,
                        "recognition_source": recognition_kind,
                        "train_ranks": rank_test.get("ranks")})
        if G is None and T is None:
            if source.mass() != 1 << H:
                raise ArithmeticError("failure-source normalization failed")
            certificate = CapFailure(
                _digest(n, gates, input_bits), k, R, j, gap, tuple(returns),
                rank_test["cut"], rank_test["rows"], rank_test["cols"],
                rank_test["minor"])
            return {"status": "outside_cover", "certificate": certificate,
                    "history": history, "hadamards": H}
    state = G if G is not None else T
    if state.mass() != 1 << H:
        raise ArithmeticError("normalization failed")
    return {"status": "exact", "value": state.parity(parity) / (1 << H),
            "state": state, "hadamards": H, "history": history,
            "caps": (k, R)}


def verify_cap_failure(n, gates, certificate, *, input_bits=0):
    """Verify the complete failure record by deterministic capped replay.

    This includes Gaussian nonreturn tests and the provenance of every
    queried amplitude.  Comparing a minor without such provenance would
    not verify membership of a particular circuit in the rejected regime.
    """
    if not isinstance(certificate, CapFailure):
        return False
    if (not isinstance(certificate.k, int) or certificate.k < 0
            or not isinstance(certificate.rank_cap, int) or certificate.rank_cap < 1):
        return False
    gates = _validated(n, gates, input_bits, 0)
    if certificate.circuit_digest != _digest(n, gates, input_bits):
        return False
    result = simulate_certified(n, gates, k=certificate.k,
                                R=certificate.rank_cap, input_bits=input_bits,
                                parity=0)
    return (result["status"] == "outside_cover"
            and result["certificate"] == certificate)


def adaptive_simulate(n, gates, *, input_bits=0, parity=1, max_stage=None):
    """Try (k,R)=(j,2**j), retaining every unsuccessful stage certificate.

    If max_stage is omitted, termination is guaranteed by the full
    physical rank bound at stage floor(n/2), possibly exponentially late.
    A user cap returns ``stage_limit`` instead of suggesting nonexistence
    of a successful larger cap.  It never silently omits failed stages.
    """
    gates = _validated(n, gates, input_bits, parity)
    if max_stage is not None and (not isinstance(max_stage, int) or max_stage < 0):
        raise ValueError("invalid stage limit")
    stop = n // 2 if max_stage is None else min(max_stage, n // 2)
    attempts = []
    for stage in range(stop + 1):
        result = simulate_certified(n, gates, k=stage, R=1 << stage,
                                    input_bits=input_bits, parity=parity)
        attempts.append({"stage": stage, "caps": (stage, 1 << stage),
                         "status": result["status"],
                         "certificate": result.get("certificate"),
                         "prefixes_examined": len(result["history"])})
        if result["status"] == "exact":
            return {**result, "attempts": attempts, "successful_stage": stage}
    if max_stage is None:
        raise ArithmeticError("full physical rank cap unexpectedly failed")
    return {"status": "stage_limit", "attempts": attempts}


def interaction_components(n, gates):
    """Construct components of the gate-support hypergraph, including idle wires."""
    gates = _validated(n, gates, 0, 0)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for gate in gates:
        root = find(gate[1])
        for wire in gate[2:]:
            parent[find(wire)] = root
    groups = {}
    for wire in range(n):
        groups.setdefault(find(wire), []).append(wire)
    return tuple(sorted((tuple(v) for v in groups.values()), key=lambda c: c[0]))


def _local_bits(word, wires):
    return sum(((word >> wire) & 1) << j for j, wire in enumerate(wires))


def simulate_components(n, gates, *, input_bits=0, parity=1, max_stage=None,
                        retain_all=True):
    """Independently adapt caps on syntactically constructed tensor factors.

    With retain_all=False, components on which the selected parity is the
    identity are omitted; this version provides only the selected scalar.
    With retain_all=True, exact full-law ticket sampling remains available.
    """
    gates = _validated(n, gates, input_bits, parity)
    if max_stage is not None and (not isinstance(max_stage, int) or max_stage < 0):
        raise ValueError("invalid stage limit")
    if not isinstance(retain_all, bool):
        raise ValueError("retain_all must be Boolean")
    components = interaction_components(n, gates)
    output, value, total_H = [], F(1), 0
    for wires in components:
        local_parity = _local_bits(parity, wires)
        mapping = {wire: i for i, wire in enumerate(wires)}
        local_gates = tuple((g[0], *(mapping[i] for i in g[1:]))
                            for g in gates if g[1] in mapping)
        if not retain_all and local_parity == 0:
            output.append({"wires": wires, "status": "irrelevant",
                           "value": F(1)})
            continue
        result = adaptive_simulate(len(wires), local_gates,
                                   input_bits=_local_bits(input_bits, wires),
                                   parity=local_parity, max_stage=max_stage)
        output.append({"wires": wires, **result})
        if result["status"] != "exact":
            return {"status": "stage_limit", "components": output,
                    "retain_all": retain_all}
        value *= result["value"]
        total_H += result["hadamards"]
    return {"status": "exact", "value": value, "components": output,
            "hadamards": total_H, "retain_all": retain_all, "n": n}


def sample_component_ticket(result, ticket):
    """Map one H-bit ticket to a sample from the factorized physical law."""
    if (result.get("status") != "exact" or not result.get("retain_all")
            or not isinstance(ticket, int)
            or not 0 <= ticket < 1 << result["hadamards"]):
        raise ValueError("complete exact component state and valid ticket required")
    sample = 0
    for item in result["components"]:
        h = item["hadamards"]
        local_ticket = ticket & ((1 << h) - 1)
        ticket >>= h
        x = sample_ticket(item["state"], h, local_ticket)
        for j, wire in enumerate(item["wires"]):
            sample |= ((x >> j) & 1) << wire
    return sample


def parity_cone(n, gates, *, input_bits=0, parity=1):
    """Construct the ordinary backward gate-support cone of a final parity.

    This uses support propagation, without assuming that every touched
    gate actually changes the observable.  It preserves the selected
    scalar, not the full output state or distribution.
    """
    gates = _validated(n, gates, input_bits, parity)
    live = {i for i in range(n) if parity >> i & 1}
    kept = []
    for index in range(len(gates) - 1, -1, -1):
        support = set(gates[index][1:])
        if live.intersection(support):
            kept.append(index)
            live.update(support)
    wires = tuple(sorted(live))
    mapping = {wire: i for i, wire in enumerate(wires)}
    kept.reverse()
    return {"wires": wires, "gate_indices": tuple(kept),
            "gates": tuple((gates[j][0], *(mapping[i] for i in gates[j][1:]))
                           for j in kept),
            "input_bits": _local_bits(input_bits, wires),
            "parity": _local_bits(parity, wires),
            "removed_gates": len(gates) - len(kept)}


def evaluate_selected(n, gates, *, input_bits=0, parity=1, max_stage=None):
    """Prune the backward support cone, then use componentwise hybrid caps."""
    cone = parity_cone(n, gates, input_bits=input_bits, parity=parity)
    if not cone["wires"]:
        return {"status": "exact", "value": F(1), "cone": cone,
                "components": [], "retain_all": False}
    result = simulate_components(len(cone["wires"]), cone["gates"],
                                 input_bits=cone["input_bits"], parity=cone["parity"],
                                 max_stage=max_stage, retain_all=False)
    return {**result, "cone": cone}
