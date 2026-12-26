"""Certified collective column extraction and static approximate tensor trains.

Inputs are real rational Gaussian sums in the ordered bit convention of
``controlled_hybrid.GSum``.  Production routines never enumerate an address
table.  Pair and four-atom Gaussian contractions discover columns by conditional
expectations.  The default search rebuilds residuals from original columns.
The trace variant scores prefixes using contractions of the original list.
Both report an explicit final residual for each attempted cut.

The tensor-train constructor selects subspaces independently at original cuts,
then composes their projectors from the largest prefix to the smallest.  Its
cores use only adjacent original-column overlaps.  This is a static conversion,
not an approximate circuit simulator or a finder of short Gaussian lists.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from controlled_cubic import Affine, add, substitute
from controlled_gaussian_kernels import (
    BoundaryKernel, GaussianChart, canonical_key, normalize_kernel, sew,
)
from controlled_hybrid import GSum, TT, inv, mm
from controlled_rerepresentation import WorkCapExceeded, gaussian_overlap


@dataclass
class WorkLedger:
    """Explicit caps count Gaussian calls, including calls in failed attempts."""

    max_gauss_calls: int = 2_000_000
    max_terms: int = 4096
    gauss_calls: int = 0
    maximum_terms: int = 0
    point_queries: int = 0
    four_copy_calls: int = 0

    def __post_init__(self):
        if any(not isinstance(x, int) or x < 0
               for x in (self.max_gauss_calls, self.max_terms)):
            raise ValueError("nonnegative integer work caps required")

    def charge(self, calls=1):
        if self.gauss_calls + calls > self.max_gauss_calls:
            raise WorkCapExceeded("collective Gaussian-contraction cap exhausted")
        self.gauss_calls += calls

    def terms(self, count):
        if count > self.max_terms:
            raise WorkCapExceeded("collective Gaussian-list cap exhausted")
        self.maximum_terms = max(self.maximum_terms, count)

    def snapshot(self):
        return {name: getattr(self, name) for name in
                ("gauss_calls", "maximum_terms", "point_queries",
                 "four_copy_calls", "max_gauss_calls", "max_terms")}


def _sum(n, terms, work):
    """Combine equal Gaussian functions, including phases on affine support."""
    combined = {}
    count = 0
    for atom in terms:
        count += 1
        work.terms(count)
        key = canonical_key(atom)
        if key[0] == "zero":
            continue
        _, _, support, scalar, phase = key
        shape = (support, phase)
        combined[shape] = combined.get(shape, F(0)) + scalar
    result = []
    for (support, phase), scalar in combined.items():
        if not scalar:
            continue
        # canonical_key stores the phase in its free-coordinate register.
        # Lift it back to the corresponding ORIGINAL free bit positions.
        pivots = {(mask & -mask).bit_length() - 1 for mask, _ in support}
        free = tuple(i for i in range(n) if i not in pivots)
        lifted = substitute(frozenset(phase), [Affine(1 << i) for i in free])
        result.append(BoundaryKernel(n, lifted,
                      tuple(Affine(mask, const) for mask, const in support), scalar))
    return GSum(n, tuple(result))


def _overlap(left, right, work, equations=()):
    work.charge(len(left.terms) * len(right.terms))
    event = tuple(equations)
    return sum((gaussian_overlap(a, b, event)
                for a in left.terms for b in right.terms), F(0))


def _mass(value, split, prefix, work):
    return _overlap(value, value, work,
                    tuple(Affine(1 << (split + i), bit)
                          for i, bit in enumerate(prefix)))


def _four_mass(value, split, prefix, work):
    """sum_(b in prefix,a,a',b') V(a,b)V(a,b')V(a',b')V(a',b)."""
    a, b = split, value.n - split
    size = 2 * (a + b)
    rows = tuple(Affine(1 << i) for i in range(a))
    rows_other = tuple(Affine(1 << (a + i)) for i in range(a))
    cols = tuple(Affine(1 << (2 * a + i)) for i in range(b))
    cols_other = tuple(Affine(1 << (2 * a + b + i)) for i in range(b))
    maps = (rows + cols, rows + cols_other,
            rows_other + cols_other, rows_other + cols)
    work.charge(len(value.terms) ** 4)
    work.four_copy_calls += len(value.terms) ** 4
    fixed = tuple(Affine(1 << (2 * a + i), bit)
                  for i, bit in enumerate(prefix))
    total = F(0)
    for atoms in product(value.terms, repeat=4):
        phase = frozenset()
        equations = fixed
        scalar = F(1)
        for atom, images in zip(atoms, maps):
            phase = add(phase, substitute(atom.phase, list(images)))
            equations += tuple(q.compose(images) for q in atom.support)
            scalar *= atom.kappa
        result, _ = normalize_kernel(GaussianChart(size, 0, phase,
                                                   equations, scalar))
        total += result.value(0)
    return total


def choose_column(value: GSum, split: int, *, work=None):
    """Find a residual column capturing at least tr(A^2)/tr(A), exactly."""
    if not isinstance(split, int) or not 0 < split < value.n:
        raise ValueError("a nontrivial matrix cut is required")
    work = work if work is not None else WorkLedger()
    work.terms(len(value.terms))

    def stats(prefix):
        mass = _mass(value, split, prefix, work)
        if not prefix and mass <= 0:
            raise ValueError("a nonzero Gaussian matrix is required")
        return mass, _four_mass(value, split, prefix, work)

    return _select(value.n - split, stats, work)


def _select(bits, stats, work):
    """Descend using (squared mass, sum of capture numerators) per prefix."""
    mass, purity = stats(())
    if mass <= 0:
        raise ValueError("a nonzero Gaussian matrix is required")
    if purity <= 0:
        raise ArithmeticError("a nonzero matrix has positive purity")
    parent_mass, parent_q = mass, purity
    prefix = ()
    address = 0
    for i in range(bits):
        left_mass, left_q = stats(prefix + (0,))
        right_mass, right_q = parent_mass - left_mass, parent_q - left_q
        if min(left_mass, right_mass, left_q, right_q) < 0:
            raise ArithmeticError("negative exact conditional statistic")
        if not left_mass:
            if left_q:
                raise ArithmeticError("zero-mass columns have zero capture")
            bit = 1
        elif not right_mass:
            if right_q:
                raise ArithmeticError("zero-mass columns have zero capture")
            bit = 0
        else:
            bit = int(left_q * right_mass < right_q * left_mass)
        prefix += (bit,)
        address |= bit << i
        parent_mass, parent_q = ((right_mass, right_q) if bit else
                                 (left_mass, left_q))
    if parent_mass <= 0 or parent_q * mass < purity * parent_mass:
        raise ArithmeticError("conditional expectation lost its guarantee")
    return {"column": address, "column_squared_norm": parent_mass,
            "captured_squared_norm": parent_q / parent_mass,
            "source_squared_norm": mass, "purity": purity,
            "work": work.snapshot()}


def _column(value, split, address):
    return value.slice({split + i: (address >> i) & 1
                        for i in range(value.n - split)})


def _contract_left(column, value, split, work):
    work.charge(len(column.terms) * len(value.terms))
    seam = tuple(range(split))
    terms = (sew(c, v, seam, seam)[0]
             for c in column.terms for v in value.terms)
    return _sum(value.n - split, terms, work)


def _residual(original, columns, row_factors, gram_inverse, work):
    terms = list(original.terms)
    for i, column in enumerate(columns):
        for j, row in enumerate(row_factors):
            coefficient = -gram_inverse[i][j]
            if coefficient:
                work.terms(len(terms) + len(column.terms) * len(row.terms))
                terms.extend(column.tensor(row).scaled(coefficient).terms)
    return _sum(original.n, terms, work)


def _cross(xs, ys, work, equations=()):
    return tuple(tuple(_overlap(x, y, work, equations) for y in ys) for x in xs)


def _trace_product(X, Y):
    return sum((x * Y[j][i] for i, row in enumerate(X)
                for j, x in enumerate(row)), F(0))


def _trace_stats(value, split, rows, H, work):
    """Prefix statistics for (I-C H C^T)V with rows of C^T V supplied.

    H=(C^T C)^-1.  Cache A C for A=V V^T, then form B C for
    B=V[:,D] V[:,D]^T by restricting the suffix bits to each prefix D.
    Four copies are taken only of the original list.
    """
    left = tuple(range(split, value.n))
    right = tuple(range(value.n - split))

    def apply(row, prefix):
        # Multiply V by the suffix vector V^T c, restricted to D.
        tests = tuple(Affine(1 << i, b) for i, b in enumerate(prefix))
        work.charge(len(value.terms) * len(row.terms))
        restricted = tuple(BoundaryKernel(u.boundary_bits, u.phase,
                                          u.support + tests, u.kappa)
                           for u in row.terms)
        terms = (sew(v, u, left, right)[0]
                 for v in value.terms for u in restricted)
        return _sum(split, terms, work)

    AC = tuple(apply(row, ()) for row in rows)
    HAH = mm(mm(H, _cross(rows, rows, work)), H)

    def stats(prefix):
        constraints = tuple(Affine(1 << i, b) for i, b in enumerate(prefix))
        BC = tuple(apply(row, prefix) for row in rows) if prefix else AC
        CBC = _cross(rows, rows, work, constraints)
        mass = _mass(value, split, prefix, work) - _trace_product(H, CBC)
        score = (_four_mass(value, split, prefix, work)
                 - 2 * _trace_product(H, _cross(AC, BC, work))
                 + _trace_product(HAH, CBC))
        return mass, score

    return stats


def bicriteria_budget(total, tolerance, target_rank):
    """Integer upper bound 4*r*ceil(log2(T/tolerance))+1; no float tests."""
    total, tolerance = F(total), F(tolerance)
    if tolerance <= 0 or not isinstance(target_rank, int) or target_rank < 1:
        raise ValueError("positive tolerance and target rank required")
    if total <= tolerance:
        return 0
    ratio = total / tolerance
    k = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
    if ratio.numerator > ratio.denominator << k:
        k += 1
    return 4 * target_rank * k + 1


def extract_columns(value: GSum, split: int, tolerance, *, max_rank: int,
                    work=None, use_trace=False):
    """Certified orthogonal column projection, or an honest exhausted cap.

    ``tolerance`` bounds squared Frobenius error.  No rank-tail premise is
    assumed by the verifier.  The bicriteria theorem supplies a sufficient
    cap when the best-rank-r squared tail is <= tolerance/2. With use_trace,
    score the projected matrix via contractions of the original atoms.
    """
    tolerance = F(tolerance)
    if (not isinstance(split, int) or not 0 < split < value.n or
            tolerance < 0 or not isinstance(max_rank, int) or max_rank < 0):
        raise ValueError("valid cut, nonnegative tolerance and rank cap required")
    work = work if work is not None else WorkLedger()
    work.terms(len(value.terms))
    original = _sum(value.n, value.terms, work)
    total = _mass(original, split, (), work)
    residual = original
    current = total
    addresses, columns, rows, grams, steps = [], [], [], [], []
    gi = ()
    while current > tolerance and len(columns) < max_rank:
        if use_trace and columns:
            stats = _trace_stats(original, split, rows, gi, work)
            choice = _select(value.n - split, stats, work)
            if choice["source_squared_norm"] != current:
                raise ArithmeticError("inconsistent trace mass")
        else:
            choice = choose_column(residual, split, work=work)
        address = choice["column"]
        column = _column(original, split, address)
        if address in addresses:
            raise ArithmeticError("selected an already projected original column")
        cross = [_overlap(old, column, work) for old in columns]
        diagonal = _overlap(column, column, work)
        for row, entry in zip(grams, cross):
            row.append(entry)
        grams.append(cross + [diagonal])
        addresses.append(address)
        columns.append(column)
        rows.append(_contract_left(column, original, split, work))
        gi = inv(tuple(tuple(row) for row in grams))
        if use_trace:
            new = total - _trace_product(gi, _cross(rows, rows, work))
        else:
            residual = _residual(original, columns, rows, gi, work)
            new = _mass(residual, split, (), work)
        if new < 0 or current - new != choice["captured_squared_norm"]:
            raise ArithmeticError("orthogonal residual failed its exact certificate")
        steps.append({"column": address, "before": current, "after": new,
                      "purity": choice["purity"],
                      "captured": choice["captured_squared_norm"]})
        current = new
    if use_trace and columns:
        residual = _residual(original, columns, rows, gi, work)
    return {"status": "certified" if current <= tolerance else "rank_cap_exhausted",
            "split": split, "rank": len(columns), "columns": tuple(columns),
            "column_addresses": tuple(addresses), "row_factors": tuple(rows),
            "gram": tuple(tuple(row) for row in grams), "inverse_gram": gi,
            "residual": residual, "error_squared": current,
            "source_squared_norm": total, "steps": tuple(steps),
            "work": work.snapshot()}


def _zero_train(n):
    return TT(tuple((((F(0),),), ((F(0),),)) for _ in range(n)))


def approximate_train(value: GSum, tolerance, *, target_rank: int,
                      max_rank=None, work=None, use_trace=False):
    """Static Gaussian-sum -> TT with sum-of-original-cut-errors certificate.

    If every unfolding has best-rank-r squared tail <= tolerance/[2(n-1)],
    target_rank=r supplies a polynomial bicriteria construction, subject to
    the explicitly supplied WorkLedger resource caps.  Otherwise
    the routine may still succeed, or returns the failing cap and its actual
    residual.  It does not assert an optimal-rank lower bound on cap failure.
    Set use_trace=True for expanded trace scores after the first pivot.
    """
    tolerance = F(tolerance)
    if (value.n < 1 or tolerance <= 0 or not isinstance(target_rank, int)
            or target_rank < 1 or
            (max_rank is not None and (not isinstance(max_rank, int) or max_rank < 0))):
        raise ValueError("positive boundary size, tolerance and target rank required")
    work = work if work is not None else WorkLedger()
    work.terms(len(value.terms))
    total = _overlap(value, value, work)
    if total <= tolerance:
        return {"status": "certified", "train": _zero_train(value.n),
                "error_squared_bound": total, "cuts": (),
                "source_squared_norm": total, "work": work.snapshot()}
    if value.n == 1:
        work.point_queries += 2
        train = TT(((((value.value(0),),), ((value.value(1),),)),))
        return {"status": "certified", "train": train,
                "error_squared_bound": F(0), "cuts": (),
                "source_squared_norm": total, "work": work.snapshot()}
    per_cut = tolerance / (value.n - 1)
    cap = (bicriteria_budget(total, per_cut, target_rank)
           if max_rank is None else max_rank)
    cuts = []
    for split in range(1, value.n):
        result = extract_columns(value, split, per_cut, max_rank=cap, work=work,
                                 use_trace=use_trace)
        cuts.append(result)
        if result["status"] != "certified":
            return {"status": "rank_cap_exhausted", "cut": split,
                    "cuts": tuple(cuts), "source_squared_norm": total,
                    "work": work.snapshot()}
    first = cuts[0]["columns"]
    work.point_queries += 2 * len(first)
    cores = [tuple((tuple(c.value(bit) for c in first),) for bit in (0, 1))]
    for index in range(1, len(cuts)):
        previous, current = cuts[index - 1], cuts[index]
        core = []
        for bit in (0, 1):
            sliced = tuple(c.slice({index: bit}) for c in current["columns"])
            cross = tuple(tuple(_overlap(a, b, work) for b in sliced)
                          for a in previous["columns"])
            core.append(mm(previous["inverse_gram"], cross))
        cores.append(tuple(core))
    last = cuts[-1]
    work.point_queries += 2 * len(last["row_factors"])
    cores.append(tuple(mm(last["inverse_gram"],
                          tuple((row.value(bit),) for row in last["row_factors"]))
                       for bit in (0, 1)))
    train = TT(tuple(cores))
    error = sum((cut["error_squared"] for cut in cuts), F(0))
    if error > tolerance or train.mass() > total:
        raise ArithmeticError("projection-chain certificate failed")
    return {"status": "certified", "train": train,
            "error_squared_bound": error, "cuts": tuple(cuts),
            "source_squared_norm": total, "rank_cap": cap,
            "work": work.snapshot()}


def verify_train(value: GSum, train: TT, addresses, *, work=None):
    """Verify a proposed static train using only the source, cores and addresses.

    Give one list of suffix integers per cut.  For the zero approximation
    or the one-site case give no lists.  Return a rational squared-error
    upper bound.  Reject invalid witnesses with ValueError.  Work caps
    raise WorkCapExceeded.  A different gauge need not pass the core test.
    """
    if value.n != train.n:
        raise ValueError("source and train lengths differ")
    work = work if work is not None else WorkLedger()
    work.terms(len(value.terms))
    try:
        addresses = tuple(tuple(group) for group in addresses)
    except TypeError as exc:
        raise ValueError("expected a sequence of address lists") from exc
    if not addresses:
        if not train.mass():
            return _overlap(value, value, work)
        if value.n == 1:
            work.point_queries += 2
            if all(train.value(i) == value.value(i) for i in (0, 1)):
                return F(0)
        raise ValueError("missing cut addresses or invalid one-site core")
    if len(addresses) != value.n - 1:
        raise ValueError("expected one address list per internal cut")

    total = _overlap(value, value, work)
    loss = F(0)
    prev = gram = None
    for t, group in enumerate(addresses, 1):
        if (len(group) != len(train.cores[t-1][0][0]) or
                any(type(b) is not int or not 0 <= b < 1 << (value.n-t)
                    for b in group) or len(set(group)) != len(group)):
            raise ValueError("invalid suffix address list")
        cols = tuple(_column(value, t, b) for b in group)
        # Verify G_{t-1} A_t(z) = K_t(z), without replaying selection.
        for z, mat in enumerate(train.cores[t-1]):
            if t == 1:
                work.point_queries += len(cols)
                ok = mat == (tuple(c.value(z) for c in cols),)
            else:
                slices = tuple(c.slice({t-1: z}) for c in cols)
                ok = mm(gram, mat) == _cross(prev, slices, work)
            if not ok:
                raise ValueError(f"core at site {t} disagrees with selected columns")
        gram = _cross(cols, cols, work)
        try:
            H = inv(gram)
        except ArithmeticError as exc:
            raise ValueError("dependent selected columns") from exc
        rows = tuple(_contract_left(c, value, t, work) for c in cols)
        # Frobenius loss = ||V||^2 - tr(G^-1 (C^T V)(C^T V)^T).
        loss += total - _trace_product(H, _cross(rows, rows, work))
        prev = cols

    for z, mat in enumerate(train.cores[-1]):
        if mm(gram, mat) != _cross(prev, (value.slice({value.n-1: z}),), work):
            raise ValueError("terminal core disagrees with selected columns")
    return loss
