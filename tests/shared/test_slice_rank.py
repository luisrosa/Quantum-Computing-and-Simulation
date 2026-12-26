"""A balanced five-bit phase with two different slice ranks."""
import json


def phase(u):
    a, b, c, y, z = ((u >> i) & 1 for i in range(5))
    return (b & y) ^ (c & z) ^ (a & b & c)


def difference(u, directions):
    if not directions:
        return phase(u)
    return difference(u, directions[1:]) ^ difference(u ^ directions[0], directions[1:])


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length() - 1
            if k in pivots:
                row ^= pivots[k]
            else:
                pivots[k] = row
                break
    return len(pivots)


def run():
    kernel = (0, 2, 4, 6)
    correlations = [sum((-1) ** difference(u, (h,)) for u in range(32)) for h in kernel]
    assert correlations == [32, 0, 0, 0]
    slice_basis = (2, 4, 8, 16)
    assert all(difference(0, (h, v, w)) == 0
               for h in (2, 4) for v in slice_basis for w in slice_basis)
    ranks = []
    for a in (0, 1):
        rows = [sum(difference(a, (h, k)) << j for j, k in enumerate((2, 4)))
                for h in (2, 4)]
        ranks.append(binary_rank(rows))
    assert ranks == [0, 2]
    return {"example": "balanced phase with varying slice rank", "balance_correlations": correlations,
            "relative_slice_condition": True, "slice_ranks": ranks, "passed": True}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
