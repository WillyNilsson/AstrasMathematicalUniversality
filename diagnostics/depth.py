"""Finite exact diagnostics for DEPTH-019. No Lean verification is implied."""

from fractions import Fraction
from itertools import combinations, product


# Version 19 minima indexed by B (rows) and extra depth d (columns), starting at 1.
EXPECTED = (
    (1,),
    (2, 1),
    (3, 2, 1),
    (3, 2, 2, 1),
    (4, 3, 2, 2, 1),
    (4, 3, 2, 2, 2, 1),
    (4, 3, 3, 2, 2, 2, 1),
    (4, 3, 3, 2, 2, 2, 2, 1),
)


def contribution(a, b, k):
    return min(a, k) + min(b, k) - min(a + b, k)


def check_block(p, k, a, b):
    """Enumerate residue classes for a single multiplication-by-p^k block."""
    source, target = p**a, p**(a + b)
    image = {p**k * x % target for x in range(target)}
    reps = range(min(source, p**k))
    lost = sum(p**b * x % target in image for x in reps)
    outgoing = [x for x in range(source) if p**k * x % source == 0]
    if lost != p**contribution(a, b, k):
        raise AssertionError(f"Incoming kernel mismatch at {p=}, {k=}, {a=}, {b=}")
    if len(outgoing) != len(reps) or len({p**b * x % target for x in outgoing}) != len(outgoing):
        raise AssertionError(f"Outgoing block mismatch at {p=}, {k=}, {a=}, {b=}")


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for pivot in sorted(basis):
            if v[pivot]:
                v = [x - v[pivot] * y for x, y in zip(v, basis[pivot])]
        if any(v):
            pivot = next(i for i, x in enumerate(v) if x)
            basis[pivot] = [x / v[pivot] for x in v]
    return len(basis)


def minimum_span_size(bound, extra):
    """Search all smaller subsets before accepting a spanning set."""
    target = tuple(range(1, bound + 1))
    # Symmetry permits a <= b. Clipping either argument at B preserves the row.
    choices = [
        tuple(contribution(a, b, k) for k in target)
        for a in target
        for b in range(a, min(bound, bound + extra - a) + 1)
    ]
    for size in target:
        for rows in combinations(choices, size):
            if rank(rows + (target,)) == rank(rows):
                return size
    raise AssertionError(f"No spanning set for {bound=}, {extra=}")


def check_depth():
    blocks = 0
    for p, k, a, b in product((2, 3), range(1, 9), range(1, 7), range(1, 7)):
        if a + b <= 7:
            check_block(p, k, a, b)
            blocks += 1

    budgets = 0
    for bound, row in enumerate(EXPECTED, 1):
        for extra, expected in enumerate(row, 1):
            m = minimum_span_size(bound, extra)
            if m != expected or bound > extra * (2**m - 1):
                raise AssertionError(f"Span mismatch for {bound=}, {extra=}, {m=}")
            ratio, remainder = divmod(bound, extra)
            if not remainder and ratio & (ratio - 1) == 0 and m != ratio.bit_length():
                raise AssertionError(f"Dyadic mismatch for {bound=}, {extra=}")
            budgets += 1

    if (blocks, budgets) != (336, 36):
        raise AssertionError("Unexpected coverage for DEPTH-019")
    return {
        "id": "NUM-DEPTH-019",
        "kind": "research",
        "description": "Exact residue maps and rational span minima for 1 ≤ d ≤ B ≤ 8",
        "cases_checked": blocks + budgets,
        "blocks": blocks,
        "budgets": budgets,
        "status": "passed",
    }
