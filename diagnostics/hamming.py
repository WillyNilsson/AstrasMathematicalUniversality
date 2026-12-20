"""Exhaustive small tests of the exact-distance transfer and reserve lemmas.

The mathematical proof is in Lean. This separate implementation uses integers
as binary vectors, so XOR is addition. Python 3 standard library only.
"""
from functools import cache, reduce
from itertools import combinations, product
from operator import xor


def xor_sum(values):
    return reduce(xor, values, 0)


@cache
def neighborhoods(n, r):
    words = range(1 << n)
    masks = [w for w in words if w.bit_count() == r]
    return tuple(sum(1 << (x ^ mask) for mask in masks) for x in words)


def verify_case(columns, targets, r, d, pad):
    """Test every shift against the actual words and distance-r neighborhoods."""
    # The low two bits hold the primary group. Higher bits hold r reserve blocks.
    represented = {t ^ xor_sum(p) for t in targets for p in combinations(columns, r)}
    exceptions = set(range(4)) - represented
    v = 1 << d
    reserve = tuple(x << (2 + d*j) for j in range(r) for x in range(v))
    joined = columns + reserve + (0,) * pad
    n = len(joined)
    shifts = range(4 * v**r)
    combined = {t | (z << 2) for t in targets for z in range(v**r)} | exceptions
    if len(combined) > len(targets)*v**r + len(exceptions):
        raise AssertionError("Reserve union bound failed")
    # Enumerate binary words directly. An r-element mask flips r positions
    # even when some of their column values are zero or equal.
    words = range(1 << n)
    syndrome = [0]
    for column in joined:
        syndrome += [s ^ column for s in syndrome]
    covered = neighborhoods(n, r)
    sizes = []
    for shift in shifts:
        centers = [x for x in words if syndrome[x] ^ shift in combined]
        if reduce(int.__or__, (covered[x] for x in centers), 0) != (1 << len(words))-1:
            raise AssertionError(("Uncovered word", columns, targets, r, d, pad, shift))
        sizes.append(len(centers))
    if sum(sizes) != len(words) * len(combined):
        raise AssertionError("Exact shift average failed")
    if min(sizes)*len(shifts) > len(words)*(len(targets)*v**r + len(exceptions)):
        raise AssertionError("Repair price exceeded")


def check_hamming():
    count = 0
    # Every list of 1 to 3 columns in F_2^2 and every subset of that space.
    # Test all feasible radii. Use both a trivial and a nontrivial reserve,
    # including a padding position in the former case.
    for k in range(1, 4):
        for columns in product(range(4), repeat=k):
            for mask in range(16):
                targets = {t for t in range(4) if (mask >> t) & 1}
                for r in range(1, k + 1):
                    for d in (0, 1):
                        verify_case(columns, targets, r, d, 1-d)
                        count += 1
    return {
        "id": "NUM-HAM-001",
        "kind": "research",
        "description": "Exhaustive exact-distance transfer and repair over a two-bit primary group",
        "cases_checked": count,
        "status": "passed",
    }


if __name__ == "__main__":
    print(check_hamming())
