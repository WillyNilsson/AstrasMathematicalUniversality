"""V88, exact controls for the real-to-complex and all-place extension."""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def times(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def scale(x, n):
    return n*x[0], n*x[1]


def add_all(values):
    a = b = 0
    for x, y in values:
        a += x
        b += y
    return a, b


def norm2(x):
    return x[0]**2+x[1]**2


def conj(x):
    return x[0], -x[1]


def phase(k):
    return [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]


def test_operation(rows, cols, sites, rng):
    """Treat all tags as outputs, also at sites carrying only inputs."""
    def sample():
        return rng.randrange(-8, 9), rng.randrange(-8, 9)
    a = [[sample() for _ in range(cols)] for _ in range(rows)]
    z = [sample() for _ in range(cols)]
    n = 2**sites
    tags = tuple(sum(bits) for bits in product(range(2), repeat=sites))
    for row in a:
        y = add_all(times(x, u) for x, u in zip(row, z))
        yc = add_all(times(conj(x), u) for x, u in zip(row, z))
        coded = [add_all(scale(u, 2*times(x, phase(p))[0])
                         for x, u in zip(row, z)) for p in tags]
        require(add_all(times(phase(-p), b) for p, b in zip(tags, coded)) == scale(y, n),
                "identity component via output tags")
        require(add_all(times(phase(p), b) for p, b in zip(tags, coded)) == scale(yc, n),
                "conjugate component via output tags")
        require(sum(map(norm2, coded)) == n*(norm2(y)+norm2(yc)), "unitary tag energy")


def test_two_values(a, b):
    # Recover the two positive exponential prices, including a double root.
    s, t = a+b, a*a+b*b
    r = isqrt(2*t-s*s)
    require(r*r == 2*t-s*s and sorted([s-r, s+r]) == sorted([2*a, 2*b]),
            "two trace evaluations")
    require((r == 0) == (a == b), "single complex extension test")


def test_split(m):
    # u=(1+sqrt(2))^m. Use the algebraic scalar u/floor(u) at the positive
    # embedding, and its conjugate at the other. The competing operator may
    # be larger by 3^m before suppression.
    a, b = 1, 0
    for _ in range(m):
        a, b = a+2*b, a+b
    require(abs(a*a-2*b*b) == 1, "norm of the unit")
    d = a+isqrt(2*b*b)
    require(d >= 1 and (d-a)**2 <= 2*b*b < (2*d-a)**2, "one to two at chosen place")
    # At the other place |a-b*sqrt(2)|=1/u. Thus 3^m/(d*u) <= 1.
    require(3**m <= d*d, "suppress the larger conjugate without an operator loss")


def test_tag_norm(sites, n):
    # Identity operator has n columns, each a basis vector. The coefficient
    # tensor has squared norm n, while the operator still has squared norm 1.
    # After tracing with all tags as outputs, half the 2^s tags have modulus 2.
    tags = [2*phase(sum(xs))[0] for xs in product((0, 1), repeat=sites)]
    spectral_sq = sum(x*x for x in tags)
    coeff_sq = sum(sum(x*x for x in tags) for _ in range(n))
    require(spectral_sq == 2**(sites+1) and coeff_sq == n*spectral_sq,
            "tag factor independent of matrix dimension")
    require(coeff_sq > spectral_sq, "negative coefficient-norm control")


def check_arch88(verbose=False, full=False):
    rng, counts = Random(88028), Counter()
    for sites in (range(1, 6) if full else (1, 3)):
        for rows, cols in (((1, 2), (2, 1), (2, 3), (4, 5), (7, 3)) if full else ((2, 3),)):
            for _ in range(20 if full else 3):
                test_operation(rows, cols, sites, rng)
                counts["tagged"] += 1
        for n in (range(2, 22) if full else (2, 9)):
            test_tag_norm(sites, n)
            counts["operator"] += 1
    for a, b in product(range(1, 33 if full else 5), repeat=2):
        test_two_values(a, b)
        counts["pair"] += 1
    for m in (range(1, 201) if full else (1, 2, 7, 33)):
        test_split(m)
        counts["split"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-ARCH-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 exact complex trace operators, unitary normalization, "
                            "two-value recovery and split real embeddings")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_arch88(True, parser.parse_args().all_pairs))
