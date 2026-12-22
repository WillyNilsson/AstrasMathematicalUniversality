"""V88, exact integer tests of two-sided rank and maximal minors."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def transpose(m):
    return tuple(zip(*m, strict=True))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def multiply(m, n):
    cols = transpose(n)
    return tuple(tuple(dot(row, col) for col in cols) for row in m)


@lru_cache(maxsize=16384)
def det(m):
    if not m:
        return 1
    return sum((-1)**j*x*det(tuple(r[:j]+r[j+1:] for r in m[1:]))
               for j, x in enumerate(m[0]) if x)


def maximal(m):
    for k in range(min(len(m), len(m[0])), -1, -1):
        terms = {}
        for i in combinations(range(len(m)), k):
            for j in combinations(range(len(m[0])), k):
                d = det(tuple(tuple(m[a][b] for b in j) for a in i))
                if d:
                    terms[i, j] = abs(d)
        if terms:
            return k, terms
    raise AssertionError("no maximal minors")


def images(m, lengths):
    return len({tuple(dot(row, u) for row in m)
                for u in product(*(range(d) for d in lengths))})


def count(m, lengths, other, tally):
    k, terms = maximal(m)
    content = gcd(*terms.values())
    ab = images(m, lengths)*images(transpose(m), other)
    volume = sum(d*prod(lengths[j] for j in J)*prod(other[i] for i in I)
                 for (I, J), d in terms.items())
    require(ab*content <= volume, (m, lengths, other, ab, volume, content))
    row_budget = max(sum(map(abs, row)) for row in m)
    require(sum(terms.values()) <= comb(len(m), k)*row_budget**k, "minor sum")
    if k < min(len(m), len(m[0])) and ab == prod(lengths)*prod(other):
        tally["injective deficient"] += 1
    if content > 1:
        tally["nonprimitive"] += 1
    tally["two boxes"] += 1


def random_matrix(rng, r, s):
    return tuple(tuple(rng.randint(-4, 4) for _ in range(s)) for _ in range(r))


def linear(rng, d, b, tally):
    # Powers of the radix distinguish digit rows below the radix.
    radix = 3*b+1
    U, D = tuple(radix**j for j in range(d)), tuple(int(2*j == d-1) for j in range(d))
    r, n = rng.randint(2, 4), rng.randint(1, 5)
    forms = [[[0]*d for _ in range(n)] for _ in range(r)]
    for row in forms:
        for _ in range(3):
            row[rng.randrange(n)][rng.randrange(d)] += rng.choice((-1, 1))
    u, dm = [tuple(tuple(dot(a, x) for a in row) for row in forms) for x in (U, D)]
    k, _ = maximal(u)
    t, _ = maximal(dm)
    require((b+1)**t <= (2*3*b*max(U)+1)**k, "one-sided count")
    tally["linear pencils"] += 1


def check_matrixread88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880076)
    for x in product(range(-2 if large else -1, 3 if large else 2), repeat=4):
        count((x[:2], x[2:]), (2, 3), (3, 2), tally)
    for _ in range(900 if large else 85):
        r, s = rng.randrange(2, 6), rng.randrange(2, 6)
        k = rng.randint(1, min(r, s))
        m = multiply(random_matrix(rng, r, k), random_matrix(rng, k, s))
        a = rng.randint(1, 12)
        m = tuple(tuple(a*x for x in row) for row in m)
        count(m, tuple(rng.randint(2, 4) for _ in range(s)),
              tuple(rng.randint(2, 4) for _ in range(r)), tally)
        linear(rng, rng.choice((3, 5, 7)), rng.randint(1, 20), tally)
    for d in range(2, 7 if large else 5):
        for B in range(2, 5):
            m = tuple(tuple(B**(d-1+i-j) for j in range(d)) for i in range(d))
            k, terms = maximal(m)
            require(k == 1 and gcd(*terms.values()) == 1, "geometric rank one")
            require(images(m, (B,)*d) == B**d == images(transpose(m), (B,)*d), "radix")
            require(B**(2*d-2) <= sum(terms.values()) < 4*B**(2*d-2), "leading order")
            tally["sharp family"] += 1
    require(all(tally[name] for name in ("injective deficient", "nonprimitive")), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-MATRIX-READ-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 rank comparison, two-sided integer box sizes, weighted "
                            "primitive minors and the limiting rank-one examples")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_matrixread88(True, parser.parse_args().large))
