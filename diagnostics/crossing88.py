"""V88 two-channel identity, small-form image expansion and a failed norm test."""

from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def epsilon(i, j):
    return j-i


def integer_crossing():
    # The 2 by 2 identity is the sum of rank-one terms in DIFFERENT cuts.
    count = 0
    for i, j, a, b in product(range(2), repeat=4):
        plus = epsilon(i, a)*epsilon(j, b)
        minus = int(i == b)*int(j == a)
        wires = int(i == j)*int(a == b)
        for modulus in (0, 2, 3, 4, 17):
            e = plus+minus-wires
            require((e if modulus == 0 else e % modulus) == 0, (i, j, a, b, modulus))
            count += 1
    # In log base two, the two full wires cost four at +/-e1,+/-e2.
    # Each rank-one network on its own costs at most 2 sqrt(2).
    require(4**2 > 2**2*2, "cannot discard the finite sum charge")
    return count+1


def fail_crossing():
    # N(x,y)^4=x^4+x^2 y^2+y^4, x=e1, y=e2, both centers 1/32 of a diagonal.
    h, a, b = Q(1, 32), Q(9691, 10000), Q(1862, 1000)
    require((1-h)**4+h*h*(1-h)**2+h**4 < a**4, "outer wires")
    require(12 < b**4, "center term")
    require(2*a+h*b < 2, "both branches fail")
    return 3


def kron(a, b):
    return [[x*y for x in u for y in v] for u in a for v in b]


def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(u, v)) for v in cols] for u in a]


def split(q):
    # Signed binary expansions using a single shared list of coefficients.
    bits = max(abs(x) for row in q for x in row).bit_length()
    return [(s*(1 << k), [[int(x*s > 0) * (abs(x) >> k & 1) for x in row] for row in q])
            for s in (-1, 1) for k in range(bits)]


def image_trials(extended):
    rng = Random(8803)
    count = 0
    for k in range(1, (4 if extended else 3)+1):
        for trial in range(12 if extended else 4):
            m = [[rng.randrange(-5, 6) for _ in range(2)] for _ in range(2)]
            if trial == 0:
                m = [[1, 1], [1, 0]]
            a = [[1]]
            for _ in range(k):
                a = kron(a, m)
            # Merge two active slots, then apply one binary test per output row.
            both = kron(a, a)
            t = [[rng.randrange(2) for _ in both] for _ in range(trial+1)]
            t[0] = [1]*len(both)
            q = matmul(t, both)
            if trial == 0:
                require(q[0][0] == 4**k, "composing binary matrices leaves the binary alphabet")
            pieces = split(q)
            require(len(pieces) <= 2*(8*k+1), "linear signed bit bound")
            for i, row in enumerate(q):
                for j, x in enumerate(row):
                    require(sum(c*p[i][j] for c, p in pieces) == x, ("recompose", k, i, j))
                    count += 1
            form = [rng.randrange(-7, 8) for _ in t]
            inputs = [rng.randrange(-5, 6) for _ in q[0]]

            def evaluate(z):
                return sum(w*sum(x*u for x, u in zip(row, inputs)) for w, row in zip(form, z))

            val = evaluate(q)
            for prime in (2, 3, 5, 11):
                for power in (1, 2, 3):
                    modulus = prime**power
                    if all(evaluate(p) % modulus == 0 for _, p in pieces):
                        require(val % modulus == 0, ("valuation", k, prime, power))
                    require((val-sum(c*evaluate(p) for c, p in pieces)) % modulus == 0,
                            ("form", k, prime, power))
                    count += 1
    return count


def midpoint():
    # The midpoint law also holds for a tilted form. Its residual has
    # nonzero slope when x is nonzero, so the curvature limit matters.
    def residual(x, y):
        return x*x + (x+y)**2 - y*y

    count = 0
    for x, y, t in product(range(-4, 5), repeat=3):
        require(residual(x, y)+residual(x, y+2*t) == 2*residual(x, y+t)
                and residual(x, y+t)-residual(x, y) == 2*x*t, (x, y, t))
        count += 1
    return count


def check_crossing88(verbose=False, extended=False):
    counts = dict(crossing=integer_crossing(), obstruction=fail_crossing(),
                  images=image_trials(extended), midpoint=midpoint())
    if verbose:
        print(counts)
    return dict(
        id="NUM-CROSSING-088",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V88 integer crossing, finite sum charge, image composition and a norm obstruction",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend through fourth powers")
    print(check_crossing88(True, parser.parse_args().all_pairs))
