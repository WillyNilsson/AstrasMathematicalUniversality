"""V88, exact simultaneous signed controls over Q(i,sqrt(2))."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def norm(z):
    # z = a+b sqrt(2)+i(c+d sqrt(2)), return X,Y with |z|^2=X+Y sqrt(2).
    a, b, c, d = z
    return a*a+2*b*b+c*c+2*d*d, 2*(a*b+c*d)


def linear(coeff, xs):
    return tuple(sum(u*z for u, z in zip(coeff, row)) for row in zip(*xs))


def signed(n, m):
    # The n independent bit strings have length m. Include survival to the end.
    for cut in product(range(m+1), repeat=n):
        rows = [tuple(-1 if k < r else 1 if k == r else 0 for r in cut)
                for k in range(m+1)]
        weight = F(1)
        for r in cut:
            weight /= 2**min(r+1, m)
        yield weight, rows


def both(x, d):
    # The two complex embeddings up to conjugation.
    a, b = x
    c, e = d
    require(c > 0 and c*c > 2*e*e, "nonzero in both embeddings")
    return F(2*(a*c-2*b*e), c*c-2*e*e)


def check_stack(n, m, patterns, rng):
    xs = [[(rng.randrange(1, 8), *(rng.randint(-5, 5) for _ in range(3)))
           for _ in range(n)] for _ in range(patterns)]
    norms = [linear([1]*n, [norm(z) for z in col]) for col in xs]
    first = [linear([1]*n, col) for col in xs]
    total, mass, best = F(0), F(0), F(100*patterns)
    for weight, rows in signed(n, m):
        mass += weight
        score = 0
        for col, d, goal in zip(xs, norms, first):
            outputs = [linear(row, col) for row in rows]
            require(linear([2**j for j in range(m+1)], outputs) == goal,
                    "simultaneous field recovery")
            score += sum(both(norm(v), d) for v in outputs)
        total += weight*score
        best = min(best, score)
    require(mass == 1 and best <= total <= 4*patterns, "one joint choice")
    # Independent trace calculation of the exact quadratic-form expectation.
    diag, off = 2-F(1, 2**m), F(1, 4**m)
    expected = 2*patterns*(diag-off)+off*sum(both(norm(z), d) for z, d in zip(first, norms))
    require(total == expected, "cross terms in both conjugates")


def incompatible(b):
    # Distinct preferred relative signs for (1+b*sqrt(2), 1).
    x = (1, b, 0, 0)
    y = (1, 0, 0, 0)
    a, c = norm(linear((1, 1), (x, y)))
    u, v = norm(linear((1, -1), (x, y)))
    require(a-u > 0 and c-v > 0 and (a-u)**2 < 2*(c-v)**2,
            "opposite comparisons in the conjugate embeddings")


def check_conjugates88(verbose=False, full=False):
    rng, counts = Random(88027), Counter()
    for n, m in ([(2, 1), (2, 2), (3, 2), (4, 2)] if full else [(2, 1), (3, 2)]):
        for pats in ((1, 2, 4) if full else (2,)):
            for _ in range(30 if full else 3):
                check_stack(n, m, pats, rng)
                counts["stack"] += 1
    for b in range(1, 101 if full else 4):
        incompatible(b)
        counts["opposite"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-CONJUGATES-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 one signed choice on both complex embedding pairs, "
                            "exact quadratic expectation and incompatible individual optima")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_conjugates88(True, parser.parse_args().all_pairs))
