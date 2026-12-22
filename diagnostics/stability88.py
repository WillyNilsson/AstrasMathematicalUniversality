"""V88, tangent weights, joint choices, thresholds and matrix controls."""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def weights(t, tally):
    # A two-site expression with rank at radius infinity and
    # positive rational local exponential values at a finite radius.
    if isinstance(t, int):
        return 1, Q(1, 2**t), Q(t)
    op, a, b = t
    m, x, u = weights(a, tally)
    n, y, v = weights(b, tally)
    if op == "*":
        z = m*n, x*y, u+v
    else:
        z = m+n, x+y, (m*u+n*v)/(m+n)
        tally["strict joins"] += int(x/m != y/n)
    r, p, d = z
    # log2(r/p) <= d. Clear fractional exponents exactly.
    require((r/p)**d.denominator <= 2**d.numerator, "tangent")
    tally["tree nodes"] += 1
    return z


def tree(rng, n):
    if n == 1:
        return rng.randrange(8)
    i = rng.randrange(1, n)
    return rng.choice(["*", "+"]), tree(rng, i), tree(rng, n-i)


def gates(tally, k):
    for x, y, p, a, c in product(range(k), range(k), range(-1, k), range(k), range(4)):
        if p > x or p > max(y, max(x, y)+c-a)+c:
            continue
        d = x-p
        require(x <= y+d+c or a <= d+2*c, "two caps")
        tally["caps"] += 1
        tally["tight boundaries"] += int(x > y+d+c and a == d+2*c)


def rounding(tally, k):
    for i, j in product(range(k), repeat=2):
        a = (Q(i, 7), Q(j, 13))
        for r in range(1, k):
            m = tuple(-((-r*z)//1) for z in a)
            # Either sample can be used, neither works for both leaves.
            p = (1, -1) if m[0] <= m[1] else (-1, 1)
            require(sum(x*y for x, y in zip(m, p, strict=True)) <= 0, "chosen product")
            require(sum(x*y for x, y in zip(a, p, strict=True)) <= Q(2, r), "rounding")
            tally["rounded pairs"] += 1
    require(all(max(p) > 0 for p in ((1, -1), (-1, 1))), "joint choice")


def diagonals(tally, k):
    # For rank N and N-1 non-unit entries, the precise limiting
    # budget is (1-1/N) times the depth, and the loss is log N.
    with localcontext() as ctx:
        ctx.prec = 55
        tol = D("1e-45")
        for n in range(2, k+2):
            for m in (1, n, 2*n+1):
                N, b = D(n), D(m)*D(2).ln()
                charge = (N-1)/N*b
                require(abs((b-charge)*N-b) <= tol, "endpoint")
                prev = D(0)
                for r in [D(1), D(5), D(50), D(500), D(5000)]:
                    value = r*(N.ln()-(1+(N-1)*(-b/r).exp()).ln())
                    require(prev-tol <= value <= charge+tol, "radial defect")
                    prev = value
                    tally["diagonal values"] += 1


def check_stability88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880078)
    for _ in range(450 if large else 45):
        weights(tree(rng, rng.randint(2, 9)), tally)
    gates(tally, 18 if large else 7)
    rounding(tally, 18 if large else 6)
    diagonals(tally, 50 if large else 6)
    require(min(tally["strict joins"], tally["tight boundaries"]) > 0, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-STABILITY-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 direct sum weights, precision dichotomy, adaptive selection "
                            "from product bounds and diagonal height thresholds")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_stability88(True, parser.parse_args().large))
