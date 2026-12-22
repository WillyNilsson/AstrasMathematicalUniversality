"""V88, exact controls on trace increments and a single failing tensor."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def charge(x):
    # Exponentiate the log prices at width 1. This is the ratio of
    # the complete and missing-factor trace readings.
    p = prod(x)
    value = Fraction(len(x)*p, sum(p//v for v in x))
    require(value == len(x)/sum(Fraction(1, v) for v in x), "harmonic")
    return value


def evaluations(v, c, n):
    d = len(v)
    return [sum(c[i]*v[(j+i) % d]**n for i in range(d)) for j in range(d)]


def compare(f, g, tally):
    d = len(f)
    uniform = [all(g[(i+j) % d] <= f[i] for i in range(d)) for j in range(d)]
    if any(uniform):
        for k in (1, 3):
            c = list(range(1, d+1))
            require(charge(evaluations(g, c, k)) <= charge(evaluations(f, c, k)), (f, g, k))
            tally["ordered"] += 1
        return
    # One different coordinate can fail for each candidate. Equalize the
    # upper function on the summands, then overwhelm the finite overhead.
    r = min(max(Fraction(g[(i+j) % d], f[i]) for i in range(d)) for j in range(d))
    require(r > 1, (f, g))
    n = 1
    while r**n <= d*d:
        n += 1
    c = [(prod(f)//v)**n for v in f]
    a, b = evaluations(f, c, n), evaluations(g, c, n)
    require(a[0] == d*prod(f)**n and d*a[0] < min(b), "combine")
    require(charge(a) < charge(b), "trace gap")
    tally["combined failure"] += 1
    if all(min(g) <= x for x in f):
        tally["separate choices insufficient"] += 1


def check_fieldorder88(verbose=False, large=False):
    tally = Counter()
    for d in range(1, 4 if large else 3):
        for x in product((2, 3, 4, 5), repeat=2*d):
            compare(x[:d], x[d:], tally)
    rng = Random(880073)
    for d in range(3, 9 if large else 6):
        for _ in range(360 if large else 30):
            f = [rng.randint(2, 7) for _ in range(d)]
            g = [rng.randint(2, 7) for _ in range(d)]
            compare(f, g, tally)
    for i, j in product(range(41 if large else 10), repeat=2):
        a = (2**i*8**j, 8**i*2**j)
        b = (4**(i+j),)*2
        require(sum(b) <= sum(a) and prod(b) == prod(a), "invariant order")
        require(charge(b) <= charge(a)**2, "factor two")
        require((charge(b) > charge(a)) == (i != j), "strict gap")
        tally["swap example"] += 1
    require(all(tally[name] > 0 for name in
                ("ordered", "combined failure", "separate choices insufficient")), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-FIELD-ORDER-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 harmonic ratios of trace prices, cyclic shifts with one "
                            "combined test and a polynomial model of incompatible lifts")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_fieldorder88(True, parser.parse_args().large))
