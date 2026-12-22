"""V88, arithmetic losses of expressions and integer multiplicities."""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import ceil
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def tree(rng, items):
    if len(items) == 1:
        return items[0]
    k = rng.randrange(1, len(items))
    return rng.choice(["*", "+"]), tree(rng, items[:k]), tree(rng, items[k:])


def dual(t, ranks, losses):
    if isinstance(t, int):
        return ranks[t], Q(losses[t])
    op, a, b = t
    m, x = dual(a, ranks, losses)
    n, y = dual(b, ranks, losses)
    if op == "*":
        return m*n, x+y
    return m+n, (m*x+n*y)/(m+n)


def runs(t, ranks):
    # Expand a two-site direct sum into paths, one per output rank.
    if isinstance(t, int):
        return [(t,)]*ranks[t]
    op, a, b = t
    l, r = runs(a, ranks), runs(b, ranks)
    return l+r if op == "+" else [x+y for x, y in product(l, r)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def sample(rng, tally):
    m = rng.randint(2, 4)
    t = tree(rng, list(range(m))+[rng.randrange(m) for _ in range(rng.randrange(3))])
    ranks = tuple(rng.randint(1, 4) for _ in range(m))
    paths = runs(t, ranks)
    a = tuple(Q(sum(u.count(i) for u in paths), len(paths)) for i in range(m))
    choices = [tuple(rng.randrange(7) for _ in range(m)) for _ in range(rng.randint(1, 5))]
    for u in choices:
        require(dual(t, ranks, u) == (len(paths), dot(a, u)), "chain rule")
        tally["chain rule"] += 1
    best = min(dot(a, u) for u in choices)
    leaf = tuple(map(min, zip(*choices, strict=True)))
    require((best == dot(a, leaf)) == (leaf in choices), "common minimizer")
    tally["joint optimum" if leaf in choices else "strict gap"] += 1
    correction = sum(1/x for x in a)
    for n in (1, 2, 7, 103, 8192):
        nums = tuple(ceil(n*x) for x in a)
        probe = min(dot(nums, u) for u in choices)
        require(n*best <= probe <= (n+correction)*best, "product approximation")
        for u in choices:
            if dot(a, u) == best:
                require(dot(nums, u) <= (n+correction)*best, "one choice")
        tally["products"] += 1


def slopes(tally, k):
    # Unbounded leaf defect sqrt(r) tests the need for positive weights.
    with localcontext() as ctx:
        ctx.prec = 60
        tol = D("1e-40")
        for i in range(1, k):
            for j in range(1, k):
                a = D(i)/(i+j)
                prev, last = D(0), D(0)
                for n in (1, 4, 49, 2500, 10**8):
                    r = D(n)
                    finite = -r*(a*(-2/r).exp()+(1-a)*(-5/r).exp()).ln()
                    inf = -r*(a*(-1/r.sqrt()).exp()+1-a).ln()
                    require(prev-tol <= finite <= a*2+(1-a)*5+tol, "finite defect")
                    require(last-tol <= inf and inf+tol >= a*r.sqrt()/2, "infinite defect")
                    prev, last = finite, inf
                    tally["radii"] += 1
                require(abs(prev-(a*2+(1-a)*5)) < D("2e-8"), "late radius")
    for p in (2, 3, 5, 7, 11):
        for t in range(1, k+1):
            x = Q(1, p**t)
            u, v = (0, 1, 3), (0, 2, 2)
            require(sum(u) == sum(v) and u.count(0) == v.count(0), "invariants")
            delta = sum(x**i for i in u)-sum(x**i for i in v)
            require(delta == x*(1-x)**2 > 0, "positive scale")
            tally["matrix pairs"] += 1


def check_frequency88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880079)
    for _ in range(1800 if large else 131):
        sample(rng, tally)
    slopes(tally, 18 if large else 5)
    require(min(tally["joint optimum"], tally["strict gap"]) > 0, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-FREQUENCY-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 arithmetic expression frequencies, product rounding, joint "
                            "optimization, unbounded defects and finite-rate controls")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_frequency88(True, parser.parse_args().large))
