"""V88 one-place comparisons, exact grid reversals and negative controls."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import exp, log

if __package__:
    from .ladder88 import local, stack
    from .line87 import require
    from .match88 import enlarge, gram, weights
    from .valued88 import valuations
else:
    from ladder88 import local, stack
    from line87 import require
    from match88 import enlarge, gram, weights
    from valued88 import valuations


def merge_row_leg(a):
    return [row[i:i+2] for row in a for i in (0, 2)]


def matrix(p, s, t, tally):
    # The additional row index is placed at the first matrix site.
    # Split the four columns into two binary legs, then merge coincident legs.
    g = stack([[1, 0, 0, p**s]], p**t)
    j = stack([[1, 0, 0, 0]], p**t)
    signal = local(p, valuations(merge_row_leg(g), p))
    reference = local(p, valuations(merge_row_leg(j), p))
    actual = local(p, [0, s])
    require(signal == local(p, [0, min(s, t)]) and reference == local(p, [0, t]),
            "stacked two-site prices")
    # lambda=1, b=1/2, u=(log 2)/2. The price is half the log.
    err = abs(log(signal/reference)-log(actual))/2
    require(err <= exp((log(2)/2-t*log(p))*2)/2+1e-14, "uniform bound")
    tally["matrix"] += 1
    for r in (1, 3, 10, 23):
        for m in (0, 1, 2):
            expected = signal**r >= p**(2*m)*reference**r
            for i in (0, 1, r):
                z = local(p, [0, 1, 1, 2])**i
                require((signal**r*z >= p**(2*m)*reference**r*z) == expected,
                        "common matrix multiplier")
                tally["stable"] += 1
    if t <= 2 and p <= 5:
        for m in (0, 1):
            # Both contain D times the full identity. Match at the extra
            # index before merging, so each actual Gram matrix has size 4.
            D = p**(m+t)
            a, b = weights(D), tuple(D*x for x in weights(1))
            x = enlarge([p**m], g)
            X, Y = enlarge(a, x)+enlarge(b, j), enlarge(b, x)+enlarge(a, j)
            require(gram(X) == gram(Y), "real data")
            require(local(p, valuations(merge_row_leg(X), p)) == signal/p**(2*m)
                    and local(p, valuations(merge_row_leg(Y), p)) == reference, "target prime")
            for q in (2, 3, 5, 7):
                if p != q:
                    require(valuations(merge_row_leg(X), q) == valuations(merge_row_leg(Y), q) == [0, 0],
                            "other prime")
            tally["isolate"] += 1


def model(a, b, d, tally):
    # Free commutative monoid only. Two distinct additive evaluations.
    # Work with exact positive rationals in units of log 2, and take a
    # maximum of the two evaluations, never the product of two maxima.
    s, z = (2**a, 1), (1, 2**b)
    delta = min(a, b)
    r = 2//delta+1+d
    m = r*(a-delta)+r*delta//4+1
    require(r*(4*(a-delta)+delta) < 4*m < r*(4*a-delta), "strict grid")
    noise = Fraction(1, 2**(4+d))
    def passes(i, values, rate=m):
        lhs = max((x+noise)**r*u**i for x, u in zip(s, values, strict=True))
        rhs = 2**rate*(1+noise)**r*max(values)**i
        return lhs >= rhs
    path = [passes(i, z) for i in range(r+1)]
    require(path[0] and not path[-1] and any(x and not y for x, y in zip(path, path[1:])),
            "one-step reversal")
    for k in (0, 2):
        require(len({passes(i, (2**k, 2**k)) for i in range(r+1)}) == 1, "equal wire values")
    for h in range(13):
        require(2*max((12-h)*a, h*b) >= 12*delta, "law loses half the gap")
    tally["model"] += 1


def check_gate88(verbose=False, large=False):
    tally = Counter()
    for p, s, t in product((2, 3, 5, 7), range(9 if large else 4), range(10 if large else 4)):
        matrix(p, s, t, tally)
    for a, b, d in product(range(1, 10 if large else 5), range(1, 9 if large else 5),
                           range(9 if large else 4)):
        model(a, b, d, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-GATE-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 matched single-prime orders and common matrix factors, "
                            "plus reversals for a synthetic maximum of additive functions")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_gate88(True, parser.parse_args().all_pairs))
