"""V88 two binary summands, finite penalties and simultaneous calibration."""

from collections import Counter
from decimal import Decimal as D, ROUND_CEILING, localcontext
from fractions import Fraction as Q
from itertools import product
from math import isqrt

if __package__:
    from .line87 import require
else:
    from line87 import require


def primes(n):
    ps, k = [], 1
    while len(ps) < n:
        k += 1
        if all(k % p for p in ps if p <= isqrt(k)):
            ps.append(k)
    return ps


def compare(x, y, msg):
    require(x <= y+D("1e-45"), msg)


def gain(n, x, y, t):
    return 1+t*(x+y) <= 2*t+(x*y)**n


def single(n, p, a, H, x, t, count):
    b, h = 2*D(2).sqrt()*n, 2*D(2).ln()*n
    u, r, k = H+1, D(p).ln()*a, 1+2*n
    m = max(0, ((u+b*D(n).ln()-h)/r).to_integral_value(rounding=ROUND_CEILING))
    c = m*r
    compare(u+b*D(n).ln(), h+c, "ordinary prime coefficient")
    def S(q):
        return b*(2*(h/b).exp()+((q-c)/b).exp()).ln()
    penalty = t*h/5
    price = b*(((x-c)/b).exp()+(h/b).exp()+((h-penalty)/b).exp()).ln()
    compare(price, S(x-n*penalty), "two branches pay for n copies")
    z = H-x+n*penalty
    L = D("2.7")
    theta = k/(1+2*((h+c-H+L)/b).exp())
    compare(theta*min(z, L), k*(S(H)-price), "moving lower bound")
    compare(k*(S(H)-S(x)), H-x, "fixed upper bound")
    count["local"] += 4


def all_primes(n, ps, count):
    # T=diag(1,12), separation 1/2, lambda=1. The individual
    # evaluations use the forced matrix and normalized sum rules.
    H = D(2).ln()/2
    b, h, k = 2*D(2).sqrt()*n**3, 2*D(2).ln()*n**3, 1+2*n
    z, loss = D(0), D(0)
    for p in ps[:n]:
        r = D(p).ln()
        s = 2 if p == 2 else int(p == 3)
        x = (1+D(p)**(-2*s)).ln()/2
        loss += H-x
        c = max(0, ((D(n)+b*D(n).ln()-h)/r).to_integral_value(rounding=ROUND_CEILING))*r
        def S(v):
            return b*(2*(h/b).exp()+((v-c)/b).exp()).ln()
        z += k*(S(x)-S(0))
        count["prime"] += 1
    error = n*H-loss-z
    compare(0, error, "one-sided slope")
    compare(error, n*H*(n+D(ps[n-1]).ln())/b, "summable baseline error")
    count["aggregate"] += 2
    return z, loss


def check_binaryread88(verbose=False, large=False):
    tally = Counter()
    grid = range(9 if large else 4)
    for i, j, n, gap in product(grid, grid, range(1, 21 if large else 7), (0, 3)):
        require(gain(n, Q(i, 8), Q(j, 8), n+gap), "rational transfer")
        tally["gain"] += 1
    require(not gain(4, Q(9, 10), Q(9, 10), 1), "insufficient coefficient")
    tally["negative"] += 1
    with localcontext() as ctx:
        ctx.prec = 70
        for n, p, a, x, t in product((1, 2, 5, 23, 71) if large else (1, 2, 7),
                                      (2, 3, 101), (D(1), D("0.3")),
                                      (D(-1), D(0), D("1.2")), (0, 1, 5)):
            single(n, p, a, D("1.2"), x, t, tally)
        levels = (4, 8, 16, 32, 64, 128, 256) if large else (4, 8, 16, 32)
        ps = primes(2*max(levels))
        for n in levels:
            z, loss = all_primes(n, ps, tally)
            y, total = all_primes(2*n, ps, tally)
            compare(abs(loss-total), 0, "fixed prime support")
            compare(abs(y-2*z-total), D(1)/n, "two-scale intercept")
            tally["intercept"] += 2
        # A common choice with losses (1,0) or (0,1) has minimum one.
        # Independent choices would silently replace that minimum by zero.
        family = [(1, 0), (0, 1)]
        require(min(map(sum, family)) == 1 and sum(map(min, zip(*family))) == 0,
                "coupled choices")
        tally["coupled"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-BINARYREAD-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 binary summands, a failing coefficient, scale bounds "
                            "and simultaneous measurement on diag(1,12)")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_binaryread88(True, parser.parse_args().all_pairs))
