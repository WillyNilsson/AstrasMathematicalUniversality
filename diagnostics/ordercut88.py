"""V88 rank-two calibration and order tests for restricted prime measurements."""

from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import product

if __package__:
    from .line87 import require
else:
    from line87 import require


def below(a, b, why):
    require(a <= b + D("1e-50"), why)


def loss(g, a):
    return g*(D(2)/(1+(-a/g).exp())).ln()


def power(n, p):
    # No real-valued logarithms in this integer choice.
    target = n**n
    left, right = 0, target.bit_length()
    while left < right:
        m = (left+right)//2
        if p**m >= target:
            right = m
        else:
            left = m+1
    require(p**left >= target and (not left or p**(left-1) < target), "power")
    return left


def branches(b, h, u, c, x, y, z):
    return b*(((u-x-c)/b).exp()+((h-y)/b).exp()+((h-z)/b).exp()).ln()


def rows(n, rate, tally, large):
    # Place I at 0 and the far legs at distances 1/2 and 1.
    # G_n(diag(1,p^e)) has the same local column orders as diag(1,p^min(n,e)).
    u = D("1.5")*D(2).ln()
    b, h = 2*D(2).sqrt()*n, 2*D(2).ln()*n
    target = rate*n*D(n).ln()
    k = 1+2*((h+target-u)/b).exp()
    value = D(0)
    full = D(0)
    for p, g, e in ((2, D("0.5"), 3), (3, D(1), 7)):
        a = rate*D(p).ln()
        c = power(n, p)*a
        below(target, c, "integer target")
        below(c, target+a, "integer ceiling")
        x = loss(g, min(n, e)*a)
        full += loss(g, e*a)
        base = branches(b, h, u, c, 0, 0, 0)
        z = k*(base-branches(b, h, u, c, x, 0, 0))
        below((-(a+u)/b).exp()*x, z, "lower bound on the chosen loss")
        below(z, x, "one-sided cut")
        value += z
        tally["place"] += 4
        for i, j in product(range(5 if large else 3), repeat=2):
            l1, l2 = h*i/4, h*j/4
            charge = k*(base-branches(b, h, u, c, x, l1, l2))
            below((-(a+u)/b).exp()*x+k*(l1+l2)/6, charge, "selected fee")
            other = k*(branches(b, h, u, 0, 0, 0, 0)-branches(b, h, u, 0, x, l1, l2))
            below(k*(l1+l2)/6, other, "unselected fee")
            tally["penalties"] += 2
    below(value, full, "sum over two primes")
    tally["joint"] += 1
    if n >= 64 and rate == 2*D(2).sqrt():
        for factor in (D("0.9"), D("1.1")):
            t = factor*full
            g = (t/(D(2).ln()*k)*10**18).to_integral_value()/10**18
            threshold = k*loss(g, rate*D(2).ln())
            require((value <= threshold) == (factor > 1), "opposite order controls")
            require(abs(threshold-value) > D("0.05")*full, "resolved margin")
            tally["orders"] += 2


def check_ordercut88(verbose=False, large=False):
    tally = Counter()
    with localcontext() as ctx:
        ctx.prec = 80
        phi = (1+D(5).sqrt())/2
        rates = (D("0.1"), D(1), 2*D(2).sqrt(), D(5))
        for p, rate, i in product((2, 3, 17), rates, range(-12, 13)):
            a = rate*D(p).ln()
            g = a/phi.ln()*(1+D(i)/100)
            diff = loss(g, 3*a)-a
            require((abs(diff) < D("1e-55") if i == 0 else
                     diff*i > D("1e-6")), "golden-ratio direction")
            tally["rate"] += 1
        for rate in rates:
            for n in ((1, 2, 4, 8, 16, 32, 64, 128, 256) if large else (1, 4, 8, 64)):
                rows(n, rate, tally, large)
        # Equality under each fixed rule can still reverse two optimized scores.
        x, y, shift = (1, 0), (0, 2), (3, 0)
        require(max(x) < max(y) and max(map(sum, zip(x, shift))) >
                max(map(sum, zip(y, shift))), "changing optimizer")
        tally["reversal"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-ORDERCUT-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 rank-two cutoff, selected and unselected wire penalties, "
                            "two simultaneous Smith inputs and reversal under optimization")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_ordercut88(True, parser.parse_args().all_pairs))
