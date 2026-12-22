"""V88, exact controls for the crossed-wire and marked supply tests."""
from collections import Counter
from fractions import Fraction
from itertools import product

if __package__:
    from .line87 import require
else:
    from line87 import require


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def join(x, y):
    return tuple(max(a, b) for a, b in zip(x, y))


def rel(x, y):
    return x[1] <= y[1] and x[2] <= y[2]


def price(x):
    return max(x[1:])


def selection(m, L, tally):
    # First coordinate is H. Last two are the separate additive choices.
    S = [(h, i, j) for h in range(m+1) for i in range(h+1) for j in range(h+1)]
    for x in S:
        require(min(y[0] for y in S if rel(x, y)) == price(x), x)
        tally["supply minima"] += 1
        for y in S:
            z = join(x, y)
            require(price(z) == max(price(x), price(y)), (x, y))
            require(price(plus(x, y)) <= price(x)+price(y), (x, y))
            tally["pair tests"] += 1
            if price(x) == x[0]:
                # Intersect the maximizers at x before maximizing at y.
                wanted = max(y[i] for i in (1, 2) if x[i] == x[0])
                # Integer gaps and y[i] <= m suffice in this finite domain.
                charges = [price(plus(tuple(k*a for a in x), y))-k*x[0] for k in range(m+1)]
                require(charges == sorted(charges, reverse=True) and charges[-1] == wanted,
                        (x, y, charges))
                tally["marked minima"] += 1
    x, y, d, w = (1, 1, 0), (1, 0, 1), (1, 1, 1), (1, 0, 0)
    require(price(d) == d[0] and rel(w, (0, 0, 0)) and w[0] > 0, "upper rule")
    require(price(plus(x, y)) < price(x)+price(y), "two different maximizers")
    for a in range(1, L+1):
        for k in range(a+2):
            z = plus((k*a, k*a, k*(a-1)), (a, 0, a))
            require(price(z)-k*a == max(0, a-k), (a, k))
            tally["delayed loss"] += 1


def pad(a, j, c, tally, small):
    # Every residue r is tested. These artificial matrices test the
    # decomposition of the errors, not a cheap comparison of tensors.
    bits = a*j
    prec = (c*a+1)*j
    q = 1 << bits
    for r in range(a):
        if prec < c*(bits+r):
            require(j < c*(a-1), (a, j, c, r))
            tally["too early"] += 1
            continue
        n = bits+r
        t = 1 << r
        for idx in product(range(min(q*t, small)), repeat=4):
            high = [x//t for x in idx]
            low = [x % t for x in idx]
            x = int(high[0] == high[1] and high[2] == high[3])
            dummy = int(low[0] == low[1] and low[2] == low[3])
            target = int(idx[0] == idx[1] and idx[2] == idx[3])
            z = (sum(high) % 5)-2
            e = Fraction(1 if high[0] % 2 else -1, 1 << prec)
            approx = (x-z*(1 << prec)-e)*dummy
            high_error = z*(1 << (prec-c*n))*dummy
            low_error = e*dummy
            require(approx+(1 << (c*n))*high_error+low_error == target, (idx, n, c))
            require(abs(low_error)*(1 << (c*n)) <= 1, idx)
            require(max(abs(approx), approx.denominator) <= (1 << ((c*a+3)*n)), idx)
            if c == 6:
                require(abs(Fraction(target, 2)-approx/2-high_error*(1 << (c*n-1)))
                        * (1 << (6*n)) <= 1, "half crossing")
                tally["half crossing"] += 1
            tally["padded entries"] += 1


def check_lower88(verbose=False, large=False):
    tally = Counter()
    selection(8 if large else 4, 125 if large else 20, tally)
    for a in range(1, 6 if large else 4):
        for c in ((1, 2, 6, 9) if large else (1, 6)):
            for j in sorted({1, max(1, c*(a-1)), c*a+1}):
                pad(a, j, c, tally, 7 if large else 4)
    require(tally["too early"] > 0 and tally["half crossing"] > 0, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-LOWER-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 exact additive minorants, incompatible maxima, "
                            "delayed losses and power padding with both errors")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_lower88(True, parser.parse_args().large))
