"""V88, exact controls on short forms under field change and tensor products."""
from collections import Counter
from itertools import product

if __package__:
    from .line87 import require
else:
    from line87 import require


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def dot(h, v):
    return sum(a*b for a, b in zip(h, v, strict=True))


def read(h, v):
    return dot(h, [x for x, _ in v]), dot(h, [y for _, y in v])


def tile(m):
    return [(1, 0), (0, m), (-m*m, 0)]


def joined(m, k):
    return [times(x, (y, -z)) for x in tile(m) for y, z in tile(k)]


def equal_scales(m, tally):
    # The target is (1,1,0) in each slot. A mixed quadratic kills the two
    # cheap vectors together and gives 1 on the target, at every m.
    a = joined(m, m)
    h = (0, 0, 1, 0, 1, 0, 0, 0, 0)
    require(read(h, a) == (0, 0) and dot(h, (1, 1, 0, 1, 1, 0, 0, 0, 0)) == 1, m)
    tally["equal precision obstructions"] += 1
    for v in product(range(1-m, m), repeat=3):
        require((dot(v, (1, m, m*m)) == 0) == (not any(v)), (m, v))
        # Multiplication by i or -1 just permutes and negates coordinates.
        tally["single factor digits"] += 1


def staged(m, radius, tally):
    # The second scale is m^3. The nine complex entries occupy different
    # powers with unit coefficients. Tr(x), Tr(ix) are consecutive readings.
    a = joined(m, m**3)
    r = tuple(2*x for x, _ in a)
    s = tuple(-2*y for _, y in a)
    d = (1, 1, 0, 1, 1, 0, 0, 0, 0)
    base = 1+max(sum(abs(x) for x in t) for t in (r, s))*radius
    code = tuple(x+base*y for x, y in zip(r, s))
    h0 = (0, 1, 0, 0, 0, 0, 0, 0, 0)
    require(dot(h0, r) == 0 and dot(h0, d) == 1 and dot(h0, code) != 0, "plain trace")
    tally["lost by plain trace"] += 1
    for h in product(range(-radius, radius+1), repeat=9):
        x, y = dot(h, r), dot(h, s)
        require(abs(x) < base and abs(y) < base and dot(h, code) == x+base*y, h)
        require((dot(h, code) == 0) == (x == y == 0) == (not any(h)), h)
        tally["packed rows"] += 1


def prices(d, tally):
    for shift in range(d):
        for loss in (1, 3, 5):
            readings = [17-loss if (shift+i) % d == 0 else 17 for i in range(d)]
            require(sum(readings) == 17*d-loss, (d, shift))
            repeated = [17-loss if shift == 0 else 17]*d
            require((sum(repeated) < 17*d) == (shift == 0), "single conjugate")
            tally["price sums"] += 1


def check_ascent88(verbose=False, large=False):
    tally = Counter()
    for m in range(2, 20 if large else 8):
        equal_scales(m, tally)
    staged(2, 1, tally)
    if large:
        staged(3, 2, tally)
    for d in range(1, 30 if large else 9):
        prices(d, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-ASCENT-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 equal-precision obstruction, Gaussian conjugate products, "
                            "basis-weighted traces, packed short forms and common price loss")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_ascent88(True, parser.parse_args().large))
