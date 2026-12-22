"""V88 direct contractions and quadratic precision in the crossing square."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def arrays(p, rng):
    tile = {}
    for l, r, t, b in product(range(2), repeat=4):
        e = p*rng.randrange(-2, 3)
        tile[l, r, t, b] = (int(l == r and t == b)-e, e)
    return tile


def sweep(m, inputs, tile, cols=False):
    # Compose polynomial matrices, keeping the indices on the current boundary.
    data = {inputs: [1]}
    for h, w in product(range(m), repeat=2):
        i, j = (w, m+h) if cols else (h, m+w)
        new = {}
        for state, a in data.items():
            for r, b in product(range(2), repeat=2):
                out = list(state)
                out[i], out[j] = r, b
                u, e = tile[state[i], r, state[j], b]
                poly = new.setdefault(tuple(out), [0]*(len(a)+1))
                for k, v in enumerate(a):
                    poly[k] += v*u
                    poly[k+1] += v*e
        data = new
    return data


def direct(inputs, outputs, tile):
    # No polynomial recursion. Enumerate the four middle letters and
    # every subset of errors on the 2 by 2 square.
    l, s, t, z = inputs
    r, y, b, w = outputs
    result = [0]*5
    for i, j, k, v in product(range(2), repeat=4):
        a = tile[l, i, t, k]
        c = tile[i, r, z, v]
        d = tile[s, j, k, b]
        f = tile[j, y, v, w]
        for x1, x2, x3, x4 in product(range(2), repeat=4):
            result[x1+x2+x3+x4] += a[x1]*c[x2]*d[x3]*f[x4]
    return result


def test_grid(m, inputs, p, tile, tally):
    outputs = sweep(m, inputs, tile)
    require(outputs == sweep(m, inputs, tile, cols=True), "two sweep orders")
    require(len(outputs) == 2**(2*m), "outer alphabet")
    bound = 2**(2*m*(m-1))*max(abs(a)+abs(b) for a, b in tile.values())**(m*m)
    tally["sweeps"] += 1
    for out, poly in outputs.items():
        if m == 2:
            require(poly == direct(inputs, out, tile), "direct contraction")
            tally["enumerated"] += 1
        exact = int(out == inputs)
        require(len(poly) == m*m+1 and sum(poly) == exact, "full passage")
        require(sum(map(abs, poly)) <= bound, "coefficient bound")
        tally["entries"] += 1
        z = 0
        for j, a in enumerate(poly):
            z += a
            require(a % (p**j) == 0 and (exact-z) % (p**(j+1)) == 0,
                    "prefix must have the stated precision")
            tally["cuts"] += 1


def scalar(k, height, tally):
    # Measure lengths and loss in bits. The seed loss is hypothetical.
    m = 2**k
    cost = 0
    for h in range(1, 2*k+1):
        cost = 2*cost + 4*(2**((h+1)//2))*(h+1)
    final = 4*m*(2*k+1)
    require(cost == 52*m*m-(24*k+52)*m and cost+final <= 52*m*m,
            "all binary-tree fees including final sum")
    u = Q(height+13, 13)
    x = Q(2, 3)*(u*u-1)
    g = 1-1/u
    opt = Q(2, 3)*(u-1)**2
    theta, delta = Q(1, 12), x+Q(1, 2)
    L = 521
    require(0 < x < delta <= 4 and x*L+52 <= (1-theta)*delta*L,
            "fee assumption")
    r, j = g/m, int(theta*m*m)
    cells = ((4-delta)*r*L)*m*m+j*delta*r*L+r*(cost+final)
    connectors = m*L*(4*(1-g)+Q(2, 3)*r*r*(m*m-1)/(1-g))
    require(cells+connectors <= (4-opt)*m*L and theta*m*m < j+1,
            "simultaneous cost and precision")
    tally["fees"] += 1


def check_deep88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880255)
    for p in ((2, 3, 5, 7, 11) if large else (2, 3)):
        tile = arrays(p, rng)
        for x in product(range(2), repeat=4):
            test_grid(2, x, p, tile, tally)
        if large:
            for _ in range(6):
                test_grid(4, tuple(rng.randrange(2) for _ in range(8)), p, tile, tally)
        else:
            test_grid(4, (1, 0, 0, 1, 0, 0, 0, 1), p, tile, tally)
    for k in range(61 if large else 12):
        for h in range(1, 18):
            scalar(k, h, tally)
    # A nonzero leading error obstructs increasing the precision by one.
    d = {(l, r, t, b): ((1+3)*int(l == r and t == b), -3*int(l == r and t == b))
         for l, r, t, b in product(range(2), repeat=4)}
    x = (0, 1, 1, 0)
    poly = direct(x, x, d)
    require(poly[0] == 4**4 and (1-poly[0]) % 9 != 0, "sharp degree-zero cut")
    tally["negative"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-DEEP-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 exact crossing-square contraction, truncation, "
                            "coefficient heights and rational budget controls")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_deep88(True, parser.parse_args().all_pairs))
