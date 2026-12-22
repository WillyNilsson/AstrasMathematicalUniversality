"""V88, fixed-order diagonal certificates. All residues and errors are exact."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import floor
from random import Random

if __package__:
    from .line87 import det, multiply, require
else:
    from line87 import det, multiply, require


def packed(table, k, h, t):
    """Emit the two nontrivial local factors, one pair for each label."""
    d = k+h+1
    L = k+d
    ncols = len(table[0])
    for start in range(0, ncols, t):
        ix = range(start, min(start+t, ncols))
        a = [sum(Fraction(floor(row[y] * (1 << d)), 1 << (d+L*(y-start)))
                 for y in ix) for row in table]
        b = [1 << (L*(y-start)) if y in ix else 0 for y in range(ncols)]
        yield a, b


def residue(x, k):
    z = round(x/(1 << k))
    e = x-z*(1 << k)
    require(abs(e)*(1 << k) <= 1, (e, k))
    return z, e


def verify(M, k, h, t, tally):
    terms = list(packed(M, k, h, t))
    H = (2*k+h+1)*t
    require(len(terms) == (len(M[0])+t-1)//t, "width")
    for a, b in terms:
        for x in a+b:
            require(abs(x) <= 1 << H and (1 << H) % x.denominator == 0, (x, H))
            tally["local heights"] += 1
    R = []
    for i, row in enumerate(M):
        rr = []
        for j, target in enumerate(row):
            p = sum(a[i]*b[j] for a, b in terms)
            z, e = residue(target-p, k)
            require(abs(e)*(1 << (k+h)) <= 1, (k, h, t))
            tally["multiplier entries"] += 1
            if z and e:
                tally["both nonzero"] += 1
            rr.append(p)
        R.append(rr)
    return R, H, len(terms)


def kappa(n, c, k, t, tally):
    D = 1 << n
    b = (abs(c)-1).bit_length()
    h = b*n
    C = [[c**((i & j).bit_count()) for j in range(D)] for i in range(D)]
    M = [[Fraction(1, x) for x in row] for row in C]
    P, H, m = verify(M, k, h, t, tally)
    U, V, R = [], [], []
    for i in range(D):
        ui, vi, ri = [], [], []
        for j in range(D):
            z, _ = residue(1-C[i][j]*P[i][j], k)
            v = c**((i & ~j).bit_count())
            ui.append((-1)**((i ^ j).bit_count())*v)
            vi.append(v)
            ri.append(v*(1-(1 << k)*z))
            tally["coefficient entries"] += 1
        U.append(ui)
        V.append(vi)
        R.append(ri)
    g = (1-c)**n
    require(multiply(U, V) == [[g*int(i == j) for j in range(D)] for i in range(D)],
            "integer left inverse")
    if g % (1 << k):
        require(det(R) != 0, "singular cleared lift")
        require(2*k*D <= (2+n+2*h)*D+2*(k+n+4*H)*m, "diagonal cost")
        tally["cleared determinants"] += 1


def pair_value(i, j, x, y):
    # On a mismatch the two vertical bits must repeat the horizontal ones.
    mask = i ^ j
    return (1 << mask.bit_count()) if x ^ y == mask and not ((i ^ x) & mask) else 0


def pair(n, k, t, tally):
    D = 1 << n
    M = [[Fraction(i == j) for j in range(D)] for i in range(D)]
    P, H, m = verify(M, k, n, t, tally)
    for i, j, x, y in product(range(D), repeat=4):
        C = pair_value(i, j, x, y)
        if C:
            residue(int(i == j and x == y)-P[i][j]*C, k)
        else:
            require(i != j or x != y, "missing target")
        tally["pair entries"] += 1
    r = min(k-1, n)
    q = 1 << r
    R = []
    for i in range(q):
        row = []
        for j in range(q):
            a = (i ^ j).bit_count()
            z, _ = residue(int(i == j)-(1 << a)*P[i][j], k)
            row.append(int(i == j)-(1 << (k-a))*z)
        R.append(row)
    require(det(R) % 2, "pair determinant")
    require(2*k*q <= (2+r)*q+2*(k+r+4*H)*m, "pair cost")
    tally["pair determinants"] += 1


def check_volume88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880271)
    for n in range(1, 5 if large else 4):
        for k, t in product((n, n+1, 7*n), sorted({1, 2, 3, 1 << n})):
            for c in (-5, -1, 2, 3, 5, 9) if large else (-1, 3):
                kappa(n, c, k, t, tally)
            pair(n, k, t, tally)
    for _ in range(250 if large else 25):
        M = [[Fraction(rng.randrange(-17, 18), 17) for _ in range(8)] for _ in range(5)]
        verify(M, rng.randrange(1, 16), rng.randrange(8), rng.randrange(1, 12), tally)
    # Dropping the scalar hypothesis allows a singular integer lift.
    require(det([[1, 1], [1, 1]]) == 0 and (5-1) % 4 == 0, "mod 4 control")
    require(all(tally[name] for name in ("pair determinants", "cleared determinants",
                "both nonzero", "local heights", "multiplier entries")), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-VOLUME-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 dyadic digit packing, fixed-order diagonal "
                            "two-error tests, determinant and height budgets")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_volume88(True, parser.parse_args().large))
