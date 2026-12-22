"""V88. Exact relay replacements, four directions and the five-direction obstruction."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import atan, cos, hypot, log, pi, sin, sqrt
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


ZERO, X, Y = (0, 0), (1, 0), (0, 1)


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def minus(a, b):
    return a[0]-b[0], a[1]-b[1]


def blend(s, a, t, b):
    return s*a[0]+t*b[0], s*a[1]+t*b[1]


def replacement(vertices):
    """Use report basis. Slice strict separating covectors at (t,1-t)."""
    lo, hi = Q(0), Q(1)
    for a in vertices:
        for tip in (X, Y):
            u, v = minus(tip, a)
            if u > v:
                lo = max(lo, Q(-v, u-v))
            elif u < v:
                hi = min(hi, Q(-v, u-v))
            elif u <= 0:
                hi = lo
    if lo < hi:
        w, k = min(lo, 1-lo), min(hi, 1-hi)
        return "cone", ((w*(hi-1)+k*(1-lo))/(hi-lo), (hi*w-lo*k)/(hi-lo))
    # The slice can contain the entire report segment inside the polygon.
    cuts = [p[0] for p in vertices if sum(p) == 1]
    for a, b in combinations(vertices, 2):
        if sum(a) != sum(b):
            t = Q(1-sum(b), sum(a)-sum(b))
        elif sum(a) == 1 and a[0] != b[0]:
            t = Q(-b[0], a[0]-b[0])
        else:
            continue
        z = blend(t, a, 1-t, b)
        if 0 <= t <= 1:
            cuts.append(z[0])
    require(cuts and min(cuts) <= 1 and max(cuts) >= 0, ("missing slice", vertices))
    x = max(0, min(cuts))
    return "intersect", (x, 1-x)


def critical(points):
    # All support orderings are fixed on each open sector between these rays.
    rays = {X, Y, (-1, 0), (0, -1)}
    for a, b in combinations(points, 2):
        i, j = minus(a, b)
        if i or j:
            rays.update([(j, -i), (-j, i)])
    return rays


def test_relays(extended):
    rng = Random(8801)
    counts = dict(cone=0, intersect=0)
    grid = list(product(range(-1, 3), repeat=2))
    grid.remove(ZERO)
    families = [a for n in range(4 if extended else 3) for a in combinations(grid, n)]
    families += [tuple((Q(rng.randrange(-7, 9), 4), Q(rng.randrange(-5, 9), 4))
                       for _ in range(rng.randint(1, 8))) for _ in range(500 if extended else 40)]
    for vertices in families:
        a = (ZERO,)+vertices
        kind, z = replacement(a)
        for g in critical(a+(X, Y, z)):
            target = max(0, min(g))
            before = max(dot(g, v) for v in a)
            after = max(0, dot(g, z))
            require(min(target, before) <= after <= max(target, before),
                    (kind, a, z, g, before, after, target))
            counts[kind] += 1
    require(all(counts.values()), counts)
    return counts


def norm(p):
    # Smooth, strictly convex and non-elliptic, including off-axis terms.
    x, y = p
    return (x**4 + y**4 + (x+y)**4/6 + hypot(x, y)**4/3)**0.25


def radial(t):
    x, y = cos(t), sin(t)
    v = norm((x, y))
    return x/v, y/v


def four_gaps(gaps, samples):
    t = gaps.index(max(gaps))+1
    delta, gamma, kappa, eps = gaps[t:]+gaps[:t]
    if delta > gamma+kappa:
        delta, gamma, kappa, eps = gamma, kappa, eps, delta
    require(delta <= gamma+kappa+1e-14 and gamma <= delta+eps+1e-14, gaps)
    denom = sin(delta+gamma)
    alpha, beta, lam, mu = (sin(t)/denom for t in (eps, kappa, gamma, delta))
    require(alpha*lam+mu*beta+1e-12 >= max(lam, mu), gaps)

    def swept(t):
        a = radial(t)
        left, right = t, t+pi
        for _ in range(51):
            m = (left+right)/2
            b = radial(m)
            c = blend(alpha, b, -beta, a)
            if norm(c) < 1:
                left = m
            else:
                right = m
        require(abs(norm(c)-1) < 1e-12, (gaps, t))
        return norm(blend(lam, a, mu, b))-1, m

    points = [swept(i*pi/samples) for i in range(samples+1)]
    require(all(x[1] < y[1] for x, y in zip(points, points[1:])), ("B order", gaps))
    lo, hi = min(points)[0], max(points)[0]
    require(lo < -1e-8 and hi > 1e-8, (lo, hi, gaps))
    return len(points)


def quartic():
    # Bound uses c=2W-a-b, and the five normalized readings in directions.md.
    s = Q(141422, 100000)
    require(s*s > 2 and (1+s/200)**4-1 < Q(1, 28), "five directions")
    require((1-Q(1, 7))/(1+Q(1, 7)) == Q(3, 4), "axis/diagonal")
    # Independent interpolation check. Coefficients in harmonic order 0,2c,2s,4c,4s.
    v = (0, pi/2, -pi/4, pi/4, atan(0.5))
    rows = [(1, cos(2*t), sin(2*t), cos(4*t), sin(4*t)) for t in v]
    for q in product((-1, 1), repeat=5):
        a, b, c, d = ((q[0]+q[1]+q[2]+q[3])/4, (q[0]-q[1])/2,
                      (q[3]-q[2])/2, (q[0]+q[1]-q[2]-q[3])/4)
        e = (q[4]-sum(x*y for x, y in zip(rows[-1], (a, b, c, d))))*25/24
        require(abs(e) <= 2.5+1e-12, ("mixed harmonic", e))
        for row, target in zip(rows, q):
            require(abs(sum(x*y for x, y in zip(row, (a, b, c, d, e)))-target) < 1e-12, q)
    return 34


def optimum():
    k, ell = log(2), log(3)
    s = sqrt(ell**2-k**2)
    t = (1-k/s)/sqrt(2)
    cost = ell+(k+s)/sqrt(2)
    check = lambda r: ell*(1+hypot(r-1/sqrt(2), 1/sqrt(2)))+r*k
    require(abs(cost-check(t)) < 2e-15, "closed form")
    require(cost < check(0.0934*sqrt(2)) < 2.191441929 < 2*ell, "strict improvement")
    for j in range(1001):
        require(check(j/500) >= cost-1e-14, j)
    return 1003


def check88(verbose=False, extended=False):
    counts = test_relays(extended)
    counts["quartic"] = quartic()
    counts["relay-minimum"] = optimum()
    grid = 16 if extended else 9
    scale = pi/grid
    counts["sweep"] = sum(four_gaps([i*scale, (j-i)*scale, (k-j)*scale, (grid-k)*scale],
                                    96 if extended else 40)
                          for i, j, k in combinations(range(1, grid), 3))
    if verbose:
        print(counts)
    return dict(
        id="NUM-RELAY-088",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V88 planar relay replacements, six pairs, four and five directions",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend both geometric sweeps")
    print(check88(True, parser.parse_args().all_pairs))
