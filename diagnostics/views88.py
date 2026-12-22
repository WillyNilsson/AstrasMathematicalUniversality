"""V88 sharp stability for several quadratic readings and explicit inversion."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt

if __package__:
    from .line87 import require
else:
    from line87 import require


# Rational projective points. Infinity is None.
def partner(i, x):
    if x is None:
        return i
    if x == i:
        return None
    return i+Q(1, x-i)


def image(i, x):
    if x is None or x == i:
        return None
    return x-i+Q(1, x-i)


def selected(centers, x):
    bad = [i for i in centers if x is not None and abs(x-i) <= 1]
    require(len(bad) <= 1, "disjoint disks")
    return set(centers)-{bad[0] if bad else centers[0]}


def norm(w):
    return sum(map(abs, w.values()), Q(0))


def plus(a, b, scale=1):
    return {i: w for i in set(a) | set(b)
            if (w := a.get(i, 0)+scale*b.get(i, 0))}


def pushed(centers, w, include_ram=False):
    out = defaultdict(Q)
    for i in centers:
        for x, v in w.items():
            out[i, image(i, x)] += Q(v, 2)
        if include_ram:
            out[i, 2] += Q(1, 2)
            out[i, -2] += Q(1, 2)
    return {i: v for i, v in out.items() if v}


def external_root(i, z):
    # For rational output reached from a rational exterior point,
    # invert by the discriminant without using the original root.
    if z is None:
        return True, None
    d = z*z-4
    if d <= 0:
        return False, None
    r = Q(isqrt(d.numerator), isqrt(d.denominator))
    if r*r != d:
        return False, None
    a = (z+r)/2
    b = (z-r)/2
    u = a if abs(a) > 1 else b
    x = i+u
    require(abs(u) > 1 and image(i, x) == z, "correct exterior root")
    return True, x


def initial(centers, t):
    w = defaultdict(Q)
    for (i, z), v in t.items():
        exterior, x = external_root(i, z)
        if exterior and i in selected(centers, x):
            w[x] += Q(2, len(centers)-1)*v
    return {i: v for i, v in w.items() if v}


def feedback(centers, old):
    w = defaultdict(Q)
    for y, v in old.items():
        for i in centers:
            if y is None or abs(y-i) >= 1:
                continue
            x = partner(i, y)
            if i in selected(centers, x):
                w[x] += Q(v, len(centers)-1)
    return {i: v for i, v in w.items() if v}


def iterate(centers, w, iters, tally):
    t = pushed(centers, w)
    v = initial(centers, t)
    b = len(centers)-1
    require(v == plus(w, feedback(centers, w)), "inverse identity")
    require((b-1)*norm(w) <= 2*norm(t) <= (b+1)*norm(w), "conditioning")
    tally["identity"] += 1
    if iters:
        beta = [Q(1+(2*i % 7), 3) for i in centers]
        weighted = sum(beta[centers.index(i)]*abs(value) for (i, _), value in t.items())
        require(sum(sorted(beta)[:-2])*norm(w) <= 2*weighted, "clipped weights")
        tally["weighted"] += 1
    else:
        return
    # A signed inconsistent perturbation supported on reachable coordinates.
    noise = {(centers[-1], image(centers[-1], Q(1, 3))): Q(1, 128),
             (centers[0], None): -Q(1, 256)}
    vn = initial(centers, plus(t, noise))
    step, noisy = {}, {}
    for n in range(1, iters+1):
        step = plus(v, feedback(centers, step), -1)
        noisy = plus(vn, feedback(centers, noisy), -1)
        require(b**n*norm(plus(step, w, -1)) <= norm(w), "geometric convergence")
        require((b-1)*norm(plus(step, noisy, -1)) <= 2*norm(noise), "bounded perturbation")
        tally["iteration"] += 1


def path(centers, n, tally):
    x, w = None, {}
    for _ in range(n):
        y = partner(centers[0], x)
        require(x != y and x not in w and y not in w, "fresh opposite atoms")
        w[x] = Q(1, n)
        w[y] = -Q(1, n)
        x = partner(centers[1], y)
    require(norm(w) == 2, "disjoint inputs")
    t = pushed(centers, w)
    nrm = [sum(abs(v) for (j, _), v in t.items() if j == i) for i in centers]
    require(nrm == [0, Q(1, n)]+[1]*(len(centers)-2), "sharp alternating chain")
    tally["chain"] += 1
    weights = [Q(3), Q(2)] + [Q(1, j) for j in range(1, len(centers)-1)]
    require(sum(a*b for a, b in zip(nrm, weights, strict=True))
            == sum(weights[2:]) + Q(2, n), "weighted obstruction")
    tally["weighted"] += 1


def check_views88(verbose=False, large=False):
    tally = Counter()
    grid = [None, *map(Q, range(-2, 10)), Q(1, 2), Q(5, 2), Q(13, 2)]
    sizes = [3, 4, 5, 7] if large else [3, 4]
    for k in sizes:
        cs = tuple(range(0, 3*k, 3))
        for x in grid:
            for i in cs:
                y = partner(i, x)
                require(partner(i, y) == x and image(i, x) == image(i, y), "two branches")
                require(all((image(i, x) == image(i, z)) == (z in (x, y))
                            for z in grid), "fiber on the grid")
                tally["fiber"] += 1
            require(all(z == x or any(image(i, z) != image(i, x) for i in cs)
                        for z in grid), "joint position")
            tally["position"] += 1
        for n in range(1, (97 if large else 21)):
            path(cs, n, tally)
        pts = [None, Q(0), Q(1), Q(1, 2), Q(2), Q(3), Q(6), Q(8, 3)]
        if not large:
            pts = pts[:4]+[Q(3)]
        for idx, signs in enumerate(product((-1, 0, 1), repeat=len(pts))):
            w = {z: Q(a, 8) for z, a in zip(pts, signs, strict=True) if a}
            iterate(cs, w, 10 if idx % 73 == 0 else (2 if not large else 0), tally)
            if idx % 73 == 0:
                u = {z: abs(v) for z, v in w.items()}
                out = pushed(cs, u, True)
                for i in cs:
                    mass = sum(v for (j, _), v in out.items() if j == i)
                    require(2*(mass-2) == norm(u)-2, "actual affine threshold")
                    tally["affine"] += 1
    # The reciprocal family [X^2 + aY^2 : XY] identifies zero with infinity.
    for a in range(1, 21):
        def reciprocal(x, y):
            return x*x+a*y*y, x*y
        for num, den in ((1, 0), (0, 1), (2, 3), (-3, 5)):
            p, q = reciprocal(num, den)
            r, s = reciprocal(a*den, num)
            require((p or q) and (r or s) and p*s == q*r, "reciprocal partner")
            tally["hidden"] += 1
    # The two roots of T^2-3T+1 over Q(sqrt(5)) are exchanged by
    # both involutions: (x-i)(y-i) = 1 - 3*i + i^2.
    for center in (0, 3):
        require(1-3*center+center**2 == 1, "conjugate pair exchanged")
        tally["conjugate"] += 1
    if verbose:
        print(tally)
    return dict(id="NUM-VIEWS-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 quadratic fibers, sharp path obstruction and "
                            "summable reconstruction with perturbations")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_views88(True, parser.parse_args().all_pairs))
