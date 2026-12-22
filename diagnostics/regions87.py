"""V87 finite intersections, least-width translations and two-report tests.

Rational intersections and exact areas are independent of the slope-jump
construction. Cut weights are computed again from angular integration in
planar87. Absolute tolerance 1e-9 only for Euclidean and entropy comparisons.
No random inputs or price oracle.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, product
from math import gcd, hypot, log, sqrt

if __package__:
    from .line87 import require
    from .planar87 import bits, weights
else:
    from line87 import require
    from planar87 import bits, weights

ZERO = (0, 0)
TOL = 1e-9


def near(a, b, tag):
    require(abs(a - b) <= TOL, (tag, a, b))


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def times(t, p):
    return t * p[0], t * p[1]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def hull(points):
    def chain(p):
        s = []
        for x in p:
            while len(s) > 1 and cross(minus(s[-1], s[-2]), minus(x, s[-1])) <= 0:
                s.pop()
            s.append(x)
        return s[:-1]

    p = sorted(set(points))
    if len(p) < 3:
        return p
    return chain(p) + chain(reversed(p))


def sides(p):
    for i, x in enumerate(p):
        yield p[i - 1], x


def contains(p, x):
    if len(p) == 1:
        return p[0] == x
    if len(p) == 2:
        a, b = p
        return cross(minus(x, a), minus(b, a)) == 0 and dot(minus(x, a), minus(x, b)) <= 0
    return all(cross(minus(b, a), minus(x, a)) >= 0 for a, b in sides(p))


def intersect(p, q):
    candidates = [x for x in p if contains(q, x)] + [x for x in q if contains(p, x)]
    for a, b in sides(p):
        r = minus(b, a)
        for c, d in sides(q):
            s = minus(d, c)
            denominator = cross(r, s)
            if denominator == 0:
                continue  # overlapping endpoints are already in candidates
            k = minus(c, a)
            t = Q(cross(k, s), denominator)
            u = Q(cross(k, r), denominator)
            if 0 <= t <= 1 and 0 <= u <= 1:
                candidates.append(plus(a, times(t, r)))
    require(candidates, "empty intersection")
    return hull(candidates)


def extended(z, x):
    return hull(z + [plus(v, x) for v in z])


def standard(xs):
    z = [ZERO]
    for x, y in combinations(xs, 2):
        z = extended(z, minus(x, y))
    return z


def polar_compare(a, b):
    def half(p):
        return p[1] < 0 or (p[1] == 0 and p[0] < 0)

    if half(a) != half(b):
        return 1 if half(a) else -1
    return -cross(a, b)


def least(xs):
    """Integer vectors whose clockwise normal has positive common projection."""
    longest = {}
    for p, q in combinations(xs, 2):
        e = minus(p, q)
        h = cross(p, e)
        if not h:
            continue
        if h < 0:
            e = times(-1, e)
        g = gcd(*e)
        key = (e[0] // g, e[1] // g)
        if key not in longest or gcd(*longest[key]) < g:
            longest[key] = e
    required = list(longest.values())
    if not required:
        return [ZERO], []
    closing = times(-1, tuple(map(sum, zip(*required))))
    edges = required + ([closing] if closing != ZERO else [])
    seq = [ZERO]
    for e in sorted(edges, key=cmp_to_key(polar_compare)):
        seq.append(plus(seq[-1], e))
    require(seq[-1] == ZERO, "open path")
    z = hull(seq)
    require(contains(z, ZERO) and len(z) <= len(required) + 1, "vertex bound")
    require(
        all(
            any(
                cross(d, e) == 0 and dot(e, d) >= dot(e, e)
                for a, b in sides(z)
                for d in [minus(b, a)]
            )
            for e in required
        ),
        "missing edge",
    )
    return z, edges


def length(x):
    return hypot(*x)


def skew(x):
    a, b = x
    return abs(a + 2 * b) + 2 * abs(b - a)


def width(p, norm=length):
    return sum(norm(minus(b, a)) for a, b in sides(p)) * Q(1, 2)


def support(p, g):
    return max(dot(v, g) for v in p)


def controls(xs, z):
    """After halving Z at least one pair must lose the required intersection."""
    if len(z) == 1:
        return 0
    half = [times(Q(1, 2), x) for x in z]
    for x, y in combinations(xs, 2):
        e = minus(x, y)
        n = (e[1], -e[0])
        if dot(n, x) < 0:
            n = times(-1, n)
        projected = dot(n, x)
        if projected <= 0:
            continue
        a, b = extended(half, x), extended(half, y)
        meet = intersect(a, b)
        # Test in a cone around that normal as well as right at the normal.
        for g in (n, plus(times(31, n), e), minus(times(31, n), e)):
            if support(meet, g) < min(support(a, g), support(b, g)):
                return 1
    raise AssertionError(("shrinking preserved every pair", xs, z))


def region_checks(xs, z, ws):
    n = len(xs)
    outer = [extended(z, x) for x in xs]
    layers = {1 << i: p for i, p in enumerate(outer)}
    probes = {(1, 0), (0, 1), (-1, 0), (0, -1)}
    for poly in outer:
        for a, b in sides(poly):
            e = minus(b, a)
            probes.add((e[1], -e[0]))
    for x, y in combinations(xs, 2):
        i, j = minus(x, y)
        probes.update({(j, -i), (-j, i)})
    for i, j in xs:
        probes.update({(j, -i), (-j, i)})
    for m in range(1, 1 << n):
        if m not in layers:
            k = m & -m
            layers[m] = intersect(layers[m - k], layers[k])
        p = layers[m]
        require(all(contains(p, v) for v in z), "lost base")
        for g in probes:
            expected = support(z, g) + min(max(0, dot(xs[j], g)) for j in bits(m))
            require(support(p, g) == expected, ("intersection", xs, z, m, g))
    # Compare scalar increments to integrated angle gaps on each cut.
    joint = 0
    norm_increments = {}
    for m, p in layers.items():
        supply = list(z)
        for i in range(n):
            if not (m >> i) & 1:
                supply.extend(layers[m | (1 << i)])
        q = hull(supply)
        require(all(contains(p, x) for x in q), "order")
        v = width(p) - width(q)
        near(v, ws.get(m, 0), ("cut", xs, m))
        norm_increments[m] = width(p, skew) - width(q, skew)
        require(norm_increments[m] >= 0, "negative gain")
        joint += v
    near(joint, width(hull([ZERO] + xs)), "all cuts")
    # Recover every width in a second norm using exact arithmetic.
    for mask in layers:
        actual = sum(v for c, v in norm_increments.items() if mask & c)
        h = hull([ZERO] + [xs[j] for j in bits(mask)])
        require(actual == width(h, skew), ("skew", xs, mask))
    return len(layers)


def configurations(exhaustive):
    basic = [(x, y) for x, y in product((-1, 0, 1), repeat=2) if (x, y) != ZERO]
    for n in range(2, 6 if exhaustive else 4):
        for xs in combinations(basic, n):
            yield list(xs)
    yield [(1, 0), (0, 2), (-2, 1), (3, -1)]
    yield [(1, 1), (4, 1), (-1, 1), (2, 2), (4, 2)]
    yield [(-1, 1), (1, 1), (-2, -1), (3, -1)]
    yield [(1, 0), (-2, 0), (3, 0), (2, 0)]
    if exhaustive:
        yield [(1, 0), (2, 0), (1, 1), (1, 2), (2, 1), (2, 2)]
        yield [(2, 1), (1, 2), (-2, -1), (-1, -2), (0, 2), (0, -2)]


def polygons(exhaustive):
    checks = cases = failed = savings = 0
    example = None
    for xs in configurations(exhaustive):
        z, edges = least(xs)
        fallback = standard(xs)
        near(2 * width(z), sum(length(x) for x in edges), "sharp Euclidean price")
        require(2 * width(z, skew) == sum(skew(x) for x in edges), "sharp skew price")
        require(
            width(z) <= width(fallback) + TOL and width(z, skew) <= width(fallback, skew),
            "naive shape smaller",
        )
        if width(z) + TOL < width(fallback):
            savings += 1
            if len(xs) == 3 and width(z) > 0 and example is None:
                example = xs, z, float(width(z)), float(width(fallback))
        ws = weights(ZERO, xs)
        for shape in [z, fallback]:
            checks += region_checks(xs, shape, ws)
        failed += controls(xs, z)
        cases += 1
    require(savings > 0 and example is not None, "no improvement")
    return cases, checks, failed, savings, example


def pair_tables(exhaustive):
    cases = 0
    sizes = (2, 3) if not exhaustive else (2, 3, 4)
    for n in sizes:
        edges = list(product(range(n), repeat=2))
        for mask in range(1, 1 << len(edges)):
            pairs = [edges[k] for k in bits(mask)]
            by_x, by_y = defaultdict(list), defaultdict(list)
            for x, y in pairs:
                by_x[x].append(y)
                by_y[y].append(x)
            if (
                len({len(v) for v in by_x.values()}) != 1
                or len({len(v) for v in by_y.values()}) != 1
            ):
                continue
            # The rank in each fibre really does recover the label at its receiver.
            for side in [0, 1]:
                part = by_x if side == 0 else by_y
                indices = {(edge[side], part[edge[side]].index(edge[1 - side])) for edge in pairs}
                require(
                    len(indices) == len(pairs) == len(part) * len(next(iter(part.values()))),
                    "nonuniform complement",
                )
            m = len(pairs)
            for a, b, c in [(1, 1, sqrt(2)), (1, 2, 1), (2, 3, 5), (3, 4, 5)]:
                w = (a + b + c) / 2
                upper = w * log(m) + (c + a - w) * log(len(by_x)) + (c + b - w) * log(len(by_y))
                lower = (
                    (c + w) * log(m)
                    - (c + a - w) * log(m // len(by_x))
                    - (c + b - w) * log(m // len(by_y))
                )
                near(upper, lower, "complement")
                alpha = (a + b - c) / 2
                target = (
                    (a - alpha) * log(len(by_x)) + (b - alpha) * log(len(by_y)) + alpha * log(m)
                )
                near(upper - c * log(m), target, "triangle")
            cases += 1
    return cases


def check_regions(verbose=False, exhaustive=False):
    cases, checks, failed, savings, example = polygons(exhaustive)
    counts = {
        "planar configurations": cases,
        "intersections and width differences": checks,
        "halved shape failures": failed,
        "balanced two-report supports": pair_tables(exhaustive),
    }
    if verbose:
        for label, n in counts.items():
            print(f"{n:7}  {label}")
        print(f"strict width improvement over pair segments in {savings} configurations")
        print("example, polygon, minimum and standard widths", example)
    return dict(
        id="NUM-REGIONS-087",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V87 finite overlaps, least-width translations and exact cuts",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-pairs", action="store_true", help="Enlarge geometry and relation ranges"
    )
    print(check_regions(True, parser.parse_args().all_pairs))
