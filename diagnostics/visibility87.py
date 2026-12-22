"""V87, inverse problems and costs of planar report positions.

Deterministic. Float comparisons use absolute tolerance 1e-9, or 1e-10
for small differences in bounded shapes. The parabola uses 96 decimal
digits and a 1e-82 tolerance for square roots. The submask transform
is checked by integer sums and by projection angles.
"""

from decimal import Decimal as D, localcontext
from itertools import combinations
from math import cos, dist, log, pi, sin, sqrt

if __package__:
    from .line87 import require
    from .planar87 import ORIGIN, bits, weights, width
    from .regions87 import contains, hull
else:
    from line87 import require
    from planar87 import ORIGIN, bits, weights, width
    from regions87 import contains, hull

TOL = 1e-9


def close(x, y, tag, tol=TOL):
    require(abs(x - y) <= tol, (tag, x, y))


def subsets(mask):
    universe = mask
    while True:
        yield mask
        if not mask:
            break
        mask = (mask - 1) & universe


def contrast(xs, a):
    return sum((1 if j.bit_count() % 2 == 0 else -1) * xs[j] for j in subsets(a))


def measure(ws, h):
    return [sum(v * h[a & c] for c, v in ws.items()) for a in range(len(h))]


def transform(full):
    n_checked = 0
    witnesses = 0
    # Each possible 0/1 weighting of all nonempty cuts for up to three reports.
    for n in range(1, 4):
        k = 1 << n
        h = [(a * a - 4 * a + 11) % 17 for a in range(k)]
        for w in range(1 << (k - 1)):
            ws = {c: 1 for c in range(1, k) if (w >> (c - 1)) & 1}
            y = measure(ws, h)
            for a in range(k):
                scale = sum(v for c, v in ws.items() if a & c == a)
                require(contrast(y, a) == scale * contrast(h, a), "integer contrast")
                g = list(h)
                g[a] += 1
                require((measure(ws, g) == y) == (scale == 0), "visible perturbation")
                n_checked += 1
    # Integrate projection gaps independently of the test based on the hull.
    pts = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1) if (x, y) != ORIGIN]
    for n in range(2, 6 if full else 5):
        k = 1 << n
        for js in combinations(pts, n):
            x = list(js)
            ws = weights(ORIGIN, x)
            h = [(a * a - 4 * a + 11) % 17 for a in range(k)]
            answer = measure(ws, h)
            for a in range(1, k):
                p = [x[i] for i in bits(a)]
                value = sum(price for c, price in ws.items() if a & c == a)
                close(value, width(p + [ORIGIN]) - width(p), ("gain", js, a))
                close(contrast(answer, a), value * contrast(h, a), ("contrast", js, a))
                invisible = contains(hull(p), ORIGIN)
                require(invisible == (abs(value) < TOL), "separation")
                if invisible:
                    # Parity on these sites, constants elsewhere. Joint entropy in bits.
                    first = [(a & b).bit_count() for b in range(k)]
                    second = [v - int(a & b == a) for b, v in enumerate(first)]
                    left, right = measure(ws, first), measure(ws, second)
                    require(max(abs(a - b) for a, b in zip(left, right)) <= TOL, "parity witness")
                    witnesses += 1
                n_checked += 1
            if n == 3:
                # The previously invisible sets are visible once the anchor moves away.
                distant = (12, 3)
                w2 = weights(distant, x)
                d = width([distant] + x) - 2 * width(x)
                require(d > 0, "unstable test")
                y = measure(w2, h)
                require(max(abs(z) for z in y) + TOL >= d * max(abs(v) for v in h), "stability")
                n_checked += 1
    return n_checked, witnesses


def parabola(full):
    cases = 0
    with localcontext() as ctx:
        ctx.prec = 96
        n = 15 if full else 10
        params = [D(1) / 2 / 8**i for i in range(n)]

        def chord(t, s):
            return abs(s - t) * (1 + (s + t) ** 2).sqrt()

        d = [D(0)] + params
        lengths = [[chord(t, s) for s in d] for t in d]
        prev = D(0)
        least = D(2)
        for mask in range(1, 1 << n):
            selected = [0] + [j + 1 for j in range(n) if (mask >> (n - 1 - j)) & 1]
            price = sum(lengths[selected[j - 1]][u] for j, u in enumerate(selected)) / 2
            diff = price - prev
            require(diff + D("1e-82") >= params[-1] ** 3 / 32, ("parabola", mask, diff))
            least = min(least, diff)
            prev = price
            cases += 1
        return cases, n, least


def circle(theta, r=1.0):
    return r * cos(theta), r * sin(theta)


def midpoint(x, y):
    return (x[0] + y[0]) / 2, (x[1] + y[1]) / 2


def check_subsets(base, extras, inc):
    n = len(extras)
    original = width(base)
    for mask in range(1 << n):
        sites = [extras[j] for j in bits(mask)]
        gain = width(base + sites) - original
        close(gain, sum(inc[j] for j in bits(mask)), ("additive width", mask), 1e-10)
    return 1 << n


def equal(full):
    cases = 0
    for n in range(2, 12 if full else 8):
        pts = [circle(i * 2 * pi / n) for i in range(n)]
        base = [midpoint(p, pts[i - 1]) for i, p in enumerate(pts)] if n >= 3 else [ORIGIN]
        d = width(base + [pts[0]]) - width(base)
        close(width(pts), n * d / (1 - cos(pi / n)), "regular optimum")
        cases += check_subsets(base, pts, [d] * n)
    return cases


def irregular(full):
    tested = 0
    ratios = []
    for n in range(3, 14 if full else 8):
        for k in range(1, 20 if full else 7):
            angles = [(i + 0.12 * sin(k * i)) * 2 * pi / n for i in range(n)]
            pts = [circle(t) for t in angles]
            # One known point per side at a nonuniform fraction.
            base = []
            for i, x in enumerate(pts):
                f = 0.5 + 0.24 * cos(1 + k * i)
                base.append(tuple(f * a + (1 - f) * b for a, b in zip(x, pts[i - 1])))
            gains = [width(base + [x]) - width(base) for x in pts]
            require(min(gains) > 0, "no report")
            total = width(pts)
            close(total, width(base) + sum(gains), "irregular additivity")
            angle_terms = 0
            for i, d in enumerate(gains):
                right = (angles[(i + 1) % n] - angles[i]) % (2 * pi)
                left = (angles[i] - angles[i - 1]) % (2 * pi)
                turn = (left + right) / 2
                edge = dist(base[i], pts[i]) + dist(pts[i], base[(i + 1) % n])
                require(2 * d <= edge * (1 - cos(turn / 2)) + TOL, "corner inequality")
                angle_terms += d / (1 - cos(turn / 2))
                tested += 1
            require(angle_terms <= total + TOL, "total angles")
            lower = 2 / pi**2 * sum(z ** (1 / 3) for z in gains) ** 3
            ratios.append(total / lower)
            require(total + TOL >= lower, "unequal lower bound")
    return tested, min(ratios)


def binary(full):
    n = 11 if full else 7
    # Angles total less than two radians. d_j = 2^{-j}/4096.
    base = [circle(0), circle(pi)]
    pts = []
    increments = []
    t = 0.0
    for j in range(1, n + 1):
        angle = 2 ** (-j / 3) / 2
        half = sin(angle / 2)
        d = 2 ** (-j) / 4096
        height = sqrt(d * (d + 2 * half))
        radius = cos(angle / 2) + height
        require(radius < 1, "overlap")
        pts.append(circle(t + angle / 2, radius))
        t += angle
        base.append(circle(t))
        increments.append(d)
    checked = check_subsets(base, pts, increments)
    original = width(base)
    for mask in range(checked):
        sites = [pts[j] for j in bits(mask)]
        scalar = width(base + sites) - original
        result = round(scalar * 4096 * 2**n)
        expected = sum(1 << (n - 1 - j) for j in bits(mask))
        require(result == expected, "scalar recovery")
    return checked


def coefficients(full):
    checks = 0
    for n in range(2, 20 if full else 8):
        # A shared-index price with n-2 small coefficients, width measured in natural units.
        for b in (0.25, 1.0, 2.0):
            for depth in (1, 4, 8, 16):
                cost = b * log(2 + (n - 2) * 2 ** (-depth / b))
                delta = cost - b * log(2)
                bound = b * log(1 + (n - 2) * 2 ** (-depth / b))
                require(-TOL <= delta <= bound + TOL, "nonzero attenuation")
                checks += 1
    # Two distinct subsets with the same width give the very same spectrum of a shared label.
    a = width([ORIGIN, (1, 0)])
    b = width([ORIGIN, (0, 1)])
    require(a == b, "collision")
    # Same radial direction causes a strict failure of separate addition.
    require(
        width([ORIGIN, (1, 0), (2, 0)]) < width([ORIGIN, (1, 0)]) + width([ORIGIN, (2, 0)]),
        "unsupported additivity",
    )
    return checks + 2


def check_visibility(verbose=False, exhaustive=False):
    tests, witnesses = transform(exhaustive)
    chords, n, gap = parabola(exhaustive)
    turns, ratio = irregular(exhaustive)
    counts = {
        "contrasts, visibility and stability": tests,
        "ordered subset widths": chords,
        "regular polygon subsets": equal(exhaustive),
        "irregular polygon corners": turns,
        "decoded binary masks": binary(exhaustive),
        "coefficient and collision controls": coefficients(exhaustive),
    }
    if verbose:
        for label, k in counts.items():
            print(f"{k:7}  {label}")
        print(f"parity witnesses {witnesses}, least observed ratio to lower bound {ratio:.7f}")
        print(f"minimum width gap for {n} sites {gap:.8E}")
    return dict(
        id="NUM-VISIBILITY-087",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V87 information recovery, subset widths and optimal equal costs",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-pairs", action="store_true", help="Enlarge geometry and relation ranges"
    )
    print(check_visibility(True, parser.parse_args().all_pairs))
