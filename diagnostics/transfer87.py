"""V87, tests of geometric calibrations, projection bounds and reversible tables.

The norm used to stress calibration is |x| + 2|y|. This checks an
anisotropic norm identity, without assuming existence of a homogeneous
geodesic functional with exactly that norm. No oracle for arbitrary
tensor prices is used. Absolute tolerance 1e-8 for geometric quantities.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import acos, asin, atan2, cos, dist, hypot, log, pi, sin, sqrt

if __package__:
    from .line87 import require
    from .planar87 import ORIGIN, bits, weights, width
else:
    from line87 import require
    from planar87 import ORIGIN, bits, weights, width


TOL = 1e-8


def close(x, y, tag):
    require(abs(x - y) <= TOL, (tag, x, y))


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def scale(t, a):
    return a[0] * t, a[1] * t


def rot(theta, p):
    a, b = p
    return a * cos(theta) - b * sin(theta), a * sin(theta) + b * cos(theta)


def nu(p):
    return abs(p[0]) + 2 * abs(p[1])


def hull(pts):
    def chain(seq):
        xs = []
        for p in seq:
            while len(xs) >= 2:
                u, v = minus(xs[-1], xs[-2]), minus(p, xs[-1])
                if u[0] * v[1] - u[1] * v[0] > 1e-12:
                    break
                xs.pop()
            xs.append(p)
        return xs[:-1]

    pts = sorted(set(pts))
    return pts if len(pts) <= 1 else chain(pts) + chain(reversed(pts))


def box(pts):
    x, y = zip(*pts)
    return max(x) - min(x) + 2 * (max(y) - min(y))


def box_cuts(pts):
    """Four directions for a weighted sum of absolute coordinate values."""
    ws = defaultdict(float)
    for j in (0, 1):
        for sign in (-1, 1):
            values = [sign * p[j] for p in pts]
            last = 0.0
            for z in sorted({v for v in values if v > 0}):
                cut = sum(1 << i for i, v in enumerate(values) if v >= z)
                ws[cut] += (j + 1) * (z - last)
                last = z
    return ws


def nodes(vectors):
    """Break at all sign changes. A symmetric pair integrates 1, sin and cos."""
    ends = {0.0, 2 * pi}
    for x, y in vectors:
        start = atan2(-y, x) % (pi / 2)
        ends.update(start + k * pi / 2 for k in range(4))
    ends = sorted(ends)
    for a, b in zip(ends, ends[1:]):
        if b - a < 1e-12:
            continue
        mid = (a + b) / 2
        half = (b - a) / 2
        d = acos(min(1.0, sin(half) / half))
        for theta in (mid - d, mid + d):
            yield theta, half / (2 * pi)


def dependence(rows):
    """One real dependence between more columns than rows."""
    n = len(rows[0])
    cols = []
    for c in range(n):
        k = len(cols)
        if k == len(rows):
            break
        z = max(range(k, len(rows)), key=lambda i: abs(rows[i][c]))
        if abs(rows[z][c]) < 1e-11:
            continue
        rows[z], rows[k] = rows[k], rows[z]
        rows[k] = [v / rows[k][c] for v in rows[k]]
        for j in range(len(rows)):
            if j != k:
                rows[j] = [x - rows[j][c] * y for x, y in zip(rows[j], rows[k])]
        cols.append(c)
    free = next(i for i in range(n) if i not in cols)
    answer = [0.0] * n
    answer[free] = 1.0
    for i, c in enumerate(cols):
        answer[c] = -rows[i][free]
    return answer


def calibration(pts):
    """Reduce the positive quadrature to at most (number of pairs + 1) rotations."""
    pair = [minus(a, b) for a, b in combinations([ORIGIN] + pts, 2)]
    coeff = list(nodes(pair))
    start = len(coeff)
    while len(coeff) > len(pair) + 1:
        part = coeff[: len(pair) + 2]
        mat = [[1.0] * len(part)] + [[nu(rot(t, v)) for t, _ in part] for v in pair]
        null = dependence(mat)
        step = min(w / z for (_, w), z in zip(part, null) if z > 1e-12)
        new = [(t, w - step * z) for (t, w), z in zip(part, null)]
        require(all(w >= -1e-11 for _, w in new), "negative rotation weight")
        reduced = [(t, w) for t, w in new if w > 1e-12]
        require(len(reduced) < len(part), "no reduction")
        coeff = reduced + coeff[len(part) :]
    close(sum(w for _, w in coeff), 1.0, "probability weights")
    require(len(coeff) < start and len(coeff) <= len(pair) + 1, "support bound")
    c = 6 / pi  # rotational mean of |x| + 2|y| on the unit circle
    for p in pair:
        close(sum(w * nu(rot(t, p)) for t, w in coeff) / c, hypot(*p), ("wire", p))
    expected = weights(ORIGIN, pts)
    measured = defaultdict(float)
    for t, w in coeff:
        for j, weight in box_cuts([rot(t, u) for u in pts]).items():
            measured[j] += w * weight / c
    n = 0
    for i in range(1, 1 << len(pts)):
        close(expected.get(i, 0), measured.get(i, 0), ("cut", i))
        corners = [ORIGIN] + [pts[j] for j in bits(i)]
        on_hull = hull(corners)
        for t, w in coeff:
            moved = [rot(t, u) for u in on_hull]
            perimeter = sum(nu(minus(q, moved[r - 1])) for r, q in enumerate(moved))
            close(perimeter / 2, box(moved), "norm perimeter")
        close(
            sum(w * box([rot(t, u) for u in corners]) for t, w in coeff) / c,
            width(corners),
            ("subset", i),
        )
        n += 1
    return n, (start, len(coeff))


def synchronize():
    """Compare optimizing the common law with optimizing at two orientations."""

    def value(a, d):
        return d * log(1 + 2 ** (a / d))

    x, y = (1, 0), (0, 1)
    pairs = []
    for t in (0, pi / 4):
        u, v = rot(t, x), rot(t, y)
        pairs.append((nu(u), box([ORIGIN, u, v])))
    a, d = (sum(x) / 2 for x in zip(*pairs))
    synced = value(a, d)
    separate = sum(value(*p) for p in pairs) / 2
    require(synced + TOL < separate, "no synchronization gap")
    return separate - synced


def support_vertices(pts):
    """Accumulate the doubled segments of the comparison polygon."""
    vs = [ORIGIN]
    for x, y in combinations(pts, 2):
        vs = hull([plus(p, scale(s, minus(x, y))) for p in vs for s in (-2, 2)])
    return vs


def normal(b, k):
    if len(b) == 2:
        return b[k]
    prev = minus(b[k], b[k - 1])
    nxt = minus(b[(k + 1) % len(b)], b[k])
    u = plus(scale(1 / hypot(*prev), prev), scale(1 / hypot(*nxt), nxt))
    return u[1], -u[0]


def entropy(table, idx, mass):
    counts = Counter()
    for row, w in zip(table, mass):
        counts[tuple(row[j] for j in idx)] += w
    n = sum(mass)
    return sum(k / n * log(n / k) for k in counts.values() if k)


def directional(pts, rows, mass, exhaustive, marked):
    sites = pts + [ORIGIN]
    b = support_vertices(sites)
    table = [tuple(row) + (i,) for i, row in enumerate(rows)]
    h = entropy(table, [-1], mass)
    target = sum(v * entropy(table, bits(c), mass) for c, v in weights(ORIGIN, pts).items())
    zs = []
    for k, v in enumerate(b):
        dx, dy = normal(b, k)
        projection = [dx * x + dy * y for x, y in sites]
        order = sorted(range(len(sites)), key=projection.__getitem__, reverse=True)
        require(len(set(projection)) == len(sites), "projection tie")
        last = 0.0
        for j, idx in enumerate(order):
            now = entropy(table, order[: j + 1], mass)
            if now - last > 1e-13:
                zs.append((v, idx, order[j:], now - last))
            last = now
        close(last, h, "complete label")
    old_lower = float("-inf")
    old_upper = float("inf")
    count = 0
    radius = max(hypot(*v) for v in b) + max(hypot(*p) for p in sites)
    for t in [1, 2, 5, 10, 25, 50, 100, 250, 500] if exhaustive else [1, 5, 50]:
        base = [scale(t, v) for v in b]
        w = width(base)
        lower = width(b) * h
        upper = -lower
        for v, idx, late, a in zs:
            to = scale(t + 1, v)
            lower -= a * (width(base + [minus(to, sites[idx])]) - w)
            upper += a * (width(base + [plus(to, sites[i]) for i in late]) - w)
        require(old_lower - TOL <= lower <= target + TOL, ("gathering", t, lower, target))
        require(target - TOL <= upper <= old_upper + TOL, ("distribution", t, upper, target))
        # Check the numerical size of the arcsine estimate, independently of width computation.
        excess = (
            radius
            * log(len(rows))
            * sum(2 * asin(min(1, radius / (t * dist(p, q)))) for p, q in combinations(b, 2))
        )
        require(max(upper - target, target - lower) <= excess + TOL, ("arcsine", t))
        old_lower, old_upper = lower, upper
        if marked is not None and t in (1, 5, 50, 500):
            marked.append((t, lower, target, upper))
        count += 1
    return count


def tables():
    """Use S3 times a nonassociative five-symbol table. Test all five report orders."""
    phi = (0, 2, 1, 3, 4)
    domain = list(product(permutations(range(3)), range(5)))

    def op(a, b):
        (s, x), (t, y) = a, b
        return tuple(s[i] for i in t), (x + phi[y]) % 5

    def row(a):
        s, x = a
        parity = sum(v > w for v, w in combinations(s, 2)) % 2
        return s, parity, x, (parity, x), a

    require(any(op(a, b) != op(b, a) for a, b in product(domain, repeat=2)), "commutative")
    require(
        any(op(op(a, b), c) != op(a, op(b, c)) for a, b, c in product(domain, repeat=3)),
        "associative",
    )
    data = [row(a) for a in domain]
    solve = {}
    induced = [{} for _ in data[0]]
    for a, b in product(domain, repeat=2):
        c = op(a, b)
        solve[a, c] = b
        for rules, x, y, z in zip(induced, row(a), row(b), row(c)):
            require(rules.setdefault((x, y), z) == z, "ill-defined quotient")
    for j, rules in enumerate(induced):
        alphabet = set(r[j] for r in data)
        for x in alphabet:
            require({rules[x, y] for y in alphabet} == alphabet, "left division")
            require({rules[y, x] for y in alphabet} == alphabet, "right division")
    turns = 0
    for d, e in product(domain, repeat=2):
        require({solve[solve[a, d], e] for a in domain} == set(domain), "endpoint twist")
        turns += 1
    count = 0
    for order in permutations(range(len(data[0]))):
        previous = []
        codes = [() for _ in data]
        for j in order:
            choices = defaultdict(set)
            for record in data:
                choices[tuple(record[h] for h in previous)].add(record[j])
            blocks = {frozenset(s) for s in choices.values()}
            require(len({len(x) for x in blocks}) == 1, "unequal sizes")
            require(all(x.isdisjoint(y) for x, y in combinations(blocks, 2)), "rectangle")
            digit = {x: i for block in blocks for i, x in enumerate(sorted(block))}
            codes = [c + (digit[r[j]],) for r, c in zip(data, codes)]
            previous.append(j)
            histories = {tuple(r[k] for k in previous) for r in data}
            require(len(set(codes)) == len(histories), "failed to decode")
            count += 1
        require(len(set(codes)) == len(data), "lost label")
    return turns, count, data


def six_pairs():
    """All eight local encoders to two bins fail, even though each row has size two."""
    pairs = [(x, y) for x, y in product(range(3), repeat=2) if x != y]
    failures = 0
    for digit in product(range(2), repeat=3):
        collides = len({(x, digit[y]) for x, y in pairs}) < len(pairs)
        require(collides, "unexpected two-bin solution")
        failures += 1
    return failures, pairs


def check_transfer(verbose=False, exhaustive=False):
    turns, orders, data = tables()
    failures, pairs = six_pairs()
    gap = synchronize()
    examples = [
        [(1, 0), (0, 1)],
        [(-2, 0), (3, 0), (1, 0)],
        [(2, 0), (0, 2), (1, 1)],
        [(2, 0), (0, 3), (-1, -1)],
        [(2, 0), (0, 1), (-1, 0), (0, -2)],
    ]
    if exhaustive:
        examples += [
            [(2, 1), (-1, 3), (1, -1), (-1, -1)],
            [(1, 1), (3, -1), (0, 2)],
            [(0, 2), (3, 1), (-1, 0), (-2, -3), (1, -1)],
        ]
    marked = []
    cuts = 0
    bounds = 0
    reductions = []
    for j, pts in enumerate(examples):
        n, res = calibration(pts)
        cuts += n
        reductions.append(res)
        d = len(pts)
        rows = [r[:d] for r in data]
        for masses in ([1] * len(data), [1 + i % 7 for i in range(len(data))]):
            bounds += directional(pts, rows, masses, exhaustive, None)
        if j == 0:
            bounds += directional(pts, pairs, [1] * 6, exhaustive, marked)
            for _, _, h, _ in marked:
                close(h, 2 * log(3) - (1 - sqrt(2) / 2) * log(3 / 2), "six pairs")
        if d == 3:
            bounds += directional(
                pts,
                [(x, y, x ^ y) for x, y in product(range(2), repeat=2)],
                [1] * 4,
                exhaustive,
                None,
            )
    counts = {
        "endpoint permutations": turns,
        "successive digits for five observations": orders,
        "failed binary encoders for the six pairs": failures,
        "calibrated subsets and cuts": cuts,
        "strict synchronization gap": 1,
        "directional inequalities and arc bounds": bounds,
    }
    if verbose:
        for label, amount in counts.items():
            print(f"{amount:7}  {label}")
        print("rotation counts before and after reduction", reductions)
        print(f"gap for separate optima {gap:.10f}")
        print("six pairs, depth t, lower bound at t, cut sum, upper bound at t+1")
        for t, lo, h, hi in marked:
            print(f"{t:5} {lo:.10f} {h:.10f} {hi:.10f}")
    return dict(
        id="NUM-TRANSFER-087",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V87 calibrated wire lengths, reversible observations and directional bounds",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Enlarge finite geometric ranges")
    print(check_transfer(True, parser.parse_args().all_pairs))
