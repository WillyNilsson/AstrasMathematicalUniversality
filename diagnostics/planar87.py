"""V87, independent geometric and finite-law checks.

Widths from angle integration and Euclidean hulls are compared with
absolute tolerance 1e-10. Ranks, joint laws, type counts and comparisons
of entropy via exponentiation are exact. No random inputs.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import atan2, cos, dist, factorial, pi, prod, sin, sqrt

if __package__:
    from .line87 import require
else:
    from line87 import require


TOL = 1e-10
ORIGIN = (0.0, 0.0)


def close(x, y, tag):
    require(abs(x - y) <= TOL, (tag, x, y))


def width(sites):
    """Monotone chain. Walking both ways on a segment counts it twice."""
    pts = sorted(set(sites))
    if len(pts) <= 1:
        return 0.0

    def chain(seq):
        out = []
        for x, y in seq:
            while len(out) >= 2:
                (a, b), (c, d) = out[-2:]
                if (c - a) * (y - d) - (d - b) * (x - c) > 1e-14:
                    break
                out.pop()
            out.append((x, y))
        return out[:-1]

    hull = chain(pts) + chain(reversed(pts))
    return sum(dist(hull[j - 1], v) for j, v in enumerate(hull)) / 2


def bits(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def weights(o, pts):
    """Integrate each successive projection gap between crossing angles."""
    n = len(pts)
    all_points = pts + [o]
    edges = {0.0, 2 * pi}
    for (x, y), (a, b) in combinations(all_points, 2):
        require((x, y) != (a, b), "distinct sites")
        t = atan2(x - a, b - y) % pi
        edges.update((t, t + pi))
    ts = sorted(edges)
    result = defaultdict(float)
    for lft, rgt in zip(ts, ts[1:]):
        if rgt - lft < 1e-14:
            continue
        mid = (lft + rgt) / 2

        def project(i):
            x, y = all_points[i]
            return x * cos(mid) + y * sin(mid)

        order = sorted(range(n + 1), key=project)
        lo = 0
        for i, j in zip(order, order[1:]):
            lo |= 1 << i
            mask = lo if not (lo >> n) else ((2 << n) - 1) ^ lo
            x, y = all_points[i]
            a, b = all_points[j]
            result[mask] += ((a - x) * (sin(rgt) - sin(lft)) + (b - y) * (cos(lft) - cos(rgt))) / 4
    require(all(v >= -TOL for v in result.values()), "negative cut")
    return {k: v for k, v in result.items() if v > TOL}


def polygon(exhaustive):
    totals = [0, 0, 0]
    for n in range(3, 10 if exhaustive else 7):
        pts = [(cos(2 * pi * j / n), sin(2 * pi * j / n)) for j in range(n)]
        size = 1 << n
        mask = size - 1
        images = [x + ((x.bit_count() & 1) << (n - 1)) for x in range(size // 2)] * 2
        ranks = []
        for cut in range(size):
            freqs = Counter(x & cut for x in images)
            require(len(set(freqs.values())) == 1, (n, cut, "nonuniform map"))
            if cut < mask:
                require(freqs == Counter(x & cut for x in range(size)), "deleted corner")
            require(len(freqs) == 1 << (cut.bit_count() - int(cut == mask)), "rank")
            ranks.append(len(freqs).bit_length() - 1)
            totals[0] += 1
        for o in (ORIGIN, (2.1, 0.2), (-0.07, 0.04)):
            w = weights(o, pts)
            hull = [width([o] + [pts[i] for i in bits(m)]) for m in range(size)]
            for m, target in enumerate(hull):
                close(target, sum(v for c, v in w.items() if c & m), ("meeting", n, o, m))
                totals[1] += 1
            base = sum(dist(o, p) for p in pts)
            close(base, sum(c.bit_count() * v for c, v in w.items()), "independent")
            close(base - sum(ranks[c] * v for c, v in w.items()), hull[-1] - width(pts), "full")
            # All differences by actual enumeration. Duplicates at the center count.
            actual = {x ^ y for x, y in combinations(images, 2)}
            best = max(hull[a] for a in actual)
            predicted = hull[-1] if n % 2 == 0 else max(hull[mask ^ (1 << j)] for j in range(n))
            close(best, predicted, "best pair")
            if o == ORIGIN:
                require((hull[-1] - best > TOL) == (n % 2 == 1), "parity effect")
                if n == 3:
                    close(hull[-1] - best, sqrt(3) - 1, "equilateral gap")
            totals[2] += 1
    return totals


def affine(exhaustive):
    """Compare restrictions and conditional law differences over F2^3."""
    count = 0
    inputs = tuple(range(8))
    subs = [(0,), inputs]
    subs.extend((0, i) for i in inputs[1:])
    subs.extend(sorted({tuple(sorted((0, i, j, i ^ j))) for i, j in combinations(inputs[1:], 2)}))
    require(len(subs) == 16, "binary subspace count")
    for n in range(3, 5 if exhaustive else 4):
        pts = [(cos(2 * pi * j / n), sin(2 * pi * j / n)) for j in range(n)]
        cuts = weights(ORIGIN, pts)
        for rows in product(inputs[1:], repeat=n):
            vals = [
                sum((((x & a).bit_count() & 1) << i) for i, a in enumerate(rows)) for x in inputs
            ]
            odd = any(
                (m.bit_count() & 1) and not sum_xor(rows[j] for j in bits(m))
                for m in range(1, 1 << n)
            )
            require(odd == ((1 << n) - 1 not in vals), ("odd obstruction", rows))
            for sub in subs:
                k = len(sub).bit_length() - 1
                shifts = {tuple(sorted(x ^ u for u in sub)) for x in inputs}
                for c in cuts:
                    symbols = {vals[x] & c for x in inputs}
                    r = len(symbols).bit_length() - 1
                    seen = {vals[x] & c for x in sub}
                    d = len(seen).bit_length() - 1
                    require(len(seen) == 1 << d and d <= min(r, k), "image ranks")
                    # Recompute the distribution in every coset.
                    for block in shifts:
                        freq = Counter(vals[x] & c for x in block)
                        require(len(freq) == len(seen) and len(set(freq.values())) == 1, "coset")
                    require(r - d == max(0, r - k) + (min(r, k) - d), "two losses")
                    revealed = any(all(not ((vals[x] >> j) & 1) for x in sub) for j in bits(c))
                    require(int(revealed) <= r - d <= 3 - k, "local and joint information")
                count += 1
    return count


def sum_xor(values):
    out = 0
    for v in values:
        out ^= v
    return out


def allocations(exhaustive):
    """Enumerate anonymous block sizes and test the upper envelope in (8)."""
    q = 2 ** (1 / 3 + 2 / (3 * sqrt(3)))
    full = 2 ** (2 / sqrt(3))
    require(2**7 * 4**6 < 9**6 and 2**5 * 8**7 > 13**7, "rational power comparisons")
    require(full < 2 * q - 1 < 3, "full block control")
    count = 0
    for m in range(1, 10 if exhaustive else 7):
        best = [0.0] * (2 * m + 1)
        costs = [0, 1, q] + [full] * 6
        for packing in combinations_with_replacement(range(9), m):
            n = sum(packing)
            if 1 <= n <= 2 * m:
                best[n] = max(best[n], sum(costs[t] for t in packing))
                count += 1
        for b in range(1, 2 * m + 1):
            close(best[b], min(b, m + (b - m) * (q - 1)), ("packed", m, b))
    return count


def partitions(n):
    if n == 1:
        yield (0,)
        return
    for p in partitions(n - 1):
        for j in range(max(p) + 2):
            yield p + (j,)


@lru_cache(None)
def h(report, masses):
    """exp(sum(masses) H(report)). Used for exact entropy comparisons."""
    sizes = Counter()
    for x, v in zip(report, masses):
        sizes[x] += v
    n = sum(masses)
    return Q(n**n, prod(t**t for t in sizes.values()))


def refines(a, b):
    return len(set(zip(a, b))) == len(set(a))


def dominance(exhaustive):
    """Compare the cut condition, the sending order and a full-support test."""
    positions = [
        [(1, 0), (0, 1), (-1, -1)],
        [(1, 0), (0, 1), (0.5, 0.5)],
        [(1, 0), (0, 1), (1, 1)],
        [(-1, 0), (2, 0), (1, 0)],
    ]
    systems = [weights(ORIGIN, pts) for pts in positions]
    require(7 not in systems[0] and 3 not in systems[1] and 7 in systems[1], "cut controls")
    count = good = bad = 0
    reports = list(partitions(4))
    require(len(reports) == 15, "partition count")
    for cases in [(1, 1, 1, 1), (1, 2, 3, 5)] if exhaustive else [(1, 2, 3, 5)]:
        for fs in product(reports, repeat=3):
            order = sorted(range(3), key=lambda j: -len(set(fs[j])))
            rel = [[refines(a, b) for b in fs] for a in fs]
            for cuts in systems:
                all_pass = True
                for cut in cuts:
                    idx = bits(cut)
                    joint = tuple(zip(*(fs[i] for i in idx)))
                    dominant = any(all(rel[j][k] for k in idx) for j in idx)
                    maximum = max(h(fs[j], cases) for j in idx)
                    require((maximum == h(joint, cases)) == dominant, ("strict witness", fs, cut))
                    charged = []
                    prior = []
                    for j in order:
                        if j in idx:
                            if not any(rel[k][j] for k in prior):
                                charged.append(j)
                            prior.append(j)
                    require((len(charged) == 1) == dominant, ("tap order", fs, cut))
                    if dominant:
                        require(h(fs[charged[0]], cases) == maximum, "top entropy")
                    all_pass &= dominant
                good += int(all_pass)
                bad += int(not all_pass)
                count += 1
    require(good > 0 and bad > 0, "positive and negative controls")
    return count, good, bad


def multinomial(values):
    freq = Counter(values)
    return factorial(len(values)) // prod(factorial(k) for k in freq.values())


def joint_types(exhaustive):
    """Exact false-positive probabilities for the decoding step in mixture.md."""
    count = 0
    for n in range(2, 11 if exhaustive else 8):
        for k in range(1, n):
            patterns = [m for m in range(1 << n) if m.bit_count() == k]
            m0 = patterns[0]
            require(len(patterns) == multinomial([(m0 >> i) & 1 for i in range(n)]), "type size")
            for t in range(n + 1):
                signal = (1 << t) - 1
                observed = Counter((signal & z).bit_count() for z in patterns)
                require(sum(observed.values()) == len(patterns), "candidate count")
                for a, times in observed.items():
                    # Each candidate with this overlap gives the same joint type.
                    left = [1] * a + [0] * (t - a)
                    right = [1] * (k - a) + [0] * (n - t - k + a)
                    require(multinomial(left) * multinomial(right) == times, "conditional class")
                    count += 1
    return count


def check_planar(verbose=False, exhaustive=False):
    ranks, cuts, shapes = polygon(exhaustive)
    tests, good, bad = dominance(exhaustive)
    counts = {
        "parity and independent corner marginals": ranks,
        "width versus integrated projection gaps": cuts,
        "full price formula and best pair": shapes,
        "binary maps and affine restrictions": affine(exhaustive),
        "allocations through twice the block count": allocations(exhaustive),
        "cut dominance, strict witnesses and supply order": tests,
        "joint type candidate counts": joint_types(exhaustive),
    }
    if verbose:
        for label, amount in counts.items():
            print(f"{amount:7}  {label}")
        print(f"cut condition holds {good} times and fails {bad} times")
    return dict(
        id="NUM-PLANAR-087",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V87 planar cuts, affine readings, parity thresholds and type counts",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Enlarge all finite ranges")
    print(check_planar(True, parser.parse_args().all_pairs))
