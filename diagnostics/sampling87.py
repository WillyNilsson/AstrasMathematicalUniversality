"""Exact finite tests for V87's sampling, duality and integrality claims.

All entropy inequalities compare rational powers of exponentials. No floats,
tolerances, external optimizers or random seed from the system clock.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random

if __package__:
    from .line87 import det, require
else:
    from line87 import det, require


@lru_cache(None)
def compositions(total, size):
    if size == 1:
        return ((total,),)
    return tuple(
        (n,) + rest for n in range(total + 1) for rest in compositions(total - n, size - 1)
    )


def entropy(counts):
    """exp(sum(counts) H). Zero frequency contributes the factor 1."""
    n = sum(counts)
    return Q(n**n, prod(c**c for c in counts))


def step(k):
    return Q((k + 1) ** (k + 1), k**k)


@lru_cache(None)
def worst(n, r):
    """exp(n C(n,r)) from the claimed one-dimensional formula."""
    if r == 1:
        return Q(1)
    return max(
        ((step(k) + r - 1) / n) ** n * Q(k, k + 1) ** (k * (k + 1))
        for k in range(max(0, n - r + 1), n)
    )


def diagram(n, odds):
    """Exact continuous optimum divided by the best grid optimum, to power n."""
    opts = compositions(n, len(odds))
    best = max(entropy(t) * prod(x**k for x, k in zip(odds, t)) for t in opts)
    return sum(odds) ** n / best


def corners(exhaustive):
    count = 0
    strict = 0
    rng = Random(87058)
    for n, r in product(range(1, 10 if exhaustive else 6), range(2, 6 if exhaustive else 5)):
        target = worst(n, r)
        require(1 < target <= Q(n + r - 1, n) ** n, ("universal inequality", n, r))
        largest = Q()
        # Exhaust *all* cell slopes up to coordinate permutation, including
        # different nonzero floors. Score each against every ordered grid point.
        for total in range(max(0, n - r + 1), n):
            for floor in compositions(total, r):
                if tuple(sorted(floor)) != floor:
                    continue
                odds = tuple(map(step, floor))
                gap = diagram(n, odds)
                require(gap <= target, ("grid exceeded", n, r, floor))
                largest = max(largest, gap)
                strict += gap < target
                count += 1
        require(largest == target, ("missing sharp case", n, r, largest, target))
        for _ in range(10):
            odds = tuple(Q(rng.randint(1, 200), rng.randint(1, 200)) for _ in range(r))
            require(1 <= diagram(n, odds) <= target, ("arbitrary odds", n, r, odds))
            count += 1
    require(strict > 0 and worst(2, 2) == Q(25, 16), "sharpness controls")
    return count


def binary_duality():
    # A biased binary law with first mass u/m, as a mixture of adjacent
    # empirical counts. The exposing reward is the negative secant slope.
    count = 0
    for m in range(2, 14):
        for u, n in product(range(1, m), range(1, 10)):
            k, h = divmod(n * u, m)
            law = entropy((u, m - u)) ** n
            left = entropy((k, n - k))
            right = entropy((k + 1, n - k - 1))
            odds = left / right
            grid = max(entropy((i, n - i)) * odds**i for i in range(n + 1))
            expected = left ** (m - h) * right**h
            require(law * odds ** (n * u) / grid**m == law / expected, ("duality", m, u, n))
            require(1 <= law / expected <= worst(n, 2) ** m, ("binary leakage", m, u, n))
            # Independently compute mutual information from the joint table.
            joint = ((m - h) * k, (m - h) * (n - k), h * (k + 1), h * (n - k - 1))
            switch = (n * (m - h), n * h)
            require(
                law * entropy(switch) / entropy(joint) == law / expected,
                ("MI of switch and slot value", m, u, n),
            )
            count += 1
    return count


def recorded(z, j):
    return tuple(Counter(x[j] for x in z).values())


def label_checks():
    four = (("a", 1), ("b", 1), ("c", 2), ("c", 3))
    count = 0
    for n in range(1, 10):
        best = max(
            prod(entropy(recorded(z, j)) for j in (0, 1))
            for z in combinations_with_replacement(four, n)
        )
        require((best == 8**n) == (n % 4 == 0), ("one joint law", n))
        require(1 <= 8**n / best <= worst(n, 3) ** 2, ("two nested branches", n))
        count += 1
    # At p=2 and p=3 one can choose two different perfect matchings
    # for the first coefficient layout. The second charges both matchings.
    for n in (2, 4, 6, 8):
        tables = [t for t in compositions(n, 4) if 2 * (t[0] + t[1]) == 2 * (t[0] + t[2]) == n]
        for weights, expected in (((2, 3, 3, 2), 1), ((2, 2, 3, 3), 6 ** (n // 2))):
            joint = min(prod(a**k for a, k in zip(weights, t)) for t in tables)
            local = prod(
                p ** min(sum(k for a, k in zip(weights, t) if a == p) for t in tables)
                for p in (2, 3)
            )
            require(local == expected and joint >= local, ("tangent", weights, n))
            require((joint > local) == (expected == 1), ("simultaneous control", weights))
            count += 1
    return count


def polygon(n, counts):
    """exp(n*m times the polygonal entropy), m=sum(counts)."""
    m = sum(counts)
    denom = 1
    for a in counts:
        k, h = divmod(n * a, m)
        denom *= (k**k) ** (m - h) * ((k + 1) ** (k + 1)) ** h
    return Q(n ** (n * m), denom)


def path_checks(exhaustive):
    rng = Random(87057)
    count = 0
    for _ in range(240 if exhaustive else 45):
        sizes = tuple(rng.choice((2, 3)) for _ in range(3))
        arcs = [
            {
                (a, b): (rng.randint(1, 6) if rng.random() < 0.75 else 0)
                for a, b in product(range(i), range(j))
            }
            for i, j in zip(sizes, sizes[1:])
        ]
        for arc in arcs:
            arc[0, 0] = 1
        routes = list(product(*(range(r) for r in sizes)))
        odds = {x: prod(table[a, b] for table, a, b in zip(arcs, x, x[1:])) for x in routes}
        routes = [x for x in routes if odds[x]]
        # Costs are additive across arcs. Sample the target on a different grid.
        n = rng.randint(1, 3)
        m = rng.randint(3, 10)
        law = rng.choices(routes, k=m)
        lengths = tuple(rng.randint(1, 3) for _ in sizes)

        def score(z):
            return prod(entropy(recorded(z, j)) ** d for j, d in enumerate(lengths)) * prod(
                odds[x] for x in z
            )

        grid = max(score(z) for z in combinations_with_replacement(routes, n))
        chord = (
            prod(polygon(n, recorded(law, j)) ** d for j, d in enumerate(lengths))
            * prod(odds[x] for x in law) ** n
        )
        full = score(law) ** n
        limit = prod(worst(n, r) ** (m * d) for r, d in zip(sizes, lengths))
        require(chord <= grid**m, ("polygon", law, odds, n))
        require(chord <= full <= chord * limit, ("sharp path error", law, n))
        count += 1
    return count


def obstruction(exhaustive):
    count = 0
    for s in range(2, 6 if exhaustive else 5):
        d = 2 * s - 1
        # The all-zero column is a state outside the cycle.
        rows = [tuple(int(j in (i, (i + 1) % d)) for j in range(d + 1)) for i in range(d)]
        for size in range(1, d + 2):
            for cols in combinations(range(d + 1), size):
                for subset in combinations(rows, size - 1):
                    M = [[1] * size] + [[row[j] for j in cols] for row in subset]
                    v = abs(det(M))
                    require((v == 2 if size == d + 1 else v <= 1), ("cycle minors", s, M))
                    count += 1
        for n in range(s, s + 3):
            # The target distribution has half a count at each cycle vertex.
            # The outside state absorbs the unused slots. Every row must sum to 1.
            x = [Q(1, 2)] * d + [Q(1, 2) + n - s]
            require(
                sum(x) == n and all(sum(k * b for k, b in zip(x, r)) == 1 for r in rows),
                ("fractional", s, n),
            )
            require(
                not any(
                    all(t[i] + t[(i + 1) % d] == 1 for i in range(d))
                    for t in compositions(n, d + 1)
                ),
                ("cycle obstruction", s, n),
            )
            count += 1
    table = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))

    def score(z):
        return prod(entropy(recorded(z, j)) for j in range(3))

    # e^(2 * loss) = 4 exceeds the product of the three sharp single-cut bounds.
    gap = Q(2**6, max(score(z) for z in product(table, repeat=2)))
    require(gap == 4 and gap > worst(2, 2) ** 3, ("parity triangle", gap))
    # The uniform mixture of distinct pairs recovers the target law.
    pairs = list(combinations(table, 2))
    require(all(sum(row in pair for pair in pairs) == 3 for row in table), "triangle marginal")
    require(all(score(pair) == 16 for pair in pairs), "triangle leakage")
    return count + 1


def check_sampling(verbose=False, exhaustive=False):
    totals = {
        "grid and arbitrary coefficient comparisons": corners(exhaustive),
        "duality and mutual information from joint tables": binary_duality(),
        "joint labels, two coefficient arrangements": label_checks(),
        "three-cut flows and polygonal approximation": path_checks(exhaustive),
        "odd cycles and parity": obstruction(exhaustive),
    }
    if verbose:
        for label, amount in totals.items():
            print(f"{amount:7}  {label}")
    return dict(
        id="NUM-SAMPLE-087",
        kind="research",
        status="passed",
        cases_checked=sum(totals.values()),
        description="V87 exact finite sample, duality and integrality comparisons",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-pairs", action="store_true", help="Include the larger integer grids and cycles"
    )
    print(check_sampling(True, parser.parse_args().all_pairs))
