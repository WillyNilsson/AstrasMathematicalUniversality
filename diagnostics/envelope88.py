"""V88 independent-margin optimization on exact two-generator examples."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def feasible_points(points):
    # For any linear objective on the convex hull intersected with the
    # positive quadrant, it suffices to check hull vertices and intersections
    # of edges with axes. Include all chords. If only the origin is optimal
    # for increasing objectives, it lies on a face and is detected here.
    candidates = set(points)
    for p, q in combinations(points, 2):
        for i in range(2):
            if p[i]*q[i] < 0:
                t = Q(p[i], p[i]-q[i])
                candidates.add(tuple(a+t*(b-a) for a, b in zip(p, q)))
    return {p for p in candidates if min(p) >= 0}


def verify_example(places, counts):
    # Each place supplies two possible margin vectors in [-2,2]^2.
    # Take all simultaneous deterministic choices before allowing mixtures.
    points = {tuple(map(sum, zip(*chosen))) for chosen in product(*places)}

    def independent(m, k):
        return sum(max(m*x+k*y for x, y in pair) for pair in places)

    primal = feasible_points(points)
    # A finite extremum of the one-dimensional piecewise-linear dual occurs
    # at zero or a crossing. Differences of two coordinates of candidate
    # vectors are at most 4 * number_of_places in absolute value.
    limit = 4*len(places)
    products = {(m, k): independent(m, k)
                for m, k in product(range(limit+1), repeat=2) if m+k}
    require(all(v == max(m*x+k*y for x, y in points)
                for (m, k), v in products.items()), "independent choices on each product")
    require(bool(primal) == (min(products.values()) >= 0), "feasibility or a strict separator")
    best = products[1, 0], products[0, 1]
    require((products[1, 1] == sum(best)) == (best in points),
            "one simultaneous independent optimizer")
    counts["family"] += 1
    if not primal:
        counts["separator"] += 1
        return
    for i in range(2):
        optimum = max(p[i] for p in primal)
        dual = min(Q(v, mk[i]) for mk, v in products.items() if mk[i])
        require(optimum == dual, "attained margin equals an auxiliary product bound")
        counts["objective"] += 1
        if dual < best[i]:
            counts["strict"] += 1


def check_envelope88(verbose=False, full=False):
    rng, counts = Random(88030), Counter()
    grid = tuple(product(range(-2, 3) if full else (-1, 0, 1), repeat=2))
    pairs = tuple(product(grid, repeat=2))
    for pair in pairs:
        verify_example([pair], counts)
    for _ in range(500 if full else 5):
        verify_example([rng.choice(pairs), rng.choice(pairs)], counts)
    witness = [(1, -1), (0, 1)]
    require(max(x for x, _ in feasible_points(witness)) == Q(1, 2),
            "raw value one falls to one half")
    require(max(2*x+y for x, y in witness) == 1, "two X copies and one Y certify the loss")
    require(counts["strict"] > 0 and counts["separator"] > 0, "controls exercised")
    if verbose:
        print(counts)
    return dict(id="NUM-ENVELOPE-088", kind="research", status="passed",
                cases_checked=counts["family"]+counts["objective"]+1,
                description="V88 exact one- and two-place free-monoid controls for feasibility, "
                            "strict losses and joint attainment. No arithmetic instance inferred")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_envelope88(True, parser.parse_args().all_pairs))
