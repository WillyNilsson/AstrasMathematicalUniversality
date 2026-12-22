"""V88 weighted multilinear charges. Exact finite tests for three steps of the proof."""

from itertools import product
from math import comb, prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def weights(q):
    for i in range(q+1):
        for j in range(q-i+1):
            yield i, j, q-i-j


def check_product(extended):
    """Energies are qth powers, so all fractional exponents cancel exactly.

    The test uses p_i(j) proportional to u_i(j)^q, with integer u_i(j).
    Product alphabets can have dependent coordinates. The two factors have
    known optima by the separate projection counts and weighted Holder.
    """
    rng = Random(8809)
    pairs = [(r, i, j) for r, (i, j) in enumerate(
        (ij for ij in product(range(3), repeat=2) if ij[0] != ij[1]))]
    parity = [a for a in product(range(2), repeat=3) if sum(a) % 2 == 0]
    joint = [tuple(2*i+j for i, j in zip(a, b)) for a in pairs for b in parity]
    dims = (12, 6, 6)
    count = 0
    strict = False
    for q in range(1, 8 if extended else 5):
        for theta in weights(q):
            # Optimal powered norms of the factors are 2^(q-theta[0]) and 2^q.
            optimum = 2**(2*q-theta[0])
            for trial in range(60 if extended else 10):
                laws = [[rng.randrange(5) if trial else 1 for _ in range(d)] for d in dims]
                for law in laws:
                    if not any(law):
                        law[0] = 1
                denominator = prod(sum(t**q for t in law)**h for law, h in zip(laws, theta))
                numerator = sum(prod(laws[i][a[i]]**theta[i] for i in range(3))
                                for a in joint)**q
                require(numerator <= optimum*denominator, ("coupled law", q, theta, laws))
                if not trial:
                    require(numerator == optimum*denominator, ("uniform optimum", q, theta))
                strict |= numerator < optimum*denominator
                count += 1
    require(strict, "a nonmaximizing joint law should occur")
    return count+1


def check_types(extended):
    """Count all marginal-type blocks of the three-leg parity support by recurrence."""
    alphabet = [a for a in product(range(2), repeat=3) if sum(a) % 2 == 0]
    masses = {(0, 0, 0): 1}
    count = 0
    for k in range(1, 18 if extended else 7):
        new = {}
        for a in alphabet:
            for t, val in masses.items():
                key = tuple(i+j for i, j in zip(t, a))
                new[key] = new.get(key, 0)+val
        masses = new
        require(sum(masses.values()) == 4**k, ("type total", k))
        for t, mass in masses.items():
            sizes = [comb(k, n) for n in t]
            for theta in weights(4):
                bound = 2**(4*k)*prod(size**h for size, h in zip(sizes, theta))
                require(mass**4 <= bound, ("type charge", k, t, theta))
                count += 1
    return count


def check_directions(extended):
    """Integrand comparison for integer directions, including ties and interior sites."""
    sites = [(0, 0), (3, 0), (0, 4), (1, 1)]
    shape = [(-6, -2), (5, -2), (0, 9)]
    count, misses = 0, 0
    radius = 7 if extended else 3
    for x, y in product(range(-radius, radius+1), repeat=2):
        if (x, y) == (0, 0):
            continue
        scores = [u*x+v*y for u, v in sites]
        largest = max(scores)
        for anchor in shape+[(0, 0)]:
            distance = max((u-anchor[0])*x+(v-anchor[1])*y for u, v in shape)
            require(distance >= 0, "origin of translated polygon")
            for price in product(range(4 if extended else 3), repeat=len(sites)):
                expected = distance*max(w for w, v in zip(price, scores) if v == largest)
                for decreasing in (True, False):
                    support, charge = largest, 0
                    for i in sorted(range(len(sites)), key=price.__getitem__, reverse=decreasing):
                        after = max(support, scores[i]+distance)
                        charge += price[i]*(after-support)
                        support = after
                    require(support == largest+distance, "Minkowski support")
                    if decreasing:
                        require(charge >= expected, ("reveal order", scores, price, distance))
                    elif charge < expected:
                        misses += 1
                count += 1
    require(misses > 0, "ascending order should fail on some directions")
    return count+1


def check_operator88(verbose=False, extended=False):
    counts = {test.__name__: test(extended) for test in (
        check_product, check_types, check_directions)}
    if verbose:
        print(counts)
    return dict(
        id="NUM-OPERATOR-088",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V88 angular support charges, product laws and type restrictions",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend finite examples")
    print(check_operator88(True, parser.parse_args().all_pairs))
