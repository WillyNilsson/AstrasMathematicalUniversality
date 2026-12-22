"""V88 two-wire estimates with exact nonstationary distances."""

from collections import Counter
from fractions import Fraction as Q
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def contract(z, b, t):
    return min(z, b) + max(z-b-t, 0)


def sample(rng):
    # Max of absolute differences of 1-Lipschitz scalar measurements.
    # Three rational directions on or within the Euclidean unit circle.
    data = [(a, b, rng.randrange(-8, 9), rng.randrange(13))
            for a, b in ((5, 0), (0, 5), (3, -4))]
    mass = rng.randrange(1, 8)
    def cost(u, v):
        return Q(mass, 5) * max(abs(contract(a*u[0]+b*u[1], h, t) -
                                    contract(a*v[0]+b*v[1], h, t))
                                for a, b, h, t in data)
    return mass, cost


def losses(cost, s, r, x, y):
    return (2*s*r-cost((x-r, y), (x+r, y)),
            2*s*r-cost((x, y-r), (x, y+r)))


def trial(rng, m, tally):
    s, cost = sample(rng)
    r = Q(rng.randrange(1, 9), rng.randrange(1, 10))
    R = m*r+Q(rng.randrange(1, 34), rng.randrange(1, 10))
    a = [(2*i+1-m)*r for i in range(m)]
    require(3*sum(y*y for y in a) == m*(m*m-1)*r*r, "sum of offsets")
    X, Y = losses(cost, s, R, 0, 0)
    full = {}
    for y in a:
        for x in a:
            H, V = full[x, y] = losses(cost, s, r, x, y)
            W, Z = losses(cost, s, 2*r, x, y)
            require(0 <= H <= W and 0 <= V <= Z, "monotone wire losses")
            tally["cells"] += 1
    for z in a:
        c = s*z*z/(R-m*r)
        require(sum(full[x, z][0] for x in a) <= X+c, "horizontal strip")
        require(sum(full[z, x][1] for x in a) <= Y+c, "vertical strip")
        tally["lines"] += 2
    b = 2*s*r*r*(m*m-1)/(3*(R-m*r))
    scores = list(map(sum, full.values()))
    require(m*m*min(scores) <= sum(scores) <= m*(X+Y+b), "two axes")
    tally["squares"] += 1


def floor_check(s, u, r, R, tally):
    # Choose the floor to make the optimizer rational.
    c = Q(2*s, 3)
    x = c*(u*u-1)
    g = 1-1/u
    opt = c*(u-1)**2
    require(opt == g*x - c*g*g/(1-g), "realizer")
    E = x*r
    m = int(g*R/r)
    require(m*r < R, "positive connector length")
    z = m*E - c*r*r*(m*m-1)/(R-m*r) if m else Q(0)
    require(z >= R*opt-E, "discrete slope and rounded end cell")
    require((x-opt)**2 == 4*c*opt and opt <= x, "inverse")
    tally["slopes"] += 1
    if not m:
        require(z == 0 and R*opt-E <= 0, "empty square")
        tally["empty"] += 1


def check_wire88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880254)
    for m in range(1, 16 if large else 7):
        for _ in range(9 if large else 4):
            trial(rng, m, tally)
    for s in (1, 3, 5):
        for k in range(1, 25 if large else 8):
            for R in (Q(1, 10), Q(1), Q(4), Q(173, 7), Q(10**8)):
                floor_check(s, Q(17+k, 17), Q(9, 8), R, tally)
    # A collapsed interval on each coordinate. Both long-axis losses are
    # bounded but the fixed unit crossing never attains either full length.
    for R in (2, 10, 100, 10**7):
        def distance(u, v):
            return max(abs(contract(a, -1, 2)-contract(b, -1, 2))
                       for a, b in zip(u, v))
        require(losses(distance, 1, R, 0, 0) == (2, 2) and
                losses(distance, 1, 1, 0, 0) == (2, 2) and
                losses(distance, 1, 1, R, R) == (0, 0), "need to move")
        tally["negative"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-WIRE-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 exact nonstationary strip, square and "
                            "rounded slope estimates with a fixed-centre control")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_wire88(True, parser.parse_args().all_pairs))
